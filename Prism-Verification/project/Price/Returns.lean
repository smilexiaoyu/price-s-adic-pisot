import Price.Columns

/-! # Frequency return on fixed offsets with the full block-length factor -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ}

theorem PRIC.offset_block (h : PRIC σ n l) (s k : ℕ) :
    block σ (n k + s) (l k - s) = block σ s (l k - s) := by
  apply block_match
  intro j hj
  rw [Nat.add_assoc, h.matchesAt k _ (by omega)]

theorem PRIC.length_comparable (h : PRIC σ n l) (s : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ i j,
      ((block σ s (l k-s) i).length : ℝ) ≤ D * (block σ s (l k-s) j).length := by
  obtain ⟨b,_,B,hB,hb⟩ := h.positive
  obtain ⟨d,hd⟩ := Finite.exists_le (fun a : A × A => B a.1 a.2)
  obtain ⟨a⟩ := h.alphabet
  have hd' : 0 < d := (hB a a).trans_le (hd (a,a))
  refine ⟨d,by exact_mod_cast hd',?_⟩
  filter_upwards [h.lengths.tendsto_atTop.eventually (eventually_ge_atTop (s+b))] with k hk
  intro i j
  suffices sizes (mat σ s (l k-s)) i ≤ d * sizes (mat σ s (l k-s)) j by
    rw [sizes_mat,sizes_mat] at this
    exact_mod_cast this
  let r := l k - b - s
  rw [show l k-s = r+b by dsimp [r]; omega, mat_append,
      show s+r = l k-b by dsimp [r]; omega, (hb k).2, sizes_mul, sizes_mul, mul_sum]
  apply sum_le_sum
  intro c _
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left ((hd (c,i)).trans
    (le_mul_of_one_le_right hd'.le (show 1 ≤ B c j from hB c j)))
    (by rw [sizes_mat]; positivity)

theorem PRIC.offset_length (h : PRIC σ n l) (s : ℕ) :
    Tendsto (fun k => l k - s) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [h.lengths.tendsto_atTop.eventually (eventually_ge_atTop (m+s))] with k hk
  omega

theorem PRIC.offset_freq (h : PRIC σ n l) (s k : ℕ) :
    h.freq (n k+s) =
      push (block σ s (l k-s)) (h.freq (n k+s+(l k-s))) := by
  rw [h.compatible (n k+s) (l k-s), h.offset_block]

theorem push_error (φ : Rule A) (f g : A → ℝ) (i : A) :
    push φ g i * scale φ g - f i * scale φ g =
      ∑ j, project f (φ j) i * g j ∨ scale φ g = 0 := by
  by_cases h : scale φ g = 0
  · exact Or.inr h
  left
  rw [push, div_mul_cancel₀ _ h, scale, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by simp only [project]; ring

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.weighted_return (h : PRIC σ n l) (s : ℕ) (i j : A) :
    Tendsto (fun k => (h.freq (n k+s) i - h.freq s i) * (block σ s (l k-s) j).length)
      atTop (𝓝 0) := by
  obtain ⟨D,hD,hd⟩ := h.length_comparable s
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2*D)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hd,(h.offset_length s).eventually (h.strong_contraction s hδ)] with k hk hc
  let φ := block σ s (l k-s)
  let g := h.freq (n k+s+(l k-s))
  have hg : ∑ a, g a = 1 := h.freq_sum (h.freq_spec _)
  have hpos : 0 < scale φ g := by
    unfold φ
    rw [← h.offset_block s k]
    exact h.scale_pos _ (h.freq_spec _)
  have hcmp : ((φ j).length : ℝ) ≤ D * scale φ g := by
    calc
      _ = ∑ a, ((φ j).length : ℝ) * g a := by rw [← mul_sum,hg,mul_one]
      _ ≤ _ := by
        rw [scale,mul_sum]
        apply sum_le_sum
        intro a _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hk j a) (h.freq_pos _ a).le
  have hx : |push φ g i - h.freq s i| * scale φ g ≤ δ := by
    rw [← abs_of_pos hpos, ← abs_mul, sub_mul,
      (push_error φ (h.freq s) g i).resolve_right hpos.ne']
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (show ∑ a, δ * g a ≤ δ by rw [← mul_sum,hg,mul_one])
    apply sum_le_sum
    intro a _
    have hh := hc [a] (letter_mem σ _ a)
    rw [List.flatMap_singleton] at hh
    have h₁ := (norm_le_pi_norm (project (h.freq s) (φ a)) i).trans_lt hh
    have hp : 0 < g a := h.freq_pos _ _
    rw [abs_mul, abs_of_pos hp]
    rw [Real.norm_eq_abs] at h₁
    exact mul_le_mul_of_nonneg_right h₁.le hp.le
  rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (φ j).length from Nat.cast_nonneg _),h.offset_freq s k]
  refine (mul_le_mul_of_nonneg_left hcmp (abs_nonneg (push φ g i - h.freq s i))).trans_lt ?_
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hx hD.le).trans_lt
  unfold δ
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2*D)]
  nlinarith [mul_pos hD hε]

theorem PRIC.frequency_return (h : PRIC σ n l) (s : ℕ) :
    Tendsto (fun k => h.freq (n k+s)) atTop (𝓝 (h.freq s)) := by
  obtain ⟨j⟩ := h.alphabet
  apply tendsto_pi_nhds.mpr
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(h.weighted_return s i j).abs.eventually_lt_const (by simpa)] with k hk
  rw [Real.dist_eq]
  rw [abs_mul] at hk
  apply lt_of_le_of_lt _ hk
  exact le_mul_of_one_le_right (abs_nonneg _) (le_trans
    (by exact_mod_cast (show 1 ≤ (block σ s (l k-s) j).length from h.nonempty_block ..))
    (le_abs_self _))

theorem PRIC.return_column (h : PRIC σ n l) (s : ℕ) (i j : A) :
    Tendsto (fun k => project (h.freq (n k+s)) (block σ s (l k-s) j) i)
      atTop (𝓝 0) := by
  have ht := ((h.column_limit s i j).comp (h.offset_length s)).sub (h.weighted_return s i j)
  rw [sub_zero] at ht
  apply ht.congr
  intro k
  simp only [Function.comp_apply, sizes_mat, Int.cast_natCast, project]
  change (num i (block σ s (l k-s) j)) - _ - _ = _
  ring

theorem PRIC.partial_return (h : PRIC σ n l) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (j : A) (w : List A), w.length ≤ (block σ s (l k-s) j).length →
      ‖project (h.freq (n k+s)) w - project (h.freq s) w‖ ≤ ε := by
  have ht : ∀ᶠ k in atTop, ∀ i j,
      |(h.freq (n k+s) i - h.freq s i) * (block σ s (l k-s) j).length| < ε := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h.weighted_return s i j).abs.eventually_lt_const (by simpa)
  filter_upwards [ht] with k hk
  intro j w hw
  rw [pi_norm_le_iff_of_nonneg hε.le]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  have he : project (h.freq (n k+s)) w i - project (h.freq s) w i =
      -((h.freq (n k+s) i - h.freq s i) * w.length) := by unfold project; ring
  have hi := hk i j
  rw [abs_mul] at hi
  rw [he,abs_neg,abs_mul]
  apply le_trans _ hi.le
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_nonneg (Nat.cast_nonneg w.length),
    abs_of_nonneg (Nat.cast_nonneg (block σ s (l k-s) j).length)]
  exact_mod_cast hw

end Price.Directive
