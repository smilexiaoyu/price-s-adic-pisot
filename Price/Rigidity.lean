import Price.Returns

/-! # A maximum principle for positive recurrent incidence products -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ}

theorem PRIC.transfer_identity (h : PRIC σ n l) (s m : ℕ) (i : A) (c : ℝ) :
    c * h.freq s i * scale (block σ s m) (h.freq (s+m)) =
      ∑ j, num i (block σ s m j) * (c * h.freq (s+m) j) := by
  have hp := h.scale_pos m (h.freq_spec (s+m))
  rw [h.compatible s m, push, mul_assoc, div_mul_cancel₀ _ hp.ne', mul_sum]
  exact sum_congr rfl fun j _ => by ring

def SubVolume (h : PRIC σ n l) (V : ℕ → A → ℝ) : Prop :=
  ∀ s m i, V s i * scale (block σ s m) (h.freq (s+m)) ≤
    ∑ j, num i (block σ s m j) * V (s+m) j

theorem PRIC.propagate (h : PRIC σ n l) {V : ℕ → A → ℝ} (hV : SubVolume h V)
    (s m : ℕ) (c : ℝ) (hup : ∀ j, V (s+m) j ≤ c * h.freq (s+m) j) (i : A) :
    V s i ≤ c * h.freq s i ∧
    (V s i = c * h.freq s i → ∀ j, 0 < mat σ s m i j → V (s+m) j = c * h.freq (s+m) j) := by
  have hp := h.scale_pos m (h.freq_spec (s+m))
  have he (j : A) (_ : j ∈ univ) : num i (block σ s m j) * V (s+m) j ≤
      num i (block σ s m j) * (c * h.freq (s+m) j) :=
    mul_le_mul_of_nonneg_left (hup j) (num_nonneg _ _)
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [h.transfer_identity]
    exact (hV s m i).trans (sum_le_sum he)
  · intro ha j hj
    by_contra hn
    have hlt := (hV s m i).trans_lt (sum_lt_sum he ⟨j,mem_univ j,
      mul_lt_mul_of_pos_left (lt_of_le_of_ne (hup j) hn)
        (show 0 < (mat σ s m i j : ℝ) by exact_mod_cast hj)⟩)
    rw [ha,h.transfer_identity] at hlt
    exact lt_irrefl _ hlt

/-- The upper return estimate is needed only at level zero. No uniform estimate
for inverse matrices and no lower semicontinuity are used. -/
theorem PRIC.volume_rigidity (h : PRIC σ n l) {V : ℕ → A → ℝ} (hV : SubVolume h V)
    (hr : ∀ i c, V 0 i < c * h.freq 0 i → ∀ᶠ k in atTop, V (n k) i < c * h.freq (n k) i) :
    ∃ r : ℝ, ∀ s i, V s i = r * h.freq s i := by
  let _ := h.alphabet
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun j => V 0 j / h.freq 0 j) univ_nonempty
  let r := V 0 a / h.freq 0 a
  have hv (s : ℕ) (i : A) : V s i ≤ r * h.freq s i := by
    by_contra! hn
    have hn' : r < V s i / h.freq s i := (lt_div_iff₀ (h.freq_pos s i)).mpr hn
    obtain ⟨c,hc,hc'⟩ := exists_between hn'
    have h₁ : ∀ᶠ k in atTop, ∀ j, V (n k) j ≤ c * h.freq (n k) j := by
      apply eventually_all.mpr
      intro j
      have hj := (div_lt_iff₀ (h.freq_pos 0 j)).mp ((ha j (mem_univ _)).trans_lt hc)
      exact (hr j c hj).mono fun _ he => he.le
    obtain ⟨k,hk,hs⟩ := (h₁.and (h.times.tendsto_atTop.eventually (eventually_ge_atTop s))).exists
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hs
    rw [hm] at hk
    exact not_lt_of_ge ((div_le_iff₀ (h.freq_pos s i)).mpr (h.propagate hV s m c hk i).1) hc'
  have he : V 0 a = r * h.freq 0 a := (div_mul_cancel₀ _ (h.freq_pos 0 a).ne').symm
  have ht : ∀ᶠ m in atTop, ∀ j, V m j = r * h.freq m j := by
    filter_upwards [h.primitive 0] with m hm
    simpa only [zero_add] using
      (fun j => (h.propagate hV 0 m r (hv _) a).2 he j (hm a j))
  have h0 (i : A) : V 0 i = r * h.freq 0 i := by
    by_contra hn
    obtain ⟨k,hk,he'⟩ := ((hr i r (lt_of_le_of_ne (hv 0 i) hn)).and
      (h.times.tendsto_atTop.eventually ht)).exists
    exact hk.ne (he' i)
  refine ⟨r,fun s j => ?_⟩
  obtain ⟨i,hi⟩ := h.column 0 s j
  simpa only [zero_add] using (h.propagate hV 0 s r (hv _) i).2 (h0 i) j hi

end Price.Directive
