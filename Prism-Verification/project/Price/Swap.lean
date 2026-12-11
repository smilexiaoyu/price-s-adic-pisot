import Price.Gap

/-! # A reduction to elementary squares in the integer lattice -/
open Matrix Filter Topology List
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ} {h : PRIC σ n l}

theorem LimitSystem.coalesces_of_swaps (L : LimitSystem h)
    (hs : ∀ a c : A, SlowPair σ L.cut [a,c] [c,a]) : Coalesces L := by
  intro j k z _ ht
  obtain ⟨a,b,he⟩ := signed_connectors z
  let U := a ++ [j]
  let V := b ++ [k]
  let X := U ++ V
  let Y := V ++ U
  have hslow : SlowPair σ L.cut X Y := slow_perm hs perm_append_comm
  unfold SlowPair at hslow
  have hlo := ((L.length_ratio a).max (L.length_ratio b)).add hslow
  rw [add_zero] at hlo
  have hhi := (L.length_ratio U).min (L.length_ratio V)
  filter_upwards [hlo.eventually_lt hhi (L.strict_interval j k z ht a b he)] with r hr
  intro hn
  have hp := h.total_pos (L.cut r)
  rw [max_div_div_right hp.le, min_div_div_right hp.le, ← add_div,div_lt_div_iff_of_pos_right hp] at hr
  have hh := hn.lower a b he
  apply (not_le_of_gt hr)
  exact_mod_cast hh

def LimitSystem.subseq (L : LimitSystem h) (φ : ℕ → ℕ) (hφ : StrictMono φ) : LimitSystem h where
  cut := L.cut ∘ φ
  f := L.f
  g := L.g
  K := L.K
  increasing := L.increasing.comp hφ
  generic := L.generic
  frequency := L.frequency.comp hφ.tendsto_atTop
  height := L.height.comp hφ.tendsto_atTop
  positive := L.positive
  faithful := L.faithful
  measurable := L.measurable
  finite := L.finite
  bounded := by
    obtain ⟨R,hR,hK⟩ := L.bounded
    exact ⟨R,fun j => hR (φ j),hK⟩
  mass := L.mass
  convergence i := (L.convergence i).comp hφ.tendsto_atTop

/-- An explicit scalar per ordered pair of letters at depth m. -/
def swapLoss (σ : Seq A) (m : ℕ) (a c : A) : ℝ :=
  (loss (block σ 0 m a ++ block σ 0 m c) (block σ 0 m c ++ block σ 0 m a) : ℝ) /
    total (mat σ 0 m)

theorem LimitSystem.degree_one_of_small (L : LimitSystem h)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ r in atTop, ∀ a c, swapLoss σ (L.cut r) a c < ε) :
    h.degree = 1 := by
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hev (i : ℕ) : ∃ᶠ r in atTop, ∀ a c, swapLoss σ (L.cut r) a c < d i :=
    hs _ (hd i)
  have ex (i m : ℕ) : ∃ r, m < r ∧ ∀ a c, swapLoss σ (L.cut r) a c < d i := by
    obtain ⟨r,hr,hh⟩ := frequently_atTop.mp (hev i) (m+1)
    exact ⟨r,hr,hh⟩
  choose ψ hψ using ex
  let φ : ℕ → ℕ := Nat.rec (ψ 0 0) (fun i v => ψ (i+1) v)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun i => (hψ (i+1) (φ i)).1
  have hb (i : ℕ) : ∀ a c, swapLoss σ (L.cut (φ i)) a c < d i := by
    cases i with
    | zero => exact (hψ 0 0).2
    | succ i => exact (hψ (i+1) (φ i)).2
  apply (L.subseq φ hφ).degree_one
  apply LimitSystem.coalesces_of_swaps
  intro a c
  have hpos (i : ℕ) : 0 ≤ swapLoss σ (L.cut (φ i)) a c :=
    div_nonneg (Nat.cast_nonneg _) (h.total_pos _).le
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht hpos (fun i => (hb i a c).le)
  simpa only [SlowPair,subseq,Function.comp_apply,flatMap_cons,flatMap_nil,append_nil,swapLoss] using hh

theorem LimitSystem.persistent_swap_loss (L : LimitSystem h) (hb : 1 < h.degree) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ r in atTop, ∃ a c, ε ≤ swapLoss σ (L.cut r) a c := by
  by_contra! hn
  apply hb.ne
  symm
  apply L.degree_one_of_small
  intro ε he
  simpa only [not_exists,not_le] using hn ε he

variable [MeasurableSpace A] [BorelSpace A]

/-- The missing estimate is stated explicitly. This is an implication. -/
theorem reduction_to_swaps (hs : ∀ (τ : Seq A) (a b : ℕ → ℕ) (H : PRIC τ a b),
    RecurrentLeft τ a → ∃ L : LimitSystem H, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ r in atTop, ∀ i j, swapLoss τ (L.cut r) i j < ε) : PRICEConjecture A := by
  apply reduction_to_degree
  intro τ a b H hE
  obtain ⟨L,hL⟩ := hs τ a b H hE
  exact (L.degree_one_of_small hL).le

end Price.Directive
