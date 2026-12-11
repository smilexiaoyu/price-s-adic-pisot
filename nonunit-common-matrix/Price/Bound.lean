import Price.Selection
import Price.Disjoint

/-! # A common bounded region for all selected prisms -/
open Filter Topology Set MeasureTheory
open scoped symmDiff
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ}

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem PRIC.freq_norm (h : PRIC σ n l) (s : ℕ) : ‖h.freq s‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [Real.norm_eq_abs, abs_of_pos (h.freq_pos s a),← h.freq_sum (h.freq_spec s)]
  exact Finset.single_le_sum (fun i _ => (h.freq_pos s i).le) (Finset.mem_univ _)

theorem PRIC.uniform_band (h : PRIC σ n l) (b : ℕ → ℕ) (h0 : b 0 = 0)
    (hs : ∀ j : ℕ, ∀ i,
        Mutual ((1/2 : ℝ)^j) (tile (h.freq (b (j+1))) (h.origin (b (j+1))) i)
          (tile (h.freq (b j)) (h.origin (b j)) i)) :
    ∃ R : ℝ, ∀ j i, ∀ u ∈ h.band (b j) i, ‖u‖ ≤ R := by
  obtain ⟨D,hD⟩ := h.freq_spec 0
  have he : 0 ≤ D := by
    obtain ⟨a⟩ := h.alphabet
    exact (abs_nonneg _).trans (hD _ (letter_mem σ 0 a) a)
  have hb (j : ℕ) (i : A) : ∀ v ∈ tile (h.freq (b j)) (h.origin (b j)) i,
      ‖v‖ ≤ D + 2 - 2 * (1/2 : ℝ)^j := by
    induction j with
    | zero =>
      rw [h0,pow_zero,mul_one,add_sub_cancel_right]
      have hc : IsClosed {v : A → ℝ | ‖v‖ ≤ D} := isClosed_le continuous_id.norm continuous_const
      intro v hv
      apply closure_minimal _ hc hv
      rintro _ ⟨m,_,rfl⟩
      change ‖disp (h.freq 0) (h.origin 0) m‖ ≤ D
      rw [pi_norm_le_iff_of_nonneg he]
      exact fun a => by rw [Real.norm_eq_abs]; exact hD _ ((h.origin 0).property 0 m) a
    | succ j ih =>
      intro v hv
      obtain ⟨w,hw,hvw⟩ := (hs j i).1 v hv
      rw [dist_eq_norm] at hvw
      rw [pow_succ]
      linarith [ih w hw,norm_sub_norm_le v w]
  refine ⟨D+3,fun j i => ?_⟩
  rintro _ ⟨v,hv,t,ht,rfl⟩
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have ht' := (mul_le_of_le_one_left (norm_nonneg (h.freq (b j))) ht.2).trans (h.freq_norm (b j))
  linarith [hb j i v hv,show 0 ≤ (1/2 : ℝ)^j by positivity]

def markSet (f : A → ℝ) (K : Set (A → ℝ)) (z : A → ℤ) :=
  (fun y => piVec f z + y) ⁻¹' K

theorem positive_joint_eventually {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S T : Set X} {U V : ℕ → Set X} (hs : 0 < μ (S ∩ T))
    (h₁ : Tendsto (fun j => μ (U j ∆ S)) atTop (𝓝 0))
    (h₂ : Tendsto (fun j => μ (V j ∆ T)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, 0 < μ (U j ∩ V j) := by
  have ht := h₁.add h₂
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const hs] with j hj
  by_contra! hn
  have hsub : S ∩ T ⊆ ((U j ∆ S) ∪ (V j ∆ T)) ∪ (U j ∩ V j) := by
    intro x hx
    by_cases ha : x ∈ U j
    · by_cases hb : x ∈ V j
      · exact Or.inr ⟨ha,hb⟩
      · exact Or.inl (Or.inr (Or.inr ⟨hx.2,hb⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hx.1,ha⟩))
  exact (not_le_of_gt hj) ((measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) hn).trans (add_zero _).le)))

end Price.Directive
