import Price.Join
import Price.Variation
import Price.Criterion

/-! # Pure discrete spectrum for PRICE directives -/
open Filter Topology MeasureTheory Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

theorem LimitSystem.windows (L : LimitSystem h) : WindowCriterion L := by
  obtain ⟨K,R,hK⟩ := L.recorded
  refine ⟨K,1 / ((K:ℝ)+1),by positivity,?_⟩
  intro v hv
  let w (i : Fin (K+1)) := i.val • v
  have hw : w 0 = 0 := by simp [w]
  have hsw (i : Fin (K+1)) : ‖piVec L.f (w i)‖ ≤ 1 := by
    simp only [w,piVec_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
    have hi : (i.val:ℝ) ≤ K + (1:ℝ) := by exact_mod_cast i.isLt.le
    apply (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : (0:ℝ) < K+1)).mp hv).le
  choose B hB using fun i => variation L.f L.fnorm R (w i)
  obtain ⟨M,hM⟩ := Finite.exists_le B
  refine ⟨M,?_⟩
  intro n
  obtain ⟨y,m,S,c,hn,hs,hr,hc⟩ := hK w hw hsw (n+1)
  refine ⟨(S 0).card,transverseMoment L.f (traceChain (S 0)),fun i => traceChain (S i),c,
    by exact_mod_cast hn,hc,?_⟩
  intro i
  have hplus (e) (he : e ∈ S i) (hl : |layerZ (e.1 + w i)| ≤ m) :
      (e.1 + w i,e.2) ∈ S 0 := by
    refine (hs 0 _).mpr ⟨hl,?_⟩
    rw [hw,add_zero]
    exact ((hs i e).mp he).2
  have hminus (d) (hd : d ∈ S 0) (hl : |layerZ (d.1 - w i)| ≤ m) :
      (d.1 - w i,d.2) ∈ S i := by
    refine (hs i _).mpr ⟨hl,?_⟩
    have hd' := ((hs 0 d).mp hd).2
    rw [hw,add_zero] at hd'
    simpa only [sub_add_cancel] using hd'
  have ht := (hB i m (S 0) (S i) (hr 0) (hr i) hminus hplus).trans (hM i)
  rw [show piVec L.f (w i) = (i.val:ℝ) • piVec L.f v from piVec_scale _ _ _,
    smul_smul,mul_comm] at ht
  exact ht


/-- The degree is one for every directive satisfying PRIC. -/
theorem PRIC.degree_eq_one (H : PRIC σ a b) : H.degree = 1 := by
  obtain ⟨L⟩ := H.limit_exists
  exact L.degree_of_windows L.windows

variable [MeasurableSpace A] [BorelSpace A]

/-- The two-sided shift has a measure-theoretic torus realization. -/
theorem PRIC.realization (H : PRIC σ a b) (p : A) :
    Nonempty ((H.coding (H.origin 0) p (H.dense_rotation 0 p)).MeasuredRealization
      (haar (Coord p))) ∧ PisotConclusion σ :=
  H.realize_of_degree p H.degree_eq_one.le

/-- The E condition is unnecessary for the spectral conclusion. -/
theorem PRIC.pure_discrete (H : PRIC σ a b) : PisotConclusion σ := by
  obtain ⟨p⟩ := H.alphabet
  exact (H.realization p).2

/-- Pure discrete spectrum and a unique invariant probability for every PRICE directive. -/
theorem price_pisot (H : PRICE σ) : PisotConclusion σ := by
  obtain ⟨_,_,H,_⟩ := H
  exact H.pure_discrete

theorem price_conjecture : PRICEConjecture A :=
  fun _ H => price_pisot H

end Price.Directive
