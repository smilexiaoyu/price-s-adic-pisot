import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The character criterion for a dense forward orbit on a finite-dimensional torus -/

noncomputable section
open MeasureTheory Filter Topology Set UnitAddTorus Finset
namespace Price.Directive

attribute [local instance 1100] instMeasureSpaceUnitAddCircle
attribute [local instance] instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

variable {d : Type*} [Fintype d]

/-- Integration of continuous complex test functions against a probability measure. -/
private def integrate (μ : Measure (UnitAddTorus d)) [IsProbabilityMeasure μ] :
    C(UnitAddTorus d, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f => integral_const_mul c f }
    1 (fun f => by
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (Eventually.of_forall fun x => f.norm_coe_le_norm x))

private theorem character_add (k : d → ℤ) (x y : UnitAddTorus d) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem integral_character_zero (x : UnitAddTorus d) (k : d → ℤ)
    (hk : mFourier k x ≠ 1) (μ : Measure (UnitAddTorus d))
    (hp : MeasurePreserving (fun y => y + x) μ μ) :
    ∫ y, mFourier k y ∂μ = 0 := by
  have he := hp.integral_comp (Homeomorph.addRight x).toMeasurableEquiv.measurableEmbedding
    (mFourier k)
  simp only [character_add, integral_mul_const] at he
  by_contra hn
  exact hk ((mul_eq_left₀ hn).mp he)

/-- Under the character criterion, every translation-invariant orbit measure is Haar. -/
private theorem invariant_eq_volume (x : UnitAddTorus d)
    (hx : ∀ k : d → ℤ, k ≠ 0 → mFourier k x ≠ 1)
    (μ : Measure (UnitAddTorus d)) [IsProbabilityMeasure μ]
    (hp : MeasurePreserving (fun y => y + x) μ μ) : μ = volume := by
  have he : integrate μ = integrate (volume : Measure (UnitAddTorus d)) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top)
    rintro _ ⟨k, rfl⟩
    change (∫ y, mFourier k y ∂μ) = ∫ y, mFourier k y
    by_cases h : k = 0
    · subst k
      simp [mFourier_zero]
    · rw [integral_character_zero x k (hx k h) μ hp,
        integral_character_zero x k (hx k h) volume (measurePreserving_add_right volume x)]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(UnitAddTorus d, ℂ) := ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg := DFunLike.congr_fun he g
  change (∫ y, (f y : ℂ) ∂μ) = ∫ y, (f y : ℂ) at hg
  simpa only [integral_complex_ofReal, Complex.ofReal_inj] using hg

/-- Kronecker's character criterion for the nonnegative multiples of a torus point. -/
theorem denseRange_nsmul_of_mFourier (x : UnitAddTorus d)
    (hx : ∀ k : d → ℤ, k ≠ 0 → mFourier k x ≠ 1) : DenseRange (fun t : ℕ => t • x) := by
  let S := range (fun t : ℕ => t • x)
  have hcont : Continuous (fun y : UnitAddTorus d => y + x) := continuous_id.add continuous_const
  have hinv : MapsTo (fun y => y + x) S S := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t+1, succ_nsmul _ _⟩
  obtain ⟨μ, hp, _, hprob, hsupport⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
      (isClosed_closure (s := S)).isCompact (range_nonempty _).closure hcont.continuousOn
      (hinv.closure hcont) hcont.measurable
  rw [invariant_eq_volume x hx μ hp, Measure.support_eq_univ] at hsupport
  exact fun y => hsupport (mem_univ y)

/-- The Fourier character indexed by an integer row evaluates its circle-valued sum. -/
private theorem character_sum (k : d → ℤ) (x : UnitAddTorus d) :
    mFourier k x = ((∑ i, k i • x i).toCircle : ℂ) := by
  classical
  suffices ∀ t : Finset d, (∏ i ∈ t, (fourier (k i)) (x i)) =
      ((∑ i ∈ t, k i • x i).toCircle : ℂ) from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, fourier_apply, AddCircle.toCircle_add, Circle.coe_mul]

/-- In real coordinates it suffices that only the zero integer row takes an integer value. -/
theorem denseRange_nsmul_of_no_integer_relation (v : d → ℝ)
    (hv : ∀ (k : d → ℤ) (m : ℤ), ∑ i, (k i : ℝ) * v i = m → k = 0) :
    DenseRange (fun t : ℕ => t • (fun i => (v i : UnitAddCircle))) := by
  apply denseRange_nsmul_of_mFourier
  intro k hk he
  rw [character_sum] at he
  have hzero : ∑ i, k i • (v i : UnitAddCircle) = 0 := by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.coe_injective
    simpa only [AddCircle.toCircle_zero, Circle.coe_one] using he
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hcast : ((∑ i, (k i : ℝ) * v i : ℝ) : UnitAddCircle) = 0 := by
    change π _ = 0
    simpa only [← zsmul_eq_mul, map_sum, map_zsmul, π, QuotientAddGroup.mk'_apply] using hzero
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hcast
  exact hk (hv k m (by simpa only [zsmul_eq_mul, mul_one] using hm.symm))

end Price.Directive
