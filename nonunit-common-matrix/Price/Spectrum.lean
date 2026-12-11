import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Pulling back a complete family of torus characters to a symbolic system -/

open MeasureTheory Filter UnitAddTorus
open scoped ENNReal

noncomputable section
namespace Price

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {T : X → X} {R : Y → Y}

/-- Same Koopman-operator predicate as the one in PaperLib. -/
def DiscreteSpectrum (T : X → X) (μ : Measure X) : Prop :=
  IsFiniteMeasure μ ∧ ∃ hT : MeasurePreserving T μ μ,
    (Submodule.span ℂ
      {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure = ⊤

/-- The invariant probability is unique, even among probabilities not a priori
known to have any spectral property. -/
def PureSystem (T : X → X) : Prop :=
  ∃ μ : Measure X, IsProbabilityMeasure μ ∧ DiscreteSpectrum T μ ∧
    ∀ η : Measure X, IsProbabilityMeasure η → MeasurePreserving T η η → η = μ

theorem spectrum_of_inverse (hμ : IsFiniteMeasure μ) (hT : MeasurePreserving T μ μ)
    {p : X → Y} {s : Y → X} (hp : MeasurePreserving p μ ν) (hs : MeasurePreserving s ν μ)
    (hinv : ∀ᵐ x ∂μ, s (p x) = x) (hcomm : ∀ x, p (T x) = R (p x))
    (hR : DiscreteSpectrum R ν) : DiscreteSpectrum T μ := by
  obtain ⟨_, hr, ht⟩ := hR
  let V := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ p hp
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT
  let W := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ R hr
  let D := Submodule.span ℂ {v : Lp ℂ 2 μ | ∃ c : ℂ, U v = c • v}
  have eq (g : Lp ℂ 2 ν) : U (V g) = V (W g) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (V g) hT,
      Lp.coeFn_compMeasurePreserving (W g) hp,
      hT.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hp),
      hp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hr)]
      with x h1 h2 h3 h4
    exact h1.trans (h3.trans ((congrArg g (hcomm x)).trans (h4.symm.trans h2.symm)))
  have hd : (⊤ : Submodule ℂ (Lp ℂ 2 ν)) ≤ D.topologicalClosure.comap V.toLinearMap := by
    rw [← ht]
    apply Submodule.topologicalClosure_minimal _ _
      (D.isClosed_topologicalClosure.preimage V.continuous)
    apply Submodule.span_le.mpr
    rintro g ⟨c, hc⟩
    apply D.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨c, (eq g).trans ((congrArg V hc).trans (V.map_smul c g))⟩
  refine ⟨hμ, hT, top_unique ?_⟩
  intro f _
  let g := Lp.compMeasurePreserving s hs f
  have hgf : V g = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving g hp,
      hp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hs), hinv]
      with x h1 h2 h3
    exact h1.trans (h2.trans (congrArg f h3))
  exact hgf ▸ (show V g ∈ D.topologicalClosure from hd (Submodule.mem_top (x := g)))

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

def haar (d : Type*) [Fintype d] : Measure (UnitAddTorus d) := volume

instance : IsProbabilityMeasure (haar d) := by unfold haar; infer_instance

theorem haar_preserving (a : UnitAddTorus d) :
    MeasurePreserving (fun x => a + x) (haar d) (haar d) := by
  unfold haar
  exact measurePreserving_add_left volume a

theorem monomial_add (k : d → ℤ) (a x : UnitAddTorus d) :
    mFourier k (a + x) = mFourier k a * mFourier k x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem torus_spectrum (a : UnitAddTorus d) :
    DiscreteSpectrum (fun x => a + x) (haar d) := by
  have hr := haar_preserving a
  refine ⟨inferInstance, hr, top_unique ?_⟩
  have ht := span_mFourierLp_closure_eq_top (d := d) (p := 2) (by simp)
  unfold haar at *
  rw [← ht]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro v ⟨k, rfl⟩
  refine ⟨mFourier k a, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (mFourierLp 2 k) hr,
    hr.quasiMeasurePreserving.ae (coeFn_mFourierLp 2 k),
    Lp.coeFn_smul (mFourier k a) (mFourierLp 2 k), coeFn_mFourierLp 2 k]
    with x hx h1 h2 h3
  exact hx.trans (h1.trans ((monomial_add k a x).trans
    ((congrArg (mFourier k a * ·) h3.symm).trans h2.symm)))

end Price
