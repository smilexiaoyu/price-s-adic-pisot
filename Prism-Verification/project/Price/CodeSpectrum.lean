/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Price.CodeCore
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Pure point spectrum on a finite-dimensional unit torus model -/

open Function Filter MeasureTheory Set Topology

namespace Price.PhaseCoding

variable {X Y A I : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [Countable A] (C : PhaseCoding X Y A I) (ν : Measure Y) (x₀ : X)

/-- Composition with the phase is a surjective complex-linear isometry of the full L² spaces. -/
noncomputable def phaseUnitary (hR : MeasurePreserving C.rotation ν ν) (h : C.NullOverlaps ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 (C.lifted ν x₀) := by
  let hp := C.phase_preserving ν x₀ hR h
  let hd : MeasurePreserving (C.decode x₀) ν (C.lifted ν x₀) := ⟨C.measurable_decode x₀, rfl⟩
  apply LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ C.phase hp)
  intro f
  let g := Lp.compMeasurePreserving (C.decode x₀) hd f
  refine ⟨g, Lp.ext ?_⟩
  have hg := hp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hd)
  have hx := hp.quasiMeasurePreserving.ae (C.ae_core ν hR h)
  filter_upwards [Lp.coeFn_compMeasurePreserving g hp, hg, hx] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans (congrArg (fun t : X => f t) (C.decode_phase x₀ x h₃)))

private noncomputable def transportBasis {U V K : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e : U ≃ₗᵢ[ℂ] V) (B : HilbertBasis K ℂ U) : HilbertBasis K ℂ V :=
  ⟨e.symm.trans B.repr⟩

-- Match the normalized Haar measure used by Mathlib's multidimensional Fourier basis.
attribute [local instance 1100] instMeasureSpaceUnitAddCircle
attribute [local instance] instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

variable {d : Type*} [Fintype d]

private theorem character_add (k : d → ℤ) (x y : UnitAddTorus d) :
    UnitAddTorus.mFourier k (x + y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

/-- There is a Hilbert basis of Koopman eigenvectors with the usual character eigenvalues.
This uses the normalized volume and the full multidimensional Fourier basis. -/
theorem torusPurePoint (T : PhaseCoding X (UnitAddTorus d) A I) (δ : UnitAddTorus d)
    (hδ : T.rotation = Homeomorph.addRight δ) (h : T.NullOverlaps volume) :
    ∃ b : HilbertBasis (d → ℤ) ℂ (Lp ℂ 2 (T.lifted volume x₀)),
      ∃ hs : MeasurePreserving T.shift (T.lifted volume x₀) (T.lifted volume x₀),
        ∀ k, Lp.compMeasurePreserving T.shift hs (b k) = UnitAddTorus.mFourier k δ • b k := by
  classical
  have hR : MeasurePreserving T.rotation volume volume := by
    rw [hδ]
    exact measurePreserving_add_right volume δ
  let e := T.phaseUnitary volume x₀ hR h
  let b : HilbertBasis (d → ℤ) ℂ (Lp ℂ 2 (T.lifted volume x₀)) :=
    transportBasis e (UnitAddTorus.mFourierBasis (d := d))
  let hp := T.phase_preserving volume x₀ hR h
  let hs := T.lifted_invariant volume x₀ hR h
  refine ⟨b, hs, fun k => Lp.ext ?_⟩
  have hb : b k = e ((UnitAddTorus.mFourierBasis (d := d)) k) := rfl
  have hk : (fun x => b k x) =ᵐ[T.lifted volume x₀] (fun x => UnitAddTorus.mFourier k (T.phase x)) := by
    rw [hb]
    have h₁ := Lp.coeFn_compMeasurePreserving ((UnitAddTorus.mFourierBasis (d := d)) k) hp
    have h₂ := hp.quasiMeasurePreserving.ae (UnitAddTorus.coeFn_mFourierLp 2 k)
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    exact hx₁.trans (by simpa only [comp_apply, UnitAddTorus.coe_mFourierBasis] using hx₂)
  filter_upwards [Lp.coeFn_compMeasurePreserving (b k) hs, hs.quasiMeasurePreserving.ae hk,
    Lp.coeFn_smul (UnitAddTorus.mFourier k δ) (b k), hk] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃]
  change b k (T.shift x) = UnitAddTorus.mFourier k δ * b k x
  rw [h₂, h₄, T.intertwines, hδ]
  exact (character_add k (T.phase x) δ).trans (mul_comm _ _)

end Price.PhaseCoding
