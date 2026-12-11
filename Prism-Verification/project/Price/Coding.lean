/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Price.CodeExtension
import Price.CodeSpectrum

/-! # PRICE section 11: from projected prefixes to measurable conjugacy

`PrefixModel.codingConclusion` and `PrefixModel.twoSidedCodingConclusion` construct the
unique invariant probability and the explicit conull isomorphism for the two shifts.
`PhaseCoding.torusPurePoint` supplies the character eigenbasis on a finite unit torus.
-/

open Set Function MeasureTheory

namespace Price.PrefixModel

variable {X E Y A : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y] [T2Space Y]
variable [CompactSpace Y] [FirstCountableTopology Y] [HasOuterApproxClosed Y]
variable [MeasurableSpace Y] [BorelSpace Y] [Countable A]
variable (D : PrefixModel X E A) (q : E →+ Y) (δ : Y) (hq : Continuous q)
variable (hδ : ∀ x, q (D.disp x 1) = δ) (hd : DenseRange fun n : ℕ => n • δ)
variable (hw : Injective D.word) (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
variable (hnull : ∀ a b, a ≠ b → ν ((q '' D.tile a) ∩ (q '' D.tile b)) = 0)

/-- One-sided conclusion from prefix geometry, density, and degree one. -/
noncomputable def codingConclusion : (D.toPhaseCoding q δ hq hδ hd hw).MeasuredRealization ν :=
  (D.toPhaseCoding q δ hq hδ hd hw).realize ν D.base (measurePreserving_add_right ν δ) hnull
    (fun η _hη hR => invariantProbability_eq_haar ν η δ hd hR)

/-- The conclusion for the natural extension with its actual invertible history shift. -/
noncomputable def twoSidedCodingConclusion [SecondCountableTopology X] :
    ((D.toPhaseCoding q δ hq hδ hd hw).naturalExtension D.shift_onto).MeasuredRealization ν := by
  let C := D.toPhaseCoding q δ hq hδ hd hw
  let z₀ := (C.present_onto D.shift_onto D.base).choose
  exact (C.naturalExtension D.shift_onto).realize ν z₀ (measurePreserving_add_right ν δ) hnull
    (fun η _hη hR => invariantProbability_eq_haar ν η δ hd hR)

section FiniteTorus

attribute [local instance 1100] instMeasureSpaceUnitAddCircle
attribute [local instance] instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

variable {d : Type*} [Fintype d] (Q : E →+ UnitAddTorus d) (v : UnitAddTorus d)
variable (hQ : Continuous Q) (hv : ∀ x, Q (D.disp x 1) = v)
variable (hdense : DenseRange fun n : ℕ => n • v)
variable (hdis : ∀ a b, a ≠ b → (volume : Measure (UnitAddTorus d)) ((Q '' D.tile a) ∩ (Q '' D.tile b)) = 0)

/-- Pure point spectrum for the very probability constructed by the one-sided theorem. -/
theorem codingPurePoint :
    let M := D.codingConclusion Q v hQ hv hdense hw volume hdis
    ∃ b : HilbertBasis (d → ℤ) ℂ (Lp ℂ 2 M.source), ∀ k,
      Lp.compMeasurePreserving D.shift M.invariant (b k) = UnitAddTorus.mFourier k v • b k := by
  let C := D.toPhaseCoding Q v hQ hv hdense hw
  obtain ⟨b, _, hb⟩ := C.torusPurePoint D.base v rfl hdis
  exact ⟨b, hb⟩

/-- The two-sided history shift has the same character eigenvalues and a complete eigenbasis. -/
theorem twoSidedCodingPurePoint [SecondCountableTopology X] :
    let C := D.toPhaseCoding Q v hQ hv hdense hw
    let M := D.twoSidedCodingConclusion Q v hQ hv hdense hw volume hdis
    ∃ b : HilbertBasis (d → ℤ) ℂ (Lp ℂ 2 M.source), ∀ k,
      Lp.compMeasurePreserving C.historyShift M.invariant (b k) = UnitAddTorus.mFourier k v • b k := by
  let C := D.toPhaseCoding Q v hQ hv hdense hw
  let z₀ := (C.present_onto D.shift_onto D.base).choose
  obtain ⟨b, _, hb⟩ := (C.naturalExtension D.shift_onto).torusPurePoint z₀ v rfl hdis
  exact ⟨b, hb⟩

end FiniteTorus
end Price.PrefixModel

namespace Price.PhaseCoding

variable {X Y A I : Type*} [TopologicalSpace X] [TopologicalSpace Y] (C : PhaseCoding X Y A I)

/-- Read one symbol from its unique cell on the conull phase set. -/
noncomputable def readSymbol (i : I) (y : C.core) : A := C.word (C.select y) i

theorem readSymbol_eq_iff (i : I) (y : C.core) (a : A) :
    C.readSymbol i y = a ↔ (C.rotation ^ C.time i) y.val ∈ C.cell a := by
  have hvisit : (C.rotation ^ C.time i) y.val ∈ C.cell (C.readSymbol i y) := by
    simpa only [C.phase_select, readSymbol] using C.visits (C.select y) i
  constructor
  · rintro rfl
    exact hvisit
  · intro ha
    by_contra hn
    have hr := C.mem_core.mp y.property (C.time i)
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hr _) _) hn ⟨hvisit, ha⟩

theorem readSymbol_phase (i : I) (x : X) (hx : C.phase x ∈ C.core) :
    C.readSymbol i ⟨C.phase x, hx⟩ = C.word x i := by
  simp only [readSymbol, C.select_phase]

theorem measurable_readSymbol [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace A] [Countable A]
    (i : I) : Measurable (C.readSymbol i) := by
  apply measurable_to_countable'
  intro a
  have eqn : C.readSymbol i ⁻¹' {a} =
      (fun y : C.core => (C.rotation ^ C.time i) y.val) ⁻¹' C.cell a := by
    ext y
    exact C.readSymbol_eq_iff i y a
  rw [eqn]
  exact (((C.rotation ^ C.time i).continuous.comp continuous_subtype_val).measurable)
    (C.closed_cell a).measurableSet

end Price.PhaseCoding
