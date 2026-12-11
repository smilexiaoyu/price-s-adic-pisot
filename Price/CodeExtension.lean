/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Price.CodeCore

/-! # The two-sided natural extension

A history records the present one-sided point and all of its compatible pasts. Its
coordinates are pairs of a past depth and an original coordinate.
-/

open Function Set Topology MeasureTheory

namespace Price.PhaseCoding

variable {X Y A I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (C : PhaseCoding X Y A I)

def histories : Set (ℕ → X) := {z | ∀ n, C.shift (z (n + 1)) = z n}

theorem closed_histories [T2Space X] : IsClosed C.histories := by
  have eqn : C.histories = ⋂ n : ℕ, {z | C.shift (z (n + 1)) = z n} := by
    ext z
    simp [histories]
  rw [eqn]
  exact isClosed_iInter fun n => isClosed_eq (C.continuous_shift.comp (continuous_apply _))
    (continuous_apply _)

instance [CompactSpace X] [T2Space X] : CompactSpace C.histories :=
  isCompact_iff_compactSpace.mp C.closed_histories.isCompact

def present (z : C.histories) : X := z.val 0

theorem continuous_present : Continuous C.present := (continuous_apply 0).comp continuous_subtype_val

theorem present_onto (hs : Surjective C.shift) : Surjective C.present := by
  let prev (x : X) := (hs x).choose
  intro x
  refine ⟨⟨fun n => prev^[n] x, ?_⟩, rfl⟩
  intro n
  change C.shift (prev^[n.succ] x) = prev^[n] x
  rw [iterate_succ_apply']
  exact (hs _).choose_spec

def prepend (z : C.histories) : ℕ → X
  | 0 => C.shift (C.present z)
  | n + 1 => z.val n

def advance (z : C.histories) : C.histories :=
  ⟨C.prepend z, by intro n; cases n with
                   | zero => rfl
                   | succ n => exact z.property n⟩

def rewind (z : C.histories) : C.histories :=
  ⟨fun n => z.val (n + 1), fun n => z.property (n + 1)⟩

/-- The natural extension dynamics is an actual homeomorphism. -/
def historyShift : C.histories ≃ₜ C.histories where
  toFun := C.advance
  invFun := C.rewind
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact z.property 0
    | succ n => rfl
  continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun n => by
    cases n with
    | zero => exact C.continuous_shift.comp C.continuous_present
    | succ n => exact (continuous_apply n).comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun n =>
    (continuous_apply (n + 1)).comp continuous_subtype_val)

theorem phase_past (z : C.histories) (n : ℕ) :
    (C.rotation ^ (n : ℤ)) (C.phase (z.val n)) = C.phase (C.present z) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Nat.cast_succ, zpow_add_one, Homeomorph.mul_apply, ← C.intertwines, z.property]
    exact ih

/-- The same cells code the two-sided extension. Its orbit time for past depth `n`
and coordinate `i` is `time i - n`. -/
def naturalExtension (hs : Surjective C.shift) : PhaseCoding C.histories Y A (ℕ × I) where
  phase := C.phase ∘ C.present
  continuous_phase := C.continuous_phase.comp C.continuous_present
  onto := C.onto.comp (C.present_onto hs)
  shift := C.historyShift
  continuous_shift := C.historyShift.continuous
  rotation := C.rotation
  intertwines z := C.intertwines (C.present z)
  cell := C.cell
  closed_cell := C.closed_cell
  word z i := C.word (z.val i.1) i.2
  separates := by
    intro z w he
    apply Subtype.ext
    funext n
    exact C.separates (funext fun i => congrFun he (n, i))
  time i := C.time i.2 - i.1
  visits z i := by
    change (C.rotation ^ (C.time i.2 - (i.1 : ℤ))) (C.phase (C.present z)) ∈ _
    rw [← C.phase_past z i.1, ← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel]
    exact C.visits _ _

/-- The history shift inherits unique ergodicity over the same target probability. -/
theorem history_uniqueInvariant [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [Countable A]
    (hs : Surjective C.shift) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hR : MeasurePreserving C.rotation ν ν) (h : C.NullOverlaps ν)
    (unique_target : ∀ η : Measure Y, IsProbabilityMeasure η →
      MeasurePreserving C.rotation η η → η = ν) :
    ∃! μ : Measure C.histories, IsProbabilityMeasure μ ∧ MeasurePreserving C.historyShift μ μ :=
  (C.naturalExtension hs).existsUnique_invariantProbability ν hR h unique_target

end Price.PhaseCoding

namespace Price.PrefixModel

/-- Minimality and compactness supply the predecessor used by the natural extension. -/
theorem shift_onto {X E A : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup E] (D : PrefixModel X E A) : Surjective D.shift := by
  have hsub : (range fun n : ℕ => D.shift^[n] (D.shift D.base)) ⊆ range D.shift := by
    rintro _ ⟨n, rfl⟩
    exact ⟨D.shift^[n] D.base, (iterate_succ_apply' D.shift n D.base).symm.trans
      (iterate_succ_apply D.shift n D.base)⟩
  exact fun y => closure_minimal hsub (isCompact_range D.continuous_shift).isClosed
    (D.minimal (D.shift D.base) y)

end Price.PrefixModel
