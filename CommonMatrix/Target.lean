import CommonMatrix.Family
import Price.OneSide

/-! # The unweakened spectral target

The directive is universally quantified without a recurrence restriction.
`PureSystem` means a unique invariant probability and density of the complex
linear span of all Koopman eigenvectors in the entire L² space.
-/

open Price Price.Directive

namespace CommonMatrix

variable (A I : Type*) [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
  [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

def PureDiscreteConjecture : Prop :=
  ∀ F : Family A I, PisotFamily F → ∀ w : ℕ → I,
    PureSystem (shift (F.directive w) 0) ∧
    PureSystem (oneShift (F.directive w))

end CommonMatrix
