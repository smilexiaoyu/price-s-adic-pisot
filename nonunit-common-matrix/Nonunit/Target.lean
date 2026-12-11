import CommonMatrix.Family
import Price.OneSide

/-! The statement uses the actual language shifts of the given directive.
No overlap, recurrence, balance or spectral witness is part of the input. -/
open CommonMatrix Price Price.Directive
namespace Nonunit

def PureDiscreteConjecture (I : Type*) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ F : Family (Fin n) I, Primitive F.matrix →
    1 < |F.matrix.det| → IrreduciblePisot F.matrix → ∀ w : ℕ → I,
    PureSystem (shift (F.directive w) 0) ∧ PureSystem (oneShift (F.directive w))

end Nonunit
