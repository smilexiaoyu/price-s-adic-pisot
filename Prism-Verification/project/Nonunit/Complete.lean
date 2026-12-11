import Nonunit.Systems
import Nonunit.Unary

/-! # Pure discrete spectrum for non-unimodular common-matrix directives -/

open CommonMatrix Price Price.Directive
namespace Nonunit

/-- The proof for two or more symbols works without fixing the index of the image lattice. -/
theorem nonsingular {n : ℕ} (hn : 2 ≤ n) {I : Type*} [Fintype I] [Nonempty I]
    (F : Family (Fin n) I) (hp : Primitive F.matrix) (hd : F.matrix.det ≠ 0)
    (hi : IrreduciblePisot F.matrix) (w : ℕ → I) :
    PureSystem (shift (F.directive w) 0) ∧ PureSystem (oneShift (F.directive w)) := by
  let _ : PaperLib.Pisot.Native.AlphabetSize n := ⟨by omega⟩
  let _ : Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card := ⟨hn⟩
  have h : DataOK F := ⟨by simpa using hn, hp,hd,hi⟩
  exact h.both w

/-- Every positive alphabet size, every finite nonempty family, every directive. -/
theorem pureDiscreteConjecture (I : Type*) [Fintype I] [Nonempty I] : PureDiscreteConjecture I := by
  intro n hn F hp hd hi w
  by_cases h : n = 1
  · subst n
    exact unary F hd w
  · exact nonsingular (by omega) F hp (by intro hz; simp [hz] at hd) hi w

end Nonunit
