import Price.Directive
import Mathlib.Analysis.Complex.Norm

/-! # Families with a common incidence matrix

This file fixes the target using actual substitutions, their integer incidence
matrices, and the ordinary characteristic-polynomial Pisot condition.  No
spectral, tiling, coincidence, or recurrence conclusion is a field of the data.
-/

open Matrix Filter Topology
open Price.Directive

namespace CommonMatrix

variable (A I : Type*) [Fintype A] [DecidableEq A]

/-- All rules have the same column-count incidence matrix. -/
structure Family where
  rule : I → Rule A
  matrix : Matrix A A ℤ
  incidence_eq : ∀ i, incidence (rule i) = matrix

variable {A I}

def Family.directive (F : Family A I) (w : ℕ → I) : Seq A :=
  fun n => F.rule (w n)

theorem Family.mat_eq_pow (F : Family A I) (w : ℕ → I) (s n : ℕ) :
    mat (F.directive w) s n = F.matrix ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mat_append, ih, pow_succ]
    congr 1
    change incidence (block (F.directive w) (s+n) 1) = F.matrix
    have he : block (F.directive w) (s+n) 1 = F.rule (w (s+n)) := by
      funext i
      simp [block, Family.directive]
    rw [he, F.incidence_eq]

/-- A primitive integer matrix has a strictly positive power. -/
def Primitive (M : Matrix A A ℤ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ i j, 0 < (M ^ b) i j

/-- The usual irreducible Pisot condition, stated on the characteristic
polynomial rather than on a dynamical conclusion. -/
def IrreduciblePisot (M : Matrix A A ℤ) : Prop :=
  Irreducible ((M.map (Int.castRingHom ℚ)).charpoly) ∧
  ∃ β : ℝ, 1 < β ∧
    ((M.map (Int.castRingHom ℂ)).charpoly).IsRoot (β : ℂ) ∧
    ∀ z : ℂ, ((M.map (Int.castRingHom ℂ)).charpoly).IsRoot z →
      z = (β : ℂ) ∨ ‖z‖ < 1

/-- The hypotheses of the common-matrix conjecture.  Primitivity is explicit,
as usual for substitution shifts.  The alphabet has at least two letters. -/
structure PisotFamily (F : Family A I) : Prop where
  letters : 2 ≤ Fintype.card A
  primitive : Primitive F.matrix
  unimodular : IsUnit F.matrix.det
  pisot : IrreduciblePisot F.matrix

omit [Fintype A] in
theorem Family.matrix_nonneg [Nonempty I] (F : Family A I) (i j : A) :
    0 ≤ F.matrix i j := by
  obtain ⟨a⟩ := ‹Nonempty I›
  rw [← F.incidence_eq a]
  exact Int.natCast_nonneg _

theorem Family.nonerasing (F : Family A I) (hu : IsUnit F.matrix.det)
    (a : I) (j : A) : F.rule a j ≠ [] := by
  intro hnil
  have hzero (i : A) : F.matrix i j = 0 := by
    rw [← F.incidence_eq a]
    simp [incidence, counts, hnil]
  have he := congrArg (fun M : Matrix A A ℤ => M j j)
    (Matrix.nonsing_inv_mul F.matrix hu)
  simp [Matrix.mul_apply, hzero] at he

end CommonMatrix
