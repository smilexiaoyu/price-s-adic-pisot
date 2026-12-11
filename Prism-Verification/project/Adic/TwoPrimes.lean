import Adic.Nontrivial
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases

/-! Non-vacuity check. The two rules differ, share a positive determinant-six
matrix, and may alternate with no constraint on the order. -/
open CommonMatrix Price Price.Directive Polynomial Matrix
noncomputable section
namespace Prism.TwoPrimes

def M : Matrix (Fin 2) (Fin 2) ℤ := !![7,1;1,1]

def rule (i : Bool) (a : Fin 2) : List (Fin 2) :=
  if i then (if a = 0 then [1,0,0,0,0,0,0,0] else [1,0])
  else (if a = 0 then [0,0,0,0,0,0,0,1] else [0,1])

theorem different : rule false ≠ rule true := by
  intro h
  have he := congrFun h 0
  simp [rule] at he

def family : Family (Fin 2) Bool where
  rule := rule
  matrix := M
  incidence_eq i := by
    ext a b
    cases i <;> fin_cases a <;> fin_cases b <;> decide

theorem primitive : Primitive family.matrix := by
  refine ⟨1,by decide,?_⟩
  rw [pow_one]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem determinant : family.matrix.det = 6 := by
  rw [det_fin_two]; decide

theorem rational : Irreducible (M.map (Int.castRingHom ℚ)).charpoly := by
  have h : (M.map (Int.castRingHom ℚ)).charpoly = X^2 - C 8 * X + C 6 := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,M]
  rw [h]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have he : (X^2 - C 8 * X + C 6 : ℚ[X]).natDegree = 2 := by
      simpa [sub_eq_add_neg] using
        (natDegree_quadratic (a := (1:ℚ)) (b := -8) (c := 6) one_ne_zero)
    rw [he]; decide
  intro q hq
  simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hq
  have e : ((q:ℝ)-4)^2 = Real.sqrt 10 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    have eh : (q:ℝ)^2 - 8 * q + 6 = 0 := by exact_mod_cast hq
    linarith
  have hirr : Irrational (Real.sqrt 10) := by
    have h10 : ¬ IsSquare (10 : ℕ) := by
      rintro ⟨t,ht⟩
      rcases le_or_gt t 3 with h|h
      · nlinarith
      · nlinarith
    simpa using irrational_sqrt_natCast_iff.mpr h10
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hh|hh
  · exact hirr.ne_rat (q-4) (by push_cast; linarith)
  · exact hirr.ne_rat (4-q) (by push_cast; linarith)

theorem pisot : IrreduciblePisot family.matrix := by
  change IrreduciblePisot M
  have he : (M.map (Int.castRingHom ℂ)).charpoly = X^2 - C 8 * X + C 6 := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,M]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have h0 := Real.sqrt_nonneg 10
  have hc : (Real.sqrt 10 : ℂ)^2 = 10 := by exact_mod_cast hr
  refine ⟨rational,4 + Real.sqrt 10,by linarith,?_,?_⟩
  · rw [he]
    simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
    push_cast
    linear_combination hc
  intro z hz
  rw [he] at hz
  simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hz
  have hf : (z - ((4 + Real.sqrt 10 : ℝ) : ℂ)) * (z - ((4 - Real.sqrt 10 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination hz - hc
  rcases mul_eq_zero.mp hf with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    rw [sub_eq_zero.mp h,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> nlinarith


theorem two_places : family.matrix.det.natAbs.primeFactors = {2,3} := by
  rw [determinant]
  change Nat.primeFactors 6 = _
  ext p
  rw [Nat.mem_primeFactors,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hp,h,_⟩
    rw [show 6 = 2 * 3 by decide, hp.dvd_mul] at h
    exact h.imp (fun h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      (fun h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  rintro (rfl|rfl) <;> decide

theorem all_orders (w : ℕ → Bool) :
    Geometric (by decide : 2 ≤ 2) (family.directive w) family.matrix
      (fun k => family.incidence_eq (w k)) :=
  Prism.all_directives _ _ _ _ primitive pisot
end Prism.TwoPrimes
