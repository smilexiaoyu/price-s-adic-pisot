import Moving.Main
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Noncommuting positive matrices, and the failure of a weaker stepwise Pisot test. -/
open Matrix CommonMatrix Price Price.Directive Polynomial
noncomputable section
namespace Drift.Example

def M : Mat := !![2,2;1,2]
def N : Mat := !![3,3;1,2]

def sigma : Rule (Fin 2) := fun a => if a = 0 then [0,0,1] else [0,0,1,1]
def tau : Rule (Fin 2) := fun a => if a = 0 then [0,0,0,1] else [0,0,0,1,1]

theorem counts_pair : incidence sigma = M ∧ incidence tau = N := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem pos : (∀ i j, 0 < M i j) ∧ (∀ i j, 0 < N i j) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem determinants : M.det = 2 ∧ N.det = 3 := by
  rw [det_fin_two,det_fin_two]
  decide

theorem columns :
    (∑ i, M i 0) = 3 ∧ (∑ i, M i 1) = 4 ∧ (∑ i, N i 0) = 4 ∧ (∑ i, N i 1) = 5 := by
  simp only [Fin.sum_univ_two]
  decide

theorem products : M*N = !![8,10;5,7] ∧ N*M = !![9,12;4,6] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [M,N,Matrix.mul_apply,Fin.sum_univ_two]

theorem noncommuting : ¬Commute M N := by
  intro h
  have e := h.eq
  rw [products.1,products.2] at e
  have hbad := congrArg (fun A : Mat => A 0 0) e
  exact (by decide : (8:ℤ) ≠ 9) hbad

theorem all_orders (s : Drift.Seq) (he : ∀ k, incidence (s k) = M ∨ incidence (s k) = N) :
    PureSystem (shift s 0) := by
  apply Drift.pair M N pos.1 pos.2 _ _ _ _ s he
  · rw [determinants.1]; decide
  · rw [determinants.2]; decide
  · intro j
    rw [determinants.1,Fin.sum_univ_two]
    fin_cases j <;> decide
  · intro j
    rw [determinants.2,Fin.sum_univ_two]
    fin_cases j <;> decide

theorem switching (w : ℕ → Bool) :
    PureSystem (shift (fun k => if w k then tau else sigma) 0) := by
  apply all_orders
  intro k
  cases hw : w k
  · exact Or.inl counts_pair.1
  · exact Or.inr counts_pair.2

end Drift.Example

namespace Drift.Negative

def C : Mat := !![1,1;1,4]
def D : Mat := !![5,1;1,1]

theorem positive : (∀ i j, 0 < C i j) ∧ (∀ i j, 0 < D i j) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem fails_strict_bound :
    C.det = 3 ∧ D.det = 4 ∧ (∑ i, C i 0) = 2 ∧ (∑ i, D i 1) = 2 := by
  rw [det_fin_two,det_fin_two,Fin.sum_univ_two,Fin.sum_univ_two]
  decide

theorem irreducible_C : Irreducible (C.map (Int.castRingHom ℚ)).charpoly := by
  have h : (C.map (Int.castRingHom ℚ)).charpoly = X^2 - Polynomial.C 5 * X + Polynomial.C 3 := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,C]
  rw [h]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have he : (X^2 - Polynomial.C 5 * X + Polynomial.C 3 : ℚ[X]).natDegree = 2 := by
      simpa [sub_eq_add_neg] using
        (natDegree_quadratic (a := (1:ℚ)) (b := -5) (c := 3) one_ne_zero)
    rw [he]; decide
  intro q hq
  simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hq
  have e : (2*(q:ℝ)-5)^2 = Real.sqrt 13 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    have eh : (q:ℝ)^2 - 5*q + 3 = 0 := by exact_mod_cast hq
    linarith
  have hI : Irrational (Real.sqrt 13) := by
    simpa using (by decide : Nat.Prime 13).irrational_sqrt
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hh|hh
  · exact hI.ne_rat (2*q-5) (by push_cast; linarith)
  · exact hI.ne_rat (5-2*q) (by push_cast; linarith)

theorem pisot_C : IrreduciblePisot C := by
  have he : (C.map (Int.castRingHom ℂ)).charpoly = X^2 - Polynomial.C 5 * X + Polynomial.C 3 := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,C]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have h0 := Real.sqrt_nonneg 13
  have hc : (Real.sqrt 13 : ℂ)^2 = 13 := by exact_mod_cast hr
  refine ⟨irreducible_C,(5 + Real.sqrt 13)/2,by linarith,?_,?_⟩
  · rw [he]
    simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
    push_cast
    linear_combination (1/4)*hc
  intro z hz
  rw [he] at hz
  simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hz
  have hf : (z - (((5 + Real.sqrt 13)/2 : ℝ) : ℂ)) *
      (z - (((5 - Real.sqrt 13)/2 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination hz - (1/4)*hc
  rcases mul_eq_zero.mp hf with hh|hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · right
    rw [sub_eq_zero.mp hh,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> nlinarith

theorem irreducible_D : Irreducible (D.map (Int.castRingHom ℚ)).charpoly := by
  have h : (D.map (Int.castRingHom ℚ)).charpoly = X^2 - Polynomial.C 6 * X + Polynomial.C 4 := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,D]
  rw [h]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have he : (X^2 - Polynomial.C 6 * X + Polynomial.C 4 : ℚ[X]).natDegree = 2 := by
      simpa [sub_eq_add_neg] using
        (natDegree_quadratic (a := (1:ℚ)) (b := -6) (c := 4) one_ne_zero)
    rw [he]; decide
  intro q hq
  simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hq
  have e : ((q:ℝ)-3)^2 = Real.sqrt 5 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    have eh : (q:ℝ)^2 - 6*q + 4 = 0 := by exact_mod_cast hq
    linarith
  have hI : Irrational (Real.sqrt 5) := by
    simpa using (by decide : Nat.Prime 5).irrational_sqrt
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hh|hh
  · exact hI.ne_rat (q-3) (by push_cast; linarith)
  · exact hI.ne_rat (3-q) (by push_cast; linarith)

theorem pisot_D : IrreduciblePisot D := by
  have he : (D.map (Int.castRingHom ℂ)).charpoly = X^2 - Polynomial.C 6 * X + Polynomial.C 4 := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,D]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h0 := Real.sqrt_nonneg 5
  have hc : (Real.sqrt 5 : ℂ)^2 = 5 := by exact_mod_cast hr
  refine ⟨irreducible_D,3 + Real.sqrt 5,by linarith,?_,?_⟩
  · rw [he]
    simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
    push_cast
    linear_combination (1)*hc
  intro z hz
  rw [he] at hz
  simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hz
  have hf : (z - ((3 + Real.sqrt 5 : ℝ) : ℂ)) *
      (z - ((3 - Real.sqrt 5 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination hz - (1)*hc
  rcases mul_eq_zero.mp hf with hh|hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · right
    rw [sub_eq_zero.mp hh,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> nlinarith

theorem product : C*D = !![6,2;9,5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [C,D,Matrix.mul_apply,Fin.sum_univ_two]

theorem expanding :
    ∃ x y : ℝ, 1 < x ∧ x < y ∧
      ((C*D).map (Int.castRingHom ℂ)).charpoly.IsRoot (x : ℂ) ∧
      ((C*D).map (Int.castRingHom ℂ)).charpoly.IsRoot (y : ℂ) := by
  have he : ((C*D).map (Int.castRingHom ℂ)).charpoly =
      X^2 - Polynomial.C 11 * X + Polynomial.C 12 := by
    rw [product,charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 73)
  have h0 : 0 < Real.sqrt 73 := by positivity
  have hc : (Real.sqrt 73 : ℂ)^2 = 73 := by exact_mod_cast hr
  refine ⟨(11 - Real.sqrt 73)/2,(11 + Real.sqrt 73)/2,by nlinarith,by linarith,?_,?_⟩
  all_goals
    rw [he]
    simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
    push_cast
    linear_combination (1/4)*hc

theorem not_pisot_product : ¬IrreduciblePisot (C*D) := by
  obtain ⟨x,y,hx,hxy,h1,h2⟩ := expanding
  rintro ⟨_,β,_,_,hs⟩
  have h (t : ℝ) (ht : 1 < t)
      (he : ((C*D).map (Int.castRingHom ℂ)).charpoly.IsRoot (t : ℂ)) : t = β := by
    rcases hs _ he with e|e
    · exact Complex.ofReal_injective e
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one ht)] at e
      exact False.elim (ht.not_ge e.le)
  exact hxy.ne ((h x hx h1).trans (h y (hx.trans hxy) h2).symm)

end Drift.Negative
