import Nonunit.Example

/-! Dropping transverse contraction. The pair M, M + I fails the Pisot hypothesis. -/
open CommonMatrix Matrix Polynomial Filter
noncomputable section
namespace Twin.Negative

abbrev M := Nonunit.Example.M
def K : Matrix (Fin 2) (Fin 2) ℤ := M + 1

theorem commuting : Commute M K := (Commute.refl M).add_right (Commute.one_right M)

theorem positive (i j : Fin 2) : 0 < K i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem primitive : Primitive K := ⟨1,by decide,by rw [pow_one]; exact positive⟩

theorem determinant : K.det = 7 := by
  rw [det_fin_two]
  decide

theorem rational : Irreducible (K.map (Int.castRingHom ℚ)).charpoly := by
  have h : (K.map (Int.castRingHom ℚ)).charpoly = X^2 - C 6 * X + C 7 := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,K,M,Nonunit.Example.M,Matrix.one_apply]
  rw [h]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have he : (X^2 - C 6 * X + C 7 : ℚ[X]).natDegree = 2 := by
      simpa [sub_eq_add_neg] using
        (natDegree_quadratic (a := (1:ℚ)) (b := -6) (c := 7) one_ne_zero)
    rw [he]; decide
  intro q hq
  simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hq
  have e : ((q:ℝ)-3)^2 = Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    have eh : (q:ℝ)^2 - 6*q + 7 = 0 := by exact_mod_cast hq
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hh|hh
  · exact irrational_sqrt_two.ne_rat (q-3) (by push_cast; linarith)
  · exact irrational_sqrt_two.ne_rat (3-q) (by push_cast; linarith)

abbrev R (A : Matrix (Fin 2) (Fin 2) ℤ) := A.map (Int.castRingHom ℝ)
def v (r : ℝ) : Fin 2 → ℝ := ![1+r,1]

theorem symmetric : (R M)ᵀ = R M ∧ (R K)ᵀ = R K := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R,K,M,Nonunit.Example.M,Matrix.one_apply]

theorem eig (r : ℝ) (hr : r^2 = 2) :
    R M *ᵥ v r = (2+r) • v r ∧ R K *ᵥ v r = (3+r) • v r := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [R,K,v,M,Nonunit.Example.M,Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      <;> nlinarith

theorem common :
    (∀ i, 0 < v (Real.sqrt 2) i) ∧
    R M *ᵥ v (Real.sqrt 2) = (2+Real.sqrt 2) • v (Real.sqrt 2) ∧
    R K *ᵥ v (Real.sqrt 2) = (3+Real.sqrt 2) • v (Real.sqrt 2) := by
  refine ⟨?_,eig _ (Real.sq_sqrt (by norm_num))⟩
  intro i
  fin_cases i <;> norm_num [v]; positivity

theorem expanding : 1 < 3 - Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem transverse :
    v (Real.sqrt 2) ⬝ᵥ v (-Real.sqrt 2) = 0 ∧
    R M *ᵥ v (-Real.sqrt 2) = (2-Real.sqrt 2) • v (-Real.sqrt 2) ∧
    R K *ᵥ v (-Real.sqrt 2) = (3-Real.sqrt 2) • v (-Real.sqrt 2) ∧
    Tendsto (fun m : ℕ => ((R K)^m *ᵥ v (-Real.sqrt 2)) 1) atTop atTop := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have e := eig (-Real.sqrt 2) (by rw [neg_sq,hr])
  simp only [← sub_eq_add_neg] at e
  refine ⟨?_,e.1,e.2,?_⟩
  · norm_num [v,dotProduct,Fin.sum_univ_two]
    nlinarith
  have h (m : ℕ) : (R K)^m *ᵥ v (-Real.sqrt 2) = (3-Real.sqrt 2)^m • v (-Real.sqrt 2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,e.2,smul_smul,pow_succ]
  simpa only [h,Pi.smul_apply,smul_eq_mul,show v (-Real.sqrt 2) 1 = 1 from rfl,mul_one]
    using (show Tendsto (fun m : ℕ => (3-Real.sqrt 2)^m) atTop atTop from
      tendsto_pow_atTop_atTop_of_one_lt expanding)

theorem not_pisot : ¬ IrreduciblePisot K := by
  rintro ⟨_,b,_,_,hs⟩
  have hc : (K.map (Int.castRingHom ℂ)).charpoly = X^2 - C 6 * X + C 7 := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,K,M,Nonunit.Example.M,Matrix.one_apply]
  have eq (r : ℝ) (hr : r^2 = 2) (h : 1 < 3+r) : 3+r = b := by
    have hz : (K.map (Int.castRingHom ℂ)).charpoly.IsRoot ((3+r : ℝ) : ℂ) := by
      rw [hc]
      simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
      push_cast
      have hrr : (r : ℂ)^2 = 2 := by exact_mod_cast hr
      linear_combination hrr
    rcases hs _ hz with he|he
    · exact Complex.ofReal_injective he
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one h)] at he
      linarith
  have hp : 0 < Real.sqrt 2 := by positivity
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linarith [eq _ hr (by linarith),eq (-Real.sqrt 2) (by rw [neg_sq,hr]) (by linarith [expanding])]

end Twin.Negative
