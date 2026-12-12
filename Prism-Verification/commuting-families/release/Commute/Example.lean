import Commute.Main
import Nonunit.Example

/-! The determinant 2 and -7 pair, all column arrangements and two specializations. -/
open CommonMatrix Price Price.Directive Polynomial Matrix
noncomputable section
namespace Twin.Example

abbrev M := Nonunit.Example.M
def N : Matrix (Fin 2) (Fin 2) ℤ := !![9,4;4,1]
def sigma : Rule (Fin 2) := Nonunit.Example.rule false
def tau : Rule (Fin 2) := fun a =>
  if a = 0 then List.replicate 9 0 ++ List.replicate 4 1
  else List.replicate 4 0 ++ [1]

theorem count_sigma : incidence sigma = M := Nonunit.Example.family.incidence_eq false
theorem count_tau : incidence tau = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem words_do_not_commute :
    (tau 0).flatMap sigma ≠ (sigma 0).flatMap tau := by decide

theorem eqn : N = M^2 - 1 := by
  ext i j
  rw [pow_two,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> decide

theorem commuting : Commute M N := by
  rw [eqn]
  exact ((Commute.refl M).pow_right 2).sub_right (Commute.one_right _)

theorem determinants : M.det = 2 ∧ N.det = -7 := by
  refine ⟨Nonunit.Example.determinant,?_⟩
  rw [det_fin_two]
  decide

theorem no_common_base (D : Matrix (Fin 2) (Fin 2) ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ¬ (D^a = M ∧ D^b = N) := by
  rintro ⟨h1,h2⟩
  have hd : D.det ^ a = 2 := by rw [← det_pow, h1, determinants.1]
  have he : D.det ^ b = -7 := by rw [← det_pow, h2, determinants.2]
  have hD : D.det ∣ 2 := by rw [← hd]; exact dvd_pow_self _ ha.ne'
  have hE : D.det ∣ -7 := by rw [← he]; exact dvd_pow_self _ hb.ne'
  have hu : D.det ∣ 1 := by
    rw [show (1:ℤ) = 2 * 4 + -7 by decide]
    exact dvd_add (dvd_mul_of_dvd_left hD _) hE
  have hu' := (isUnit_of_dvd_one hu).pow a
  rw [hd,Int.isUnit_iff] at hu'
  omega

theorem primitive_N : Primitive N := by
  refine ⟨1,by decide,?_⟩
  rw [pow_one]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem rational_N : Irreducible (N.map (Int.castRingHom ℚ)).charpoly := by
  have h : (N.map (Int.castRingHom ℚ)).charpoly = X^2 - C 10 * X + C (-7) := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,N]
  rw [h]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have he : (X^2 - C 10 * X + C (-7) : ℚ[X]).natDegree = 2 := by
      simpa [sub_eq_add_neg] using
        (natDegree_quadratic (a := (1:ℚ)) (b := -10) (c := -7) one_ne_zero)
    rw [he]; decide
  intro q hq
  simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hq
  have e : (((q:ℝ)-5)/4)^2 = Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    have eh : (q:ℝ)^2 - 10*q + -7 = 0 := by exact_mod_cast hq
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hh|hh
  · exact irrational_sqrt_two.ne_rat ((q-5)/4) (by push_cast; linarith)
  · exact irrational_sqrt_two.ne_rat ((5-q)/4) (by push_cast; linarith)

theorem pisot_N : IrreduciblePisot N := by
  have he : (N.map (Int.castRingHom ℂ)).charpoly = X^2 - C 10 * X + C (-7) := by
    rw [charpoly_fin_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,det_fin_two,N]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h0 := Real.sqrt_nonneg 2
  have hc : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast hr
  refine ⟨rational_N,5 + 4*Real.sqrt 2,by linarith,?_,?_⟩
  · rw [he]
    simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
    push_cast
    linear_combination 16*hc
  intro z hz
  rw [he] at hz
  simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hz
  have hf : (z - ((5 + 4*Real.sqrt 2 : ℝ) : ℂ)) *
      (z - ((5 - 4*Real.sqrt 2 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination hz - 16*hc
  rcases mul_eq_zero.mp hf with hh|hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · right
    rw [sub_eq_zero.mp hh,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> nlinarith

theorem all_orders (s : Price.Directive.Seq (Fin 2))
    (he : ∀ k, incidence (s k) = M ∨ incidence (s k) = N) :
    PureSystem (shift s 0) := by
  have hm (i j : Fin 2) : 0 ≤ M i j := by
    rw [← count_sigma]; exact Int.natCast_nonneg _
  have hn (i j : Fin 2) : 0 ≤ N i j := by
    rw [← count_tau]; exact Int.natCast_nonneg _
  exact Twin.pair (by decide) M N hm hn Nonunit.Example.primitive primitive_N
    Nonunit.Example.pisot pisot_N commuting s he

theorem switching (w : ℕ → Bool) :
    PureSystem (shift (fun k => if w k then tau else sigma) 0) := by
  apply all_orders
  intro k
  cases hw : w k
  · exact Or.inl count_sigma
  · exact Or.inr count_tau

theorem diagonal {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hp : Primitive A) (hi : IrreduciblePisot A) (s : Price.Directive.Seq (Fin n))
    (he : ∀ k, incidence (s k) = A) : PureSystem (shift s 0) := by
  have h (i j : Fin n) : 0 ≤ A i j := by rw [← he 0]; exact Int.natCast_nonneg _
  exact Twin.pair hn A A h h hp hp hi hi (Commute.refl A) s fun k => Or.inl (he k)

theorem square {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, 0 ≤ A i j) (hp : Primitive A) (hi : IrreduciblePisot A)
    (s : Price.Directive.Seq (Fin n))
    (he : ∀ k, incidence (s k) = A ∨ incidence (s k) = A^2) :
    PureSystem (shift s 0) := by
  have hp2 : Primitive (A^2) := by
    obtain ⟨p,hp,hpos⟩ := hp
    refine ⟨p,hp,fun i j => ?_⟩
    rw [← pow_mul,two_mul,pow_add,Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ => (mul_pos (hpos i k) (hpos k j)).le)
      ⟨i, Finset.mem_univ _, mul_pos (hpos i i) (hpos i j)⟩
  have hi2 : IrreduciblePisot (A^2) := by
    have hir := hi.pow_irreducible (show 0 < 2 by decide)
    obtain ⟨_,b,hb,hr,hs⟩ := hi
    have hpow := map_pow (Int.castRingHom ℂ).mapMatrix A 2
    simp only [RingHom.mapMatrix_apply] at hpow
    refine ⟨hir,b^2, one_lt_pow₀ hb (by decide), ?_, ?_⟩
    · rw [hpow,Complex.ofReal_pow]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp
        (spectrum.pow_mem_pow _ 2 (Matrix.mem_spectrum_of_isRoot_charpoly hr))
    intro z hz
    rw [hpow,← Matrix.mem_spectrum_iff_isRoot_charpoly,
      spectrum.map_pow_of_pos _ (show 0 < 2 by decide)] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rcases hs x (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hx) with hxb|hxsmall
    · exact Or.inl (by rw [hxb,Complex.ofReal_pow])
    · right
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hxsmall (by decide)
  exact Twin.pair hn A (A^2) h (Matrix.pow_apply_nonneg h 2) hp hp2 hi hi2
    ((Commute.refl A).pow_right 2) s he

end Twin.Example
