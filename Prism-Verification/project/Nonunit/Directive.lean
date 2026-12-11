import Nonunit.Complete

/-! # Direct formulation without a finite indexing set or determinant restriction -/
open CommonMatrix Price Price.Directive Polynomial Matrix
namespace Nonunit

variable {n : ℕ}

/-- A fixed incidence matrix already bounds all word lengths. -/
theorem finite_rules {A : Type*} [DecidableEq A] [Fintype A] (σ : Price.Directive.Seq A)
    (M : Matrix A A ℤ) (h : ∀ k, incidence (σ k) = M) : Finite (Set.range σ) := by
  obtain ⟨K,hK⟩ := Finite.exists_le fun a => (σ 0 a).length
  have bound (x : Set.range σ) (a : A) : (x.val a).length ≤ K := by
    obtain ⟨_,k,rfl⟩ := x
    have he : counts (σ k a) = counts (σ 0 a) := funext fun i =>
      congrArg (fun N : Matrix A A ℤ => N i a) ((h k).trans (h 0).symm)
    have eq := congrArg (fun z => ∑ i : A, z i) he
    simp only [sum_counts,Int.natCast_inj] at eq
    exact eq.le.trans (hK a)
  let code (x : Set.range σ) (a : A) (i : Fin K) := (x.val a)[i.val]?
  apply Finite.of_injective code
  intro x y hxy
  apply Subtype.ext
  funext a
  apply List.ext_getElem?
  intro i
  by_cases hi : i < K
  · exact congrFun (congrFun hxy a) ⟨i,hi⟩
  rw [List.getElem?_eq_none ((bound x a).trans (le_of_not_gt hi)),
      List.getElem?_eq_none ((bound y a).trans (le_of_not_gt hi))]

theorem det_ne_zero {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℤ)
    (h : IrreduciblePisot M) : M.det ≠ 0 := by
  rintro hd
  obtain ⟨hi,β,hb,hr,_⟩ := h
  have he : (M.map (Int.castRingHom ℚ)).det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix M).det = 0
    rw [← RingHom.map_det,hd,map_zero]
  rw [det_eq_sign_charpoly_coeff] at he
  have hdiv := X_dvd_iff.mpr ((mul_eq_zero.mp he).resolve_left (by simp))
  obtain ⟨p,hp⟩ := hdiv
  have hu := (hi.isUnit_or_isUnit hp).resolve_left not_isUnit_X
  have hx := (cast_charpoly_root_iff M _).mp hr
  rw [hp,map_mul,aeval_X] at hx
  exact (mul_ne_zero (by exact_mod_cast (zero_lt_one.trans hb).ne')
    (hu.map (aeval (β:ℂ))).ne_zero) hx

theorem unary_det (M : Matrix (Fin 1) (Fin 1) ℤ) (h : IrreduciblePisot M) :
    1 < |M.det| := by
  obtain ⟨_,β,hb,hr,_⟩ := h
  simp [IsRoot,Matrix.charpoly,Matrix.charmatrix] at hr
  have he : β = (M 0 0 : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact sub_eq_zero.mp hr
  rw [he] at hb
  rw [det_fin_one]
  exact lt_of_lt_of_le (by exact_mod_cast hb : 1 < M 0 0) (le_abs_self _)

/-- All primitive irreducible Pisot common matrices. Every positive dimension
and every directive, written directly as an infinite sequence of list substitutions. -/
theorem all_directives (hn : 0 < n) (σ : Price.Directive.Seq (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ k, incidence (σ k) = M)
    (hp : Primitive M) (hi : IrreduciblePisot M) :
    PureSystem (shift σ 0) ∧ PureSystem (oneShift σ) := by
  classical
  let _ : Finite (Set.range σ) := finite_rules σ M hM
  let _ := Fintype.ofFinite (Set.range σ)
  let _ := (Set.range_nonempty σ).to_subtype
  let F : Family (Fin n) (Set.range σ) :=
    ⟨Subtype.val,M,fun i => by obtain ⟨_,k,rfl⟩ := i; exact hM k⟩
  by_cases h : n = 1
  · subst n
    exact unary F (unary_det M hi) (Set.rangeFactorization σ)
  · exact nonsingular (by omega) F hp (det_ne_zero M hi) hi (Set.rangeFactorization σ)

end Nonunit
