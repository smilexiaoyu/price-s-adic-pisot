import Nonunit.Directive

/-! The rational centralizer by the cyclic-vector argument.
Bézout gives injectivity on polynomials of degree less than the dimension. -/
open Matrix Polynomial CommonMatrix Module
noncomputable section
namespace PowersMix
variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem cyclic {M : Matrix A A ℚ} (hm : Irreducible M.charpoly)
    (v : A → ℚ) (hv : v ≠ 0) (w : A → ℚ) : ∃ p : ℚ[X], (aeval M p) *ᵥ v = w := by
  let n := Fintype.card A
  let T : degreeLT ℚ n →ₗ[ℚ] (A → ℚ) :=
    { toFun := fun p => (aeval M p.val) *ᵥ v
      map_add' := by intros; simp [Matrix.add_mulVec]
      map_smul' := by intros; simp [Matrix.smul_mulVec] }
  have hT : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    change (aeval M p.val) *ᵥ v = 0 at hp
    apply Subtype.ext
    change p.val = 0
    by_contra h
    have hc : IsCoprime M.charpoly p.val := by
      apply hm.coprime_iff_not_dvd.mpr
      intro hd
      have hs := natDegree_le_of_dvd hd h
      rw [Matrix.charpoly_natDegree_eq_dim] at hs
      exact not_lt_of_ge hs ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property))
    obtain ⟨a,b,hab⟩ := hc
    have he := congrArg (aeval M) hab
    rw [map_add,map_mul,map_mul,Matrix.aeval_self_charpoly,mul_zero,zero_add,map_one] at he
    apply hv
    rw [← Matrix.one_mulVec v,← he,← Matrix.mulVec_mulVec,hp,Matrix.mulVec_zero]
  have hs : Function.Surjective T := by
    let _ := Module.Finite.of_injective (degreeLTEquiv ℚ n).toLinearMap (degreeLTEquiv ℚ n).injective
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) ?_).mp hT
    rw [(degreeLTEquiv ℚ n).finrank_eq,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨p,hp⟩ := hs w
  exact ⟨p.val,hp⟩

private theorem commutes_eval {M N : Matrix A A ℚ} (h : Commute M N) (p : ℚ[X]) :
    Commute (aeval M p) N := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact Commute.mul_left (Algebra.commutes a N) (h.pow_left n)

/-- An irreducible rational matrix generates its entire rational centralizer. -/
theorem centralizer {M N : Matrix A A ℚ} (hm : Irreducible M.charpoly) (hc : Commute M N) :
    N ∈ Algebra.adjoin ℚ ({M} : Set (Matrix A A ℚ)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  cases isEmpty_or_nonempty A with
  | inl h => exact ⟨0,by ext i; exact isEmptyElim i⟩
  | inr h =>
    let v : A → ℚ := fun _ => 1
    have hv : v ≠ 0 := fun e => one_ne_zero (congrFun e (Classical.choice h))
    obtain ⟨p,hp⟩ := cyclic hm v hv (N *ᵥ v)
    refine ⟨p,Matrix.mulVec_injective ?_⟩
    funext w
    change (aeval M p) *ᵥ w = N *ᵥ w
    obtain ⟨q,hq⟩ := cyclic hm v hv w
    rw [← hq,mulVec_mulVec,mulVec_mulVec,(commutes_eval hc q).eq.symm,
      ((Commute.all p q).map (aeval M)).eq,← mulVec_mulVec,← mulVec_mulVec,hp]

/-- Integer input, with the conclusion taken in rational matrices. -/
theorem centralizer_int {M N : Matrix A A ℤ} (hm : IrreduciblePisot M) (hc : Commute M N) :
    N.map (Int.castRingHom ℚ) ∈ Algebra.adjoin ℚ ({M.map (Int.castRingHom ℚ)} :
      Set (Matrix A A ℚ)) :=
  centralizer hm.1 (hc.map (Int.castRingHom ℚ).mapMatrix)

end PowersMix
