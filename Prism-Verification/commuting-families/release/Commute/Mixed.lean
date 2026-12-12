import Nonunit.Directive

/-! A one-place rigidity lemma. A product of two real Pisot numbers
of degree d which occurs on a common line in a rational d-dimensional
representation has degree d and is Pisot. -/
open CommonMatrix Matrix Polynomial IntermediateField Module
noncomputable section
namespace PowersMix

private def Small (x : ℂ) : Prop :=
  ∀ y : ℂ, aeval y (minpoly ℚ x) = 0 → y = x ∨ ‖y‖ < 1

private theorem conj_of_homs {E : Type*} [Field E] [Algebra ℚ E]
    (ι σ : E →ₐ[ℚ] ℂ) (x : E) :
    aeval (σ x) (minpoly ℚ (ι x)) = 0 := by
  rw [aeval_algHom_apply]
  have h : aeval x (minpoly ℚ (ι x)) = 0 := by
    apply (show Function.Injective ι from ι.injective)
    rw [← aeval_algHom_apply, map_zero, minpoly.aeval]
  rw [h, map_zero]

private theorem remembers {x y : ℂ} (hx : IsIntegral ℚ x)
    (hbx : 1 < ‖x‖) (hby : 1 < ‖y‖) (sx : Small x) (sy : Small y) :
    x ∈ ℚ⟮x*y⟯ := by
  let K := ℚ⟮x*y⟯
  let L := K⟮x⟯
  let z : K := AdjoinSimple.gen ℚ (x*y)
  let b : L := AdjoinSimple.gen K x
  let c : L := algebraMap K L z / b
  let ι := L.val.restrictScalars ℚ
  have hb : ι b = x := rfl
  have hc : ι c = y := by
    change x*y/x = y
    exact mul_div_cancel_left₀ y (norm_pos_iff.mp (lt_trans zero_lt_one hbx))
  have hint : IsIntegral K x := hx.tower_top
  let g := minpoly K x
  have uniqueRoot (t : ℂ) (ht : t ∈ g.rootSet ℂ) : t = x := by
    let t' : {t // t ∈ (minpoly K x).aroots ℂ} := ⟨t, by
      exact mem_aroots.mpr ⟨minpoly.ne_zero hint,aeval_eq_zero_of_mem_rootSet ht⟩⟩
    let σ : L →ₐ[K] ℂ := (algHomAdjoinIntegralEquiv K hint).symm t'
    let φ := σ.restrictScalars ℚ
    have hσ : φ b = t := algHomAdjoinIntegralEquiv_symm_apply_gen K hint t'
    have hp : φ b * φ c = x*y := by
      have hne : b ≠ 0 := by
        intro he
        rw [he,map_zero] at hb
        exact (norm_pos_iff.mp (lt_trans zero_lt_one hbx)) hb.symm
      change σ b * σ (algebraMap K L z / b) = _
      rw [← map_mul,mul_div_cancel₀ _ hne,σ.commutes]
      rfl
    have hs := conj_of_homs ι φ b
    have hu := conj_of_homs ι φ c
    rw [hb,hσ] at hs
    rw [hc] at hu
    rcases sx t hs with he|he
    · exact he
    have hv : ‖φ c‖ ≤ ‖y‖ := (sy _ hu).elim (fun e => le_of_eq (congrArg norm e))
      (fun e => e.le.trans hby.le)
    rw [hσ] at hp
    have hh := congrArg norm hp
    rw [norm_mul,norm_mul] at hh
    have lt := (mul_le_mul_of_nonneg_left hv (norm_nonneg t)).trans_lt
      (mul_lt_mul_of_pos_right (he.trans hbx) (zero_lt_one.trans hby))
    exact False.elim (lt.ne hh)
  have hcard := card_rootSet_eq_natDegree (K := ℂ)
    (minpoly.irreducible hint).separable (IsAlgClosed.splits _)
  have hle : Fintype.card (g.rootSet ℂ) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => Subtype.ext
      ((uniqueRoot _ a.property).trans (uniqueRoot _ b.property).symm)
  have hdeg : g.natDegree = 1 :=
    le_antisymm (hcard ▸ hle) (minpoly.natDegree_pos hint)
  obtain ⟨w, hw⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
  change x ∈ K
  exact hw ▸ (show (algebraMap K ℂ) w ∈ K from w.property)

private theorem small_image {K : IntermediateField ℚ ℂ} (σ : K →ₐ[ℚ] ℂ) (hσ : σ ≠ K.val)
    {x : ℂ} (hx : K = ℚ⟮x⟯) (h : x ∈ K) (sx : Small x) : ‖σ ⟨x,h⟩‖ < 1 := by
  have hu := conj_of_homs K.val σ ⟨x,h⟩
  refine (sx _ hu).resolve_left fun eq => hσ ?_
  apply algHom_ext_of_eq_adjoin ℚ hx
  intro y hy
  obtain rfl : y = x := Set.mem_singleton_iff.mp hy
  exact eq

private theorem small_product {x y : ℂ} (hi : IsIntegral ℚ (x*y))
    (hx : ℚ⟮x*y⟯ = ℚ⟮x⟯) (hy : ℚ⟮x*y⟯ = ℚ⟮y⟯)
    (sx : Small x) (sy : Small y) : Small (x*y) := by
  intro t ht
  let K := ℚ⟮x*y⟯
  let b : K := AdjoinSimple.gen ℚ (x*y)
  let t' : {t // t ∈ (minpoly ℚ (x*y)).aroots ℂ} :=
    ⟨t,mem_aroots.mpr ⟨minpoly.ne_zero hi,ht⟩⟩
  let σ : K →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hi).symm t'
  have hσ : σ b = t := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi t'
  by_cases he : σ = K.val
  · rw [he] at hσ
    exact Or.inl hσ.symm
  right
  have hx' : x ∈ K := hx.ge (mem_adjoin_simple_self ℚ x)
  have hy' : y ∈ K := hy.ge (mem_adjoin_simple_self ℚ y)
  rw [← hσ, show b = (⟨x,hx'⟩ : K) * ⟨y,hy'⟩ from rfl,map_mul,norm_mul]
  have h1 := small_image σ he hx hx' sx
  have h2 := small_image σ he hy hy' sy
  exact (mul_le_of_le_one_right (norm_nonneg _) h2.le).trans_lt h1

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem perronRoot {P : Matrix A A ℤ} {v : A → ℝ} (hv : v ≠ 0)
    {β : ℝ} (he : (P.map (Int.castRingHom ℝ)) *ᵥ v = β • v) :
    aeval (β : ℂ) (P.map (Int.castRingHom ℚ)).charpoly = 0 := by
  apply (cast_charpoly_root_iff P _).mp
  let T : Module.End ℝ (A → ℝ) := (P.map (Int.castRingHom ℝ)).toLin'
  have heig : T.HasEigenvector β v := ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩
  have he' := (Module.End.hasEigenvalue_iff_isRoot_charpoly T β).mp
    (Module.End.hasEigenvalue_of_hasEigenvector heig)
  rw [show T = (P.map (Int.castRingHom ℝ)).toLin' from rfl, Matrix.charpoly_toLin'] at he'
  have em : (P.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) =
      P.map (Int.castRingHom ℂ) := by ext; simp
  rw [← em, Matrix.charpoly_map]
  exact Polynomial.IsRoot.map (algebraMap ℝ ℂ) he'

private theorem perronData {M : Matrix A A ℤ} (hm : IrreduciblePisot M) {x : ℂ}
    (h : 1 < ‖x‖) (he : aeval x (M.map (Int.castRingHom ℚ)).charpoly = 0) :
    IsIntegral ℚ x ∧ finrank ℚ ℚ⟮x⟯ = Fintype.card A ∧ Small x := by
  obtain ⟨hir,β,_,_,hs⟩ := hm
  have hc := (hs _ ((cast_charpoly_root_iff M _).mpr he)).resolve_right (not_lt.mpr h.le)
  have hint : IsIntegral ℚ x := ⟨_,Matrix.charpoly_monic _,he⟩
  have hmin := minpoly.eq_of_irreducible_of_monic hir he (Matrix.charpoly_monic _)
  refine ⟨hint,?_,fun y hy => ?_⟩
  · rw [adjoin.finrank hint,← hmin,Matrix.charpoly_natDegree_eq_dim]
  · rw [← hmin] at hy
    rw [hc]
    exact hs _ ((cast_charpoly_root_iff M _).mpr hy)

/-- Products on the common expanding line stay irreducible Pisot.
No ordering or commutation assumption is needed once this line is known. -/
theorem product {M N : Matrix A A ℤ} (hm : IrreduciblePisot M) (hn : IrreduciblePisot N)
    {β γ : ℝ} (hb : 1 < β) (hg : 1 < γ) (v : A → ℝ) (hv : v ≠ 0)
    (he : (M.map (Int.castRingHom ℝ)) *ᵥ v = β • v)
    (hf : (N.map (Int.castRingHom ℝ)) *ᵥ v = γ • v) :
    IrreduciblePisot (M*N) := by
  let x : ℂ := β
  let y : ℂ := γ
  have hx : 1 < ‖x‖ := by
    rw [show x = (β : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hb)]
    exact hb
  have hy : 1 < ‖y‖ := by
    rw [show y = (γ : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hg)]
    exact hg
  obtain ⟨ix,dx,sx⟩ := perronData hm hx (perronRoot hv he)
  obtain ⟨iy,dy,sy⟩ := perronData hn hy (perronRoot hv hf)
  have hev : ((M*N).map (Int.castRingHom ℝ)) *ᵥ v = (β*γ) • v := by
    have e := map_mul (Int.castRingHom ℝ).mapMatrix M N
    simp only [RingHom.mapMatrix_apply] at e
    rw [e,← mulVec_mulVec,hf,Matrix.mulVec_smul,he,smul_smul,mul_comm γ β]
  have hr := perronRoot hv hev
  rw [Complex.ofReal_mul] at hr
  let K := ℚ⟮x*y⟯
  have ii := ix.mul iy
  let _ : FiniteDimensional ℚ K := adjoin.finiteDimensional ii
  have hd := minpoly.dvd ℚ (x*y) hr
  have hle : finrank ℚ K ≤ Fintype.card A := by
    rw [show K = ℚ⟮x*y⟯ from rfl,adjoin.finrank ii,← Matrix.charpoly_natDegree_eq_dim
      ((M*N).map (Int.castRingHom ℚ))]
    exact natDegree_le_of_dvd hd (Matrix.charpoly_monic _).ne_zero
  have hKx : K = ℚ⟮x⟯ :=
    (IntermediateField.eq_of_le_of_finrank_le
      (adjoin_simple_le_iff.mpr (remembers ix hx hy sx sy)) (hle.trans dx.ge)).symm
  have hKy : K = ℚ⟮y⟯ := by
    have hmem : y ∈ K := by
      unfold K
      rw [mul_comm x y]
      exact remembers iy hy hx sy sx
    exact (IntermediateField.eq_of_le_of_finrank_le (adjoin_simple_le_iff.mpr hmem)
      (hle.trans dy.ge)).symm
  have heq : ((M*N).map (Int.castRingHom ℚ)).charpoly = minpoly ℚ (x*y) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ii) (Matrix.charpoly_monic _) hd
    rw [Matrix.charpoly_natDegree_eq_dim,← adjoin.finrank ii,← dx,← hKx]
  refine ⟨by rw [heq]; exact minpoly.irreducible ii,β*γ,one_lt_mul_of_lt_of_le hb hg.le,?_,?_⟩
  · rw [Complex.ofReal_mul]
    exact (cast_charpoly_root_iff _ _).mpr hr
  intro z hz
  have ez := (cast_charpoly_root_iff _ _).mp hz
  rw [heq] at ez
  rw [Complex.ofReal_mul]
  exact small_product ii hKx hKy sx sy z ez

end PowersMix

