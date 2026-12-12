import Higher.Good
import Higher.PisotAlgebra
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePerronExistence

open Matrix Finset Polynomial
noncomputable section
namespace Sadic

private theorem eigenvalue_gt_col {n : ℕ} [NeZero n] (P : Mat n)
    (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) (β b : ℝ)
    (he : P.map (Int.castRingHom ℝ) *ᵥ f = β • f)
    (hb : ∀ j, b < ∑ i, (P i j : ℝ)) : b < β := by
  have hfSum : 0 < ∑ i, f i := sum_pos (fun i _ => hf i) univ_nonempty
  have hsum : (∑ j, (∑ i, (P i j : ℝ)) * f j) = β * ∑ i, f i := by
    calc
      _ = ∑ i, (P.map (Int.castRingHom ℝ) *ᵥ f) i := by
        simp only [mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, sum_mul]
        exact sum_comm
      _ = ∑ i, (β • f) i := congrArg (fun x : Fin n → ℝ => ∑ i, x i) he
      _ = _ := by simp [mul_sum]
  have hlt : b * ∑ i, f i < β * ∑ i, f i := by
    rw [← hsum, mul_sum]
    apply sum_lt_sum
    · intro j _
      exact (mul_lt_mul_of_pos_right (hb j) (hf j)).le
    · exact ⟨0, mem_univ _, mul_lt_mul_of_pos_right (hb 0) (hf 0)⟩
  nlinarith

private theorem complex_eigen {n : ℕ} (P : Mat n) (f : Fin n → ℝ) (β : ℝ)
    (he : P.map (Int.castRingHom ℝ) *ᵥ f = β • f) :
    P.map (Int.castRingHom ℂ) *ᵥ (fun i => (f i : ℂ)) =
      (β : ℂ) • (fun i => (f i : ℂ)) := by
  funext i
  have h := congrArg Complex.ofReal (congrFun he i)
  simpa [mulVec, dotProduct] using h

private theorem wedge_zero_smul {n : ℕ} [NeZero n]
    (f v : Fin n → ℂ) (hf : f 0 ≠ 0)
    (h : ∀ p : Pair n, wedge v f p = 0) : ∃ c : ℂ, v = c • f := by
  have hx (i j : Fin n) : v i * f j - v j * f i = 0 := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact h ⟨(i,j),hij⟩
    · subst j
      ring
    · have ht := h ⟨(j,i),hij⟩
      dsimp [wedge] at ht
      linear_combination -ht
  refine ⟨v 0 / f 0, ?_⟩
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  apply (mul_right_inj' hf).mp
  have hi := hx i 0
  field_simp
  linear_combination hi

private theorem eigen_wedge_bound {n : ℕ} (P : Mat n)
    (f v : Fin n → ℂ) (β μ : ℂ)
    (hf : P.map (Int.castRingHom ℂ) *ᵥ f = β • f)
    (hv : P.map (Int.castRingHom ℂ) *ᵥ v = μ • v) :
    (‖β‖ * ‖μ‖) * (∑ p : Pair n, ‖wedge v f p‖) ≤
      (c2norm P : ℝ) * ∑ p : Pair n, ‖wedge v f p‖ := by
  have h := complex_wedge_bound P v f
  rw [hf, hv] at h
  have he (p : Pair n) : wedge (μ • v) (β • f) p =
      (β * μ) * wedge v f p := by
    simp only [wedge, Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [he, norm_mul, ← mul_sum] using h

theorem Good.perron {n : ℕ} (hn : 2 ≤ n) {P : Mat n} (hP : Good P) :
    ∃ (β : ℝ) (f l : Fin n → ℝ), 1 < β ∧ (c2norm P : ℝ) < β ∧
      (∀ i, 0 < f i) ∧ (∀ i, 0 < l i) ∧
      P.map (Int.castRingHom ℝ) *ᵥ f = β • f ∧
      (P.map (Int.castRingHom ℝ)).transpose *ᵥ l = β • l := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨β,f,hf,he⟩ :=
    PaperLib.Pisot.CycleComparison.exists_pos_eigenvector_of_positive_power
      (P.map (Int.castRingHom ℝ)) 1 (by
        simpa using fun i j => (show (0 : ℝ) < P i j by exact_mod_cast hP.pos i j))
  have hb : 1 < β := by
    apply eigenvalue_gt_col P f hf β 1 he
    intro j
    have ht : (n : ℤ) ≤ ∑ i, P i j := by
      simpa using (sum_le_sum (s := univ) (f := fun _ : Fin n => (1 : ℤ))
        (g := fun i => P i j) (fun i _ => by have := hP.pos i j; omega))
    have hn' : (1 : ℤ) < n := by omega
    exact_mod_cast (lt_of_lt_of_le hn' ht)
  have hc : (c2norm P : ℝ) < β := by
    apply eigenvalue_gt_col P f hf β _ he
    intro j
    exact_mod_cast hP.small j
  obtain ⟨γ,l,hl,hle⟩ :=
    PaperLib.Pisot.CycleComparison.exists_pos_eigenvector_of_positive_power
      (P.map (Int.castRingHom ℝ)).transpose 1 (by
        simpa using fun i j => (show (0 : ℝ) < P j i by exact_mod_cast hP.pos j i))
  have hlp : 0 < l ⬝ᵥ f := sum_pos (fun i _ => mul_pos (hl i) (hf i)) univ_nonempty
  have hgb : γ = β := by
    have h := dotProduct_mulVec l (P.map (Int.castRingHom ℝ)) f
    rw [← mulVec_transpose, hle, he] at h
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
    nlinarith
  refine ⟨β,f,l,hb,hc,hf,hl,he,?_⟩
  simpa [hgb] using hle

private theorem large_eigenvector_smul {n : ℕ} [NeZero n] (P : Mat n)
    (β : ℝ) (hb : 1 < β) (hc : (c2norm P : ℝ) < β)
    (f : Fin n → ℂ) (hf0 : f 0 ≠ 0)
    (he : P.map (Int.castRingHom ℂ) *ᵥ f = (β : ℂ) • f)
    (v : Fin n → ℂ) (μ : ℂ)
    (hv : P.map (Int.castRingHom ℂ) *ᵥ v = μ • v)
    (hμ : 1 ≤ ‖μ‖) : ∃ c : ℂ, v = c • f := by
  have h := eigen_wedge_bound P f v β μ he hv
  have hb0 : 0 < β := zero_lt_one.trans hb
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0] at h
  have hz : (∑ p : Pair n, ‖wedge v f p‖) = 0 := by
    by_contra hz
    have hpos : 0 < ∑ p : Pair n, ‖wedge v f p‖ :=
      lt_of_le_of_ne (sum_nonneg fun p _ => norm_nonneg _) (Ne.symm hz)
    have hle : β * ‖μ‖ ≤ (c2norm P : ℝ) := le_of_mul_le_mul_right h hpos
    have hge : β ≤ β * ‖μ‖ := by nlinarith
    linarith
  apply wedge_zero_smul f v hf0
  intro p
  apply norm_eq_zero.mp
  have hle : ‖wedge v f p‖ ≤ ∑ q : Pair n, ‖wedge v f q‖ :=
    single_le_sum (fun q _ => norm_nonneg _) (mem_univ p)
  exact le_antisymm (hz ▸ hle) (norm_nonneg _)

/-- Every positive nonsingular integer block with strict compound contraction
is irreducible Pisot.  This conclusion includes algebraic simplicity of its
Perron root; no stationarity or common eigendirection is assumed beforehand. -/
theorem Good.pisot {n : ℕ} (hn : 2 ≤ n) {P : Mat n} (hP : Good P) :
    CommonMatrix.IrreduciblePisot P := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨β,f,l,hb,hc,hf,hl,he,hle⟩ := hP.perron hn
  let fC : Fin n → ℂ := fun i => (f i : ℂ)
  let lC : Fin n → ℂ := fun i => (l i : ℂ)
  let B := P.map (Int.castRingHom ℂ)
  let T : Module.End ℂ (Fin n → ℂ) := B.toLin'
  have heC : B *ᵥ fC = (β : ℂ) • fC := complex_eigen P f β he
  have hlC : B.transpose *ᵥ lC = (β : ℂ) • lC := by
    have htr : P.transpose.map (Int.castRingHom ℝ) =
        (P.map (Int.castRingHom ℝ)).transpose := by ext i j; rfl
    have htc : P.transpose.map (Int.castRingHom ℂ) = B.transpose := by ext i j; rfl
    have hh := complex_eigen P.transpose l β (by rw [htr]; exact hle)
    rw [htc] at hh
    exact hh
  have hf0 : fC 0 ≠ 0 := by
    simpa [fC] using (ne_of_gt (hf 0))
  have hfne : fC ≠ 0 := by
    intro hz
    exact hf0 (congrFun hz 0)
  have hnβ : ‖(β : ℂ)‖ = β := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hb)]
  have hline (v : Fin n → ℂ) (hv : T v = (β : ℂ) • v) :
      ∃ c : ℂ, v = c • fC :=
    large_eigenvector_smul P β hb hc fC hf0 heC v β hv (by rw [hnβ]; exact hb.le)
  have hr : B.charpoly.IsRoot (β : ℂ) := by
    have hev : T.HasEigenvector β fC := ⟨Module.End.mem_eigenspace_iff.mpr heC,hfne⟩
    have hx := (Module.End.hasEigenvalue_iff_isRoot_charpoly T β).mp
      (Module.End.hasEigenvalue_of_hasEigenvector hev)
    simpa [T, Matrix.charpoly_toLin'] using hx
  let lin : (Fin n → ℂ) →ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ lC
  have hlinf : lin fC ≠ 0 := by
    have hp : 0 < l ⬝ᵥ f := sum_pos (fun i _ => mul_pos (hl i) (hf i)) univ_nonempty
    have heq : lin fC = ((l ⬝ᵥ f : ℝ) : ℂ) := by
      change (∑ i, (l i : ℂ) * (f i : ℂ)) = ((∑ i, l i * f i : ℝ) : ℂ)
      push_cast
      rfl
    rw [heq]
    exact_mod_cast (ne_of_gt hp)
  have hlin (v : Fin n → ℂ) : lin (T v) = (β : ℂ) * lin v := by
    change lC ⬝ᵥ (B *ᵥ v) = (β : ℂ) * (lC ⬝ᵥ v)
    rw [dotProduct_mulVec, ← mulVec_transpose, hlC, smul_dotProduct]
    rfl
  have hmult : B.charpoly.rootMultiplicity (β : ℂ) = 1 := by
    have hx := simple_root_of_eigenline T β fC hfne heC hline lin hlinf hlin
    simpa [T, Matrix.charpoly_toLin'] using hx
  have hs (μ : ℂ) (hμ : B.charpoly.IsRoot μ) : μ = (β : ℂ) ∨ ‖μ‖ < 1 := by
    by_cases hh : μ = (β : ℂ)
    · exact Or.inl hh
    right
    by_contra hnμ
    have hev : T.HasEigenvalue μ := by
      apply (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr
      simpa [T, Matrix.charpoly_toLin'] using hμ
    obtain ⟨v,hv⟩ := hev.exists_hasEigenvector
    have hv' : B *ᵥ v = μ • v := hv.apply_eq_smul
    obtain ⟨c,hcv⟩ := large_eigenvector_smul P β hb hc fC hf0 heC v μ hv' (le_of_not_gt hnμ)
    have hcne : c ≠ 0 := by
      intro hc0
      apply hv.2
      simpa [hc0] using hcv
    have ht := congrFun hv' 0
    rw [hcv, mulVec_smul, heC] at ht
    have hx : (β : ℂ) = μ := by
      apply (mul_right_inj' (mul_ne_zero hcne hf0)).mp
      change c * ((β : ℂ) * fC 0) = μ * (c * fC 0) at ht
      linear_combination ht
    exact hh hx.symm
  have hz : P.charpoly.coeff 0 ≠ 0 := by
    intro hz
    apply hP.nz
    rw [Matrix.det_eq_sign_charpoly_coeff, hz, mul_zero]
  have hchar : B.charpoly = P.charpoly.map (Int.castRingHom ℂ) := Matrix.charpoly_map P _
  have hir : Irreducible (P.map (Int.castRingHom ℚ)).charpoly := by
    rw [Matrix.charpoly_map]
    apply int_pisot_polynomial_irreducible P.charpoly (Matrix.charpoly_monic P) hz β
      (by rw [hnβ]; exact hb)
    · rw [← hchar]; exact hr
    · rw [← hchar]; exact hmult
    · intro μ hμ
      exact hs μ (by rw [hchar]; exact hμ)
  exact ⟨hir,β,hb,hr,hs⟩

end Sadic
