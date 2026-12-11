import CommonMatrix.PowerIrreducibility
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import CommonMatrix.Symbolic

/-! A functional that vanishes on the expanding line has absolutely summable
values on the towers. The real normalized direction is determined using the
integer lengths of nonempty tower words. -/

open Matrix Module Polynomial Filter Finset Topology
open Price.Directive

namespace CommonMatrix
variable {A I : Type*} [Fintype A] [DecidableEq A]

/-- Spectral decomposition for each column. Test functionals killing the
expanding eigenvector see only the contracting conjugates. -/
theorem IrreduciblePisot.summable_transverse {M : Matrix A A ℤ} (h : IrreduciblePisot M) :
    ∃ (β : ℝ) (v : A → ℂ), 1 < β ∧
      (M.map (Int.castRingHom ℂ)) *ᵥ v = (β : ℂ) • v ∧
      ∀ L : (A → ℂ) →ₗ[ℂ] ℂ, L v = 0 → ∀ j : A,
        Summable fun n : ℕ => ‖L (fun i => ((M ^ n) i j : ℂ))‖ := by
  classical
  obtain ⟨hir, β, hβ, hr, hsmall⟩ := h
  let p := (M.map (Int.castRingHom ℚ)).charpoly
  let B := M.map (Int.castRingHom ℂ)
  let T : Module.End ℂ (A → ℂ) := B.toLin'
  let R := p.rootSet ℂ
  have mem_iff (x : ℂ) : x ∈ R ↔ B.charpoly.IsRoot x :=
    (Matrix.charpoly_monic _).mem_rootSet.trans (cast_charpoly_root_iff _ _).symm
  let b : R := ⟨β, (mem_iff _).mpr hr⟩
  let _ : Nonempty R := ⟨b⟩
  have ev (r : R) : T.HasEigenvalue r.val := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    rw [show T = B.toLin' from rfl, Matrix.charpoly_toLin']
    exact (mem_iff _).mp r.property
  choose v hv using fun r => (ev r).exists_hasEigenvector
  have hli := T.eigenvectors_linearIndependent R v hv
  have hc : Fintype.card R = finrank ℂ (A → ℂ) := by
    rw [finrank_fintype_fun_eq_card, card_rootSet_eq_natDegree hir.separable (IsAlgClosed.splits _),
      Matrix.charpoly_natDegree_eq_dim]
  let V := basisOfLinearIndependentOfCardEqFinrank hli hc
  have he (r : R) : V r = v r := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hc) r
  refine ⟨β, v b, hβ, (hv b).apply_eq_smul, fun L hL j => ?_⟩
  let u : A → ℂ := Pi.single j 1
  let term (r : R) (n : ℕ) := V.repr u r * (r.val ^ n * L (v r))
  have hs (r : R) : Summable (term r) := by
    rcases hsmall r ((mem_iff _).mp r.property) with hrb | hs
    · have heq : r = b := Subtype.ext hrb
      subst r
      simp [term, hL]
    · exact ((summable_geometric_of_norm_lt_one hs).mul_right _).mul_left _
  apply summable_norm_iff.mpr
  apply (summable_sum (s := univ) (fun r _ => hs r)).congr
  intro n
  have hexp := congrArg (fun z => L ((T ^ n) z)) (V.sum_repr u)
  simp only [map_sum, map_smul, he, fun r => (hv r).pow_apply n, smul_eq_mul] at hexp
  change (∑ r, term r n) = _
  rw [show (∑ r, term r n) = L ((T ^ n) u) from hexp]
  apply congrArg L
  change (B.toLin' ^ n) u = _
  rw [← Matrix.toLin'_pow, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    show B = M.map (Int.castRingHom ℂ) from rfl, ← Matrix.map_pow]
  rfl

/-- Real deviation of a tower column from a prescribed frequency. -/
noncomputable def columnError (M : Matrix A A ℤ) (f : A → ℝ) (n : ℕ) (i j : A) : ℝ :=
  ((M ^ n) i j : ℝ) - (∑ k, ((M ^ n) k j : ℝ)) * f i

private noncomputable def total : (A → ℂ) →ₗ[ℂ] ℂ := ∑ i, LinearMap.proj i

omit [DecidableEq A] in
private theorem total_apply (v : A → ℂ) : total v = ∑ i, v i := by
  simp [total, LinearMap.sum_apply]

theorem PisotFamily.summable_columns {F : Family A I} [Nonempty I] (h : PisotFamily F) :
    ∃ (β : ℝ) (f : A → ℝ), 1 < β ∧ (∑ i, f i) = 1 ∧
      (F.matrix.map (Int.castRingHom ℝ)) *ᵥ f = β • f ∧
      ∀ i j, Summable (fun n => |columnError F.matrix f n i j|) := by
  classical
  obtain ⟨β, v, hβ, hv, hsum⟩ := h.pisot.summable_transverse
  have htot : total v ≠ 0 := by
    intro hz
    obtain ⟨j⟩ := h.alphabet
    obtain ⟨a⟩ := ‹Nonempty I›
    have hlen (n : ℕ) : 1 ≤ ‖total (fun i => ((F.matrix ^ n) i j : ℂ))‖ := by
      let w : ℕ → I := fun _ => a
      rw [total_apply, ← F.mat_eq_pow w 0 n]
      have he : (∑ i, (mat (F.directive w) 0 n i j : ℂ)) =
          ((block (F.directive w) 0 n j).length : ℂ) := by
        exact_mod_cast sum_counts (block (F.directive w) 0 n j)
      rw [he, Complex.norm_natCast]
      exact_mod_cast h.nonempty_block w 0 n j
    have := ge_of_tendsto (hsum total hz j).tendsto_atTop_zero (Eventually.of_forall hlen)
    linarith
  let c : A → ℂ := (total v)⁻¹ • v
  let f : A → ℝ := fun i => (c i).re
  have hc : total c = 1 := by simp [c, htot]
  refine ⟨β, f, hβ, ?_, ?_, fun i j => ?_⟩
  · simpa [total_apply, f, Complex.re_sum] using congrArg Complex.re hc
  · have hvc : (F.matrix.map (Int.castRingHom ℂ)) *ᵥ c = (β : ℂ) • c := by
      change _ *ᵥ ((total v)⁻¹ • v) = _ • ((total v)⁻¹ • v)
      rw [Matrix.mulVec_smul, hv, smul_comm]
    funext i
    simpa [Matrix.mulVec, dotProduct, f, Complex.re_sum, Complex.mul_re] using
      congrArg Complex.re (congrFun hvc i)
  · let L : (A → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i - c i • total
    have hk : L v = 0 := by
      change v i - ((total v)⁻¹ * v i) * total v = 0
      field_simp
      ring
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (hsum L hk j)
    intro n
    have he : (L (fun k => ((F.matrix ^ n) k j : ℂ))).re = columnError F.matrix f n i j := by
      simp [L, f, total_apply, columnError, Complex.mul_re, Complex.re_sum, Complex.im_sum,
        mul_comm]
    rw [← he]
    exact Complex.abs_re_le_norm _

end CommonMatrix
