import CommonMatrix.Family
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Positive powers preserve the degree of a Pisot root. Over the field generated
by the power, each conjugate has the same power, hence the same norm. The
unique expanding root is consequently the only conjugate over that field. -/

open Matrix Polynomial IntermediateField Filter

namespace CommonMatrix

theorem adjoin_pisot_pow {x : ℂ} (hx : IsIntegral ℚ x) (hexp : 1 < ‖x‖)
    (hconj : ∀ y : ℂ, aeval y (minpoly ℚ x) = 0 → y = x ∨ ‖y‖ < 1)
    {m : ℕ} (hm : 0 < m) : ℚ⟮x ^ m⟯ = ℚ⟮x⟯ := by
  classical
  let K := ℚ⟮x ^ m⟯
  let b : K := ⟨x ^ m, mem_adjoin_simple_self _ _⟩
  have hint : IsIntegral K x := hx.tower_top
  let g := minpoly K x
  have divides : g ∣ (X ^ m - C b : K[X]) :=
    minpoly.dvd _ _ (by simp [b])
  have uniqueRoot (y : ℂ) (hy : y ∈ g.rootSet ℂ) : y = x := by
    have hg := aeval_eq_zero_of_mem_rootSet hy
    have hp := aeval_eq_zero_of_dvd_aeval_eq_zero divides hg
    have he : y ^ m = x ^ m := sub_eq_zero.mp (by simpa [b] using hp)
    have hf := aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd_map_of_isScalarTower ℚ K x) hg
    rw [aeval_map_algebraMap] at hf
    rcases hconj y hf with h | h
    · exact h
    · have hnorm := congrArg norm he
      rw [norm_pow, norm_pow] at hnorm
      linarith [pow_lt_one₀ (norm_nonneg _) h hm.ne', one_lt_pow₀ hexp hm.ne']
  have hcard := card_rootSet_eq_natDegree (K := ℂ)
    (minpoly.irreducible hint).separable (IsAlgClosed.splits _)
  have hle : Fintype.card (g.rootSet ℂ) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => Subtype.ext
      ((uniqueRoot _ a.property).trans (uniqueRoot _ b.property).symm)
  have hdeg : g.natDegree = 1 :=
    le_antisymm (hcard ▸ hle) (minpoly.natDegree_pos hint)
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
  have hmem : x ∈ K := hc ▸ (show (algebraMap K ℂ) c ∈ K from c.property)
  exact le_antisymm (adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ x) m))
    (adjoin_simple_le_iff.mpr hmem)

theorem cast_charpoly_root_iff {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℤ) (x : ℂ) :
    (M.map (Int.castRingHom ℂ)).charpoly.IsRoot x ↔
      aeval x (M.map (Int.castRingHom ℚ)).charpoly = 0 := by
  have he : (M.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      M.map (Int.castRingHom ℂ) := by ext; simp
  rw [← he, Matrix.charpoly_map]
  simp only [IsRoot, eval_map, aeval_def]

theorem IrreduciblePisot.pow_irreducible {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℤ} (h : IrreduciblePisot M) {m : ℕ} (hm : 0 < m) :
    Irreducible (((M ^ m).map (Int.castRingHom ℚ)).charpoly) := by
  obtain ⟨hir, β, hβ, hroot, hsmall⟩ := h
  let x : ℂ := β
  have ha := (cast_charpoly_root_iff M x).mp hroot
  have hint : IsIntegral ℚ x := ⟨_, Matrix.charpoly_monic _, ha⟩
  have hmin := minpoly.eq_of_irreducible_of_monic hir ha (Matrix.charpoly_monic _)
  have hexp : 1 < ‖x‖ := by
    simpa [x, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hβ)] using hβ
  have hfield := adjoin_pisot_pow hint hexp (fun y hy =>
    hsmall y ((cast_charpoly_root_iff M y).mpr (hmin ▸ hy))) hm
  have hdeg : (minpoly ℚ (x ^ m)).natDegree = Fintype.card A := by
    rw [← adjoin.finrank (hint.pow m), hfield, adjoin.finrank hint, ← hmin,
      Matrix.charpoly_natDegree_eq_dim]
  have hp := Matrix.mem_spectrum_iff_isRoot_charpoly.mp
    (spectrum.pow_mem_pow _ m (Matrix.mem_spectrum_of_isRoot_charpoly hroot))
  have he := map_pow (Int.castRingHom ℂ).mapMatrix M m
  simp only [RingHom.mapMatrix_apply] at he
  rw [← he] at hp
  have hd := minpoly.dvd ℚ (x ^ m) ((cast_charpoly_root_iff _ _).mp hp)
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hint.pow m))
    (Matrix.charpoly_monic _) hd (by rw [hdeg, Matrix.charpoly_natDegree_eq_dim])]
  exact minpoly.irreducible (hint.pow m)

theorem IrreduciblePisot.eventually_pow_irreducible {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℤ} (h : IrreduciblePisot M) :
    ∀ᶠ m in atTop, Irreducible (((M ^ m).map (Int.castRingHom ℚ)).charpoly) :=
  (eventually_gt_atTop 0).mono fun _ hm => h.pow_irreducible hm

end CommonMatrix
