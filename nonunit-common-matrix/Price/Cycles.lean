/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A codimension-one criterion for a submodule of cycles -/

open Matrix Finset Filter Topology

namespace Price

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A nonvanishing determinant after a limit of column rescalings detects
a nonzero determinant over the original coefficient ring. -/
theorem det_ne_zero_of_scaled_limit (M : Matrix ι ι R)
    (ev : ℕ → R →+* ℝ) (D : ℕ → Matrix ι ι ℝ) (T : Matrix ι ι ℝ)
    (hlim : Tendsto (fun n => (M.map (ev n)) * D n) atTop (𝓝 T))
    (hT : T.det ≠ 0) : M.det ≠ 0 := by
  intro h
  have hz : (fun n => ((M.map (ev n)) * D n).det) = (fun _ : ℕ => (0 : ℝ)) := by
    funext n
    rw [det_mul]
    change ((ev n).mapMatrix M).det * _ = _
    rw [← RingHom.map_det, h, map_zero, zero_mul]
  have hc : Continuous (fun A : Matrix ι ι ℝ => A.det) := continuous_id.matrix_det
  have hs : Tendsto (fun n => ((M.map (ev n)) * D n).det) atTop (𝓝 T.det) :=
    (hc.tendsto T).comp hlim
  rw [hz] at hs
  exact hT (tendsto_nhds_unique hs tendsto_const_nhds)

/-- Clear denominators by the adjugate. Only the pivot column can have
nonzero boundary, and so its coefficient vanishes for cycles. -/
theorem det_smul_cycle_mem [IsDomain R] (S : Submodule R (ι → R))
    (B : (ι → R) →ₗ[R] R) (M : Matrix ι ι R) (q : ι)
    (hq : B (M.col q) ≠ 0)
    (hb : ∀ j, j ≠ q → B (M.col j) = 0)
    (hs : ∀ j, j ≠ q → M.col j ∈ S)
    (x : ι → R) (hx : B x = 0) : M.det • x ∈ S := by
  let w := M.adjugate *ᵥ x
  have h : (∑ j, w j • M.col j) = M.det • x := by
    calc
      _ = M *ᵥ w := by
        ext i
        simp [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
      _ = M.det • x := by
        rw [show w = M.adjugate *ᵥ x from rfl, mulVec_mulVec, mul_adjugate,
          smul_mulVec, one_mulVec]
  have hw : w q = 0 := by
    have he := congrArg B h
    rw [map_sum, map_smul, hx, smul_zero, Finset.sum_eq_single q] at he
    · rw [map_smul, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_right hq
    · intro j _ hj
      rw [map_smul, hb j hj, smul_zero]
    · simp
  rw [← h]
  apply S.sum_mem
  intro j _
  by_cases hj : j = q
  · rw [hj, hw, zero_smul]
    exact S.zero_mem
  exact S.smul_mem _ (hs j hj)

/-- A saturated submodule containing the nonpivot columns contains
the entire kernel if the rescaled limiting matrix is nonsingular. -/
theorem cycles_of_scaled_limit [IsDomain R] (S : Submodule R (ι → R))
    (sat : ∀ p : R, p ≠ 0 → ∀ x, p • x ∈ S → x ∈ S)
    (B : (ι → R) →ₗ[R] R) (M : Matrix ι ι R) (q : ι)
    (hq : B (M.col q) ≠ 0)
    (hb : ∀ j, j ≠ q → B (M.col j) = 0)
    (hs : ∀ j, j ≠ q → M.col j ∈ S)
    (ev : ℕ → R →+* ℝ) (D : ℕ → Matrix ι ι ℝ) (T : Matrix ι ι ℝ)
    (hlim : Tendsto (fun n => (M.map (ev n)) * D n) atTop (𝓝 T))
    (hT : T.det ≠ 0) : LinearMap.ker B ≤ S := by
  intro x hx
  exact sat _ (det_ne_zero_of_scaled_limit M ev D T hlim hT) x
    (det_smul_cycle_mem S B M q hq hb hs x hx)

end Price
