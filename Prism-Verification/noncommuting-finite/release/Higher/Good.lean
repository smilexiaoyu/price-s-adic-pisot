import Higher.Basic
import Higher.Compound

open Matrix Finset
noncomputable section
namespace Sadic

/-- The stationary block hypothesis.  The last inequality is written once per
column, so no choice of a minimizing column enters subsequent estimates. -/
structure Good {n : ℕ} (P : Mat n) : Prop where
  pos : ∀ i j, 0 < P i j
  nz : P.det ≠ 0
  small : ∀ j, c2norm P < ∑ i, P i j

theorem Good.primitive {n : ℕ} {P : Mat n} (h : Good P) :
    CommonMatrix.Primitive P :=
  ⟨1, by decide, by simpa using h.pos⟩

theorem Good.mul {n : ℕ} {M N : Mat n} (hM : Good M) (hN : Good N) :
    Good (M * N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change 0 < ∑ k, M i k * N k j
    apply Finset.sum_pos'
    · intro k _
      exact mul_nonneg (hM.pos i k).le (hN.pos k j).le
    · exact ⟨i, mem_univ _, mul_pos (hM.pos i i) (hN.pos i j)⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hM.nz hN.nz
  · intro j
    have hcm := c2norm_nonneg M
    have hcn := c2norm_nonneg N
    have hsM (k : Fin n) : c2norm M + 1 ≤ ∑ i, M i k := by
      have := hM.small k
      omega
    have hsN : c2norm N + 1 ≤ ∑ k, N k j := by
      have := hN.small j
      omega
    calc
      c2norm (M * N) ≤ c2norm M * c2norm N := c2norm_mul_le M N
      _ < (c2norm M + 1) * (c2norm N + 1) := by nlinarith
      _ ≤ (c2norm M + 1) * ∑ k, N k j :=
        mul_le_mul_of_nonneg_left hsN (by omega)
      _ = ∑ k, (c2norm M + 1) * N k j := by rw [Finset.mul_sum]
      _ ≤ ∑ k, (∑ i, M i k) * N k j := by
        apply sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right (hsM k) (hN.pos k j).le
      _ = ∑ i, (M * N) i j := by
        simp only [Matrix.mul_apply, sum_mul]
        exact sum_comm

end Sadic
