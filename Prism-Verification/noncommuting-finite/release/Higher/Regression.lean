import Higher.Compound

/-! Exact matrix data for the three-letter acceptance example. -/
open Matrix Finset
noncomputable section
namespace Sadic

/-- In two letters the compound has its single determinant entry. -/
theorem c2norm_two (M : Matrix (Fin 2) (Fin 2) ℤ) : c2norm M = |M.det| := by
  let p0 : Pair 2 := ⟨(0,1),by decide⟩
  have he (p : Pair 2) : p = p0 := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp [p0]
    · omega
    · omega
  have hu : (univ : Finset (Pair 2)) = {p0} := by
    ext p
    simp only [mem_univ,mem_singleton,true_iff]
    exact he p
  simp only [c2norm,hu,sup_singleton,sum_singleton]
  change ((M 0 0 * M 1 1 - M 0 1 * M 1 0).natAbs : ℤ) = |M.det|
  rw [Int.natCast_natAbs,Matrix.det_fin_two]

namespace Example

def M : Matrix (Fin 3) (Fin 3) ℤ := !![1,2,0;2,2,2;1,0,1]
def N : Matrix (Fin 3) (Fin 3) ℤ := !![2,1,3;3,3,3;0,1,0]

theorem nonnegative : (∀ i j, 0 ≤ M i j) ∧ (∀ i j, 0 ≤ N i j) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem determinants : M.det = 2 ∧ N.det = 3 := by
  norm_num [M,N,Matrix.det_fin_three]

theorem ordered_products :
    M*M = !![5,6,4;8,8,6;2,2,1] ∧
    M*N = !![8,7,9;10,10,12;2,2,3] ∧
    N*M = !![7,6,5;12,12,9;2,2,2] ∧
    N*N = !![7,8,9;15,15,18;3,3,3] := by
  decide

theorem noncommuting : ¬Commute M N := by
  intro h
  have h' := congrArg (fun T : Matrix (Fin 3) (Fin 3) ℤ => T 0 0) h.eq
  rw [ordered_products.2.1,ordered_products.2.2.1] at h'
  exact (by decide : (8:ℤ) ≠ 7) h'

theorem single_step_fails :
    (¬∀ i j, 0 < M i j) ∧ (¬∀ i j, 0 < N i j) ∧
    c2norm M = 8 ∧ c2norm N = 12 ∧
    (∑ i, M i 2) = 3 ∧ (∑ i, N i 0) = 5 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide⟩
  · intro h
    have hh := h 0 2
    norm_num [M] at hh
  · intro h
    have hh := h 2 0
    norm_num [N] at hh

theorem block_positive :
    (∀ i j, 0 < (M*M) i j) ∧ (∀ i j, 0 < (M*N) i j) ∧
    (∀ i j, 0 < (N*M) i j) ∧ (∀ i j, 0 < (N*N) i j) := by
  decide

theorem compound_sizes :
    c2norm (M*M) = 10 ∧ c2norm (M*N) = 18 ∧
    c2norm (N*M) = 14 ∧ c2norm (N*N) = 24 := by
  decide

theorem min_columns :
    (∀ j, 11 ≤ ∑ i, (M*M) i j) ∧ (∑ i, (M*M) i 2) = 11 ∧
    (∀ j, 19 ≤ ∑ i, (M*N) i j) ∧ (∑ i, (M*N) i 1) = 19 ∧
    (∀ j, 16 ≤ ∑ i, (N*M) i j) ∧ (∑ i, (N*M) i 2) = 16 ∧
    (∀ j, 25 ≤ ∑ i, (N*N) i j) ∧ (∑ i, (N*N) i 0) = 25 := by
  decide

theorem block_small :
    (∀ j, c2norm (M*M) < ∑ i, (M*M) i j) ∧
    (∀ j, c2norm (M*N) < ∑ i, (M*N) i j) ∧
    (∀ j, c2norm (N*M) < ∑ i, (N*M) i j) ∧
    (∀ j, c2norm (N*N) < ∑ i, (N*N) i j) := by
  decide

end Example
end Sadic
