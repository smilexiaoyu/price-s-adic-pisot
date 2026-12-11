import Price.SlowSpace
import Price.Swap

/-! # Laurent boundary of the elementary square in a pair of letter directions -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A]

local notation "R" => AddMonoidAlgebra ℝ (A → ℤ)

def monomialZ (z : A → ℤ) : R := AddMonoidAlgebra.single z 1

def edgeTerm (z : A → ℤ) (i : A) : A → R :=
  fun j => if j = i then monomialZ z else 0

def boundaryZ : (A → R) →ₗ[R] R where
  toFun x := ∑ i, x i * (monomialZ (counts [i]) - 1)
  map_add' x y := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

def squareZ (i j : A) : A → R :=
  (edgeTerm 0 i + edgeTerm (counts [i]) j) -
  (edgeTerm 0 j + edgeTerm (counts [j]) i)

theorem boundary_edge (z : A → ℤ) (i : A) :
    boundaryZ (edgeTerm z i) = monomialZ z * (monomialZ (counts [i]) - 1) := by
  simp [boundaryZ,edgeTerm,ite_mul]

theorem boundary_edge_ne_zero (i : A) : boundaryZ (edgeTerm 0 i) ≠ 0 := by
  have h₁ : monomialZ (0 : A → ℤ) = 1 := rfl
  rw [boundary_edge,h₁,one_mul]
  apply sub_ne_zero.mpr
  intro hh
  have hne : (0 : A → ℤ) ≠ counts [i] := by
    intro he
    simpa [counts] using congrFun he i
  have hx := congrArg (fun p : R => p.coeff 0) hh
  simp only [monomialZ,AddMonoidAlgebra.one_def,AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne hne,Finsupp.single_eq_same] at hx
  exact zero_ne_one hx

theorem boundary_square (i j : A) : boundaryZ (squareZ i j) = 0 := by
  have h₁ : monomialZ (0 : A → ℤ) = 1 := rfl
  simp only [squareZ,map_sub,map_add,boundary_edge,h₁]
  ring

/-- A determinant witness in the concrete oriented edge module. The column
at q is a single edge. All other columns have zero boundary. -/
def HasFrame (F : Inflation (A → ℤ) ((A → ℤ) × A) (A → R)) : Prop :=
  ∃ (M : Matrix A A R) (q : A), M.det ≠ 0 ∧ M.col q = edgeTerm 0 q ∧
    ∀ j, j ≠ q → boundaryZ (M.col j) = 0 ∧ Tendsto (fun n => F.mass n (M.col j)) atTop (𝓝 0)

theorem squares_of_frame (F : Inflation (A → ℤ) ((A → ℤ) × A) (A → R))
    (hadd : ∀ n x y e, F.val n (x+y) e = F.val n x e + F.val n y e)
    (hF : HasFrame F) (i j : A) : Tendsto (fun n => F.mass n (squareZ i j)) atTop (𝓝 0) := by
  obtain ⟨M,q,hd,hq,hm⟩ := hF
  apply F.remove_factor M.det hd
  exact det_smul_cycle_mem (F.slow hadd) boundaryZ M q (hq.symm ▸ boundary_edge_ne_zero q)
    (fun a ha => (hm a ha).1) (fun a ha => (hm a ha).2) _ (boundary_square i j)

end Price.Directive
