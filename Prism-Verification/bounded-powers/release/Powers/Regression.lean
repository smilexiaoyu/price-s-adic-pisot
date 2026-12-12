import Powers.Main
import Nonunit.Example

/-! The exact sorted square-power rule and arbitrary binary switching. -/
open CommonMatrix Price Price.Directive Matrix
namespace Powers.Regression

abbrev M := Nonunit.Example.M
def sigma : Rule (Fin 2) := Nonunit.Example.rule false
def tau : Rule (Fin 2) := fun a =>
  if a = 0 then List.replicate 10 0 ++ List.replicate 4 1
  else List.replicate 4 0 ++ List.replicate 2 1

theorem count_sigma : incidence sigma = M := Nonunit.Example.family.incidence_eq false

theorem count_tau : incidence tau = M ^ 2 := by
  ext i j
  rw [pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> decide

theorem determinants : (incidence sigma).det = 2 ∧ (incidence tau).det = 4 := by
  have hd : M.det = 2 := Nonunit.Example.determinant
  rw [count_sigma,count_tau,det_pow,hd]
  decide

/-- Even allowing every possible ordering in both factors cannot produce tau. -/
theorem no_split (f g : Rule (Fin 2)) (hf : incidence f = M) (_hg : incidence g = M) :
    (fun a => (g a).flatMap f) ≠ tau := by
  intro h
  have he : (g 0).flatMap f = tau 0 := congrFun h 0
  cases eq : g 0 with
  | nil =>
    rw [eq] at he
    exact (by decide : ([] : List (Fin 2)) ≠ tau 0) he
  | cons a u =>
    rw [eq,List.flatMap_cons] at he
    have hc : counts (f a) = counts (sigma a) := funext fun i =>
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℤ => N i a) (hf.trans count_sigma.symm)
    have hl := congrArg (fun z : Fin 2 → ℤ => ∑ i, z i) hc
    simp only [sum_counts, Int.natCast_inj] at hl
    have ht := congrArg (List.take (f a).length) he
    rw [List.take_left,hl] at ht
    rw [ht] at hc
    have hb := congrFun hc 1
    fin_cases a <;> revert hb <;> decide

theorem switching (w : ℕ → Bool) :
    PureSystem (shift (fun k => if w k then tau else sigma) 0) := by
  apply Powers.two (by decide) M _ Nonunit.Example.primitive Nonunit.Example.pisot
  · intro k
    cases h : w k
    · exact Or.inl count_sigma
    · exact Or.inr count_tau
  · intro i j
    rw [← count_sigma]
    exact Int.natCast_nonneg _

end Powers.Regression
