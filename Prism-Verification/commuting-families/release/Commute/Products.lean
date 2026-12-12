import Powers.Main

/-! Products here are products of matrices. Word substitution is always
the ordered Price.Directive.block. -/
open Matrix Filter Finset Set Topology CommonMatrix Price Price.Directive
namespace Twin

variable {A J : Type*} [Fintype A] [DecidableEq A]

structure Bank (A J : Type*) [Fintype A] [DecidableEq A] where
  core : J → Family A Unit
  ok : ∀ j, Nonunit.DataOK (core j)
  comm : ∀ i j, Commute (core i).matrix (core j).matrix
  first : J

namespace Bank
variable (F : Bank A J)

abbrev M (j : J) := (F.core j).matrix

structure Step (F : Bank A J) where
  idx : J
  rule : Rule A
  eqn : incidence rule = F.M idx

abbrev Path (F : Bank A J) := ℕ → F.Step
def directive (w : F.Path) : Price.Directive.Seq A := fun k => (w k).rule
abbrev T (w : F.Path) (s m : ℕ) := mat (F.directive w) s m

def P (l : List J) := (l.map F.M).prod
@[simp] theorem nilP : F.P [] = 1 := by simp [P]
@[simp] theorem consP (i : J) (l : List J) : F.P (i::l) = F.M i * F.P l := by simp [P]
theorem appP (l r : List J) : F.P (l++r) = F.P l * F.P r := by simp [P]

theorem as_list (w : F.Path) (s m : ℕ) :
    ∃ l : List J, l.length = m ∧ F.T w s m = F.P l := by
  induction m with
  | zero => exact ⟨[],rfl,by simp [T]⟩
  | succ m ih =>
    obtain ⟨l,hl,h⟩ := ih
    refine ⟨l++[(w (s+m)).idx], by simp [hl], ?_⟩
    have e : mat (F.directive w) (s+m) 1 = F.M (w (s+m)).idx := by
      have eb : block (F.directive w) (s+m) 1 = (w (s+m)).rule := by
        funext i
        simp [block, directive]
      unfold mat
      rw [eb,(w (s+m)).eqn]
    unfold T at *
    rw [mat_append,h,e,appP,consP,nilP,mul_one]

theorem split_index [DecidableEq J] (j : J) (S : Finset J) (l : List J) (hl : ∀ x ∈ l, x ∈ insert j S)
    :
    ∃ (a : ℕ) (u : List J), (∀ x ∈ u, x ∈ S) ∧ a + u.length = l.length ∧
      F.P l = F.M j ^ a * F.P u := by
  induction l with
  | nil => exact ⟨0,[],by simp⟩
  | cons i l ih =>
    obtain ⟨a,u,hu,ha,h⟩ := ih (fun x hx => hl x (by simp [hx]))
    rcases mem_insert.mp (hl i (by simp)) with rfl|hi
    · exact ⟨a+1,u,hu,by simp; omega,by rw [consP,h,pow_succ',mul_assoc]⟩
    · refine ⟨a,i::u,by simpa using And.intro hi hu,by simp [← ha,Nat.add_assoc],?_⟩
      rw [consP,consP,h,← mul_assoc,((F.comm i j).pow_right a).eq,mul_assoc]

theorem nonnegP (l : List J) (i j : A) : 0 ≤ F.P l i j := by
  induction l generalizing i with
  | nil => simp [Matrix.one_apply]; split <;> simp
  | cons t l ih =>
    rw [consP,Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg ((F.core t).matrix_nonneg i k) (ih k)

theorem detP (l : List J) : (F.P l).det ≠ 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [consP,det_mul]
    exact mul_ne_zero (F.ok i).nonsingular ih

theorem columnP (l : List J) (j : A) : ∃ i, 0 < F.P l i j := by
  by_contra! h
  have hz (i : A) := le_antisymm (h i) (F.nonnegP l i j)
  have he := congrArg (fun D : Matrix A A ℤ => D j j) (Matrix.adjugate_mul (F.P l))
  simp [Matrix.mul_apply,hz] at he
  exact F.detP l he.symm

theorem pos_mul (B : Matrix A A ℤ) (h : ∀ i j, 0 < B i j)
    (u : List J) (i j : A) : 0 < (B * F.P u) i j := by
  obtain ⟨a,ha⟩ := F.columnP u j
  rw [Matrix.mul_apply]
  exact sum_pos' (fun k _ => mul_nonneg (h i k).le (F.nonnegP u k j))
    ⟨a,mem_univ _,mul_pos (h i a) ha⟩

theorem swap (j : J) (l : List J) : Commute (F.M j) (F.P l) := by
  induction l with
  | nil => rw [nilP]; exact Commute.one_right _
  | cons i l ih => rw [consP]; exact (F.comm j i).mul_right ih

theorem of_support (S : Finset J) :
    ∃ b : ℕ, ∀ l : List J, (∀ x ∈ l, x ∈ S) → b ≤ l.length → ∀ i j, 0 < F.P l i j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,fun l h hl => ?_⟩
    cases l with
    | nil => simp at hl
    | cons i l => exact False.elim (notMem_empty _ (h i (by simp)))
  | @insert j S _ ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := eventually_atTop.mp ((F.ok j).eventually_positive (fun _ => ()) 0)
    simp only [Family.mat_eq_pow] at hc
    refine ⟨c+b,fun l hl h => ?_⟩
    obtain ⟨a,u,hu,ha,he⟩ := F.split_index j S l hl
    rw [he]
    by_cases hh : c ≤ a
    · exact F.pos_mul _ (hc a hh) u
    rw [((F.swap j u).pow_left a).eq]
    have hr : F.P (List.replicate a j) = F.M j ^ a := by simp [P]
    rw [← hr]
    exact F.pos_mul _ (hb u hu (by omega)) _

theorem eventually_positive [Fintype J] (w : F.Path) (s : ℕ) :
    ∀ᶠ p in atTop, ∀ i j, 0 < mat (F.directive w) s p i j := by
  obtain ⟨b,hb⟩ := F.of_support univ
  refine eventually_atTop.mpr ⟨b,fun p hp => ?_⟩
  obtain ⟨l,hl,he⟩ := F.as_list w s p
  unfold T at he
  rw [he]
  exact hb l (by simp) (by omega)

theorem primP [Fintype J] (l : List J) (hl : 0 < l.length) : Primitive (F.P l) := by
  obtain ⟨b,hb⟩ := F.of_support univ
  have rep (m : ℕ) : ∃ u : List J, u.length = m*l.length ∧ F.P u = F.P l ^ m := by
    induction m with
    | zero => exact ⟨[],by simp⟩
    | succ m ih =>
      obtain ⟨u,hu,he⟩ := ih
      exact ⟨u++l,by simp [hu,Nat.succ_mul],by rw [appP,he,pow_succ]⟩
  obtain ⟨u,hu,he⟩ := rep (b+1)
  refine ⟨b+1,by omega,?_⟩
  rw [← he]
  exact hb u (by simp) (by nlinarith)

theorem nonempty_block (w : F.Path) (s m : ℕ) (j : A) :
    0 < (block (F.directive w) s m j).length := by
  obtain ⟨l,_,he⟩ := F.as_list w s m
  obtain ⟨i, hi⟩ := F.columnP l j
  unfold T at he
  rw [← he,mat_entry] at hi
  by_contra! hh
  simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hh)] at hi

theorem length_bound [Fintype J] :
    ∃ K : ℕ, ∀ i : F.Step, ∀ a, (i.rule a).length ≤ K := by
  obtain ⟨K,hK⟩ := Finite.exists_le fun x : J × A => (∑ j, F.M x.1 j x.2).toNat
  refine ⟨K, fun i a => ?_⟩
  have h := hK (i.idx,a)
  change (∑ j, F.M i.idx j a).toNat ≤ K at h
  rw [← i.eqn] at h
  change (∑ j, counts (i.rule a) j).toNat ≤ K at h
  simpa only [sum_counts,Int.toNat_natCast] using h

end Bank
end Twin
