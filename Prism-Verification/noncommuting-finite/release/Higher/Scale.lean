import Higher.Language
open Matrix Filter Finset CommonMatrix
open PaperLib.Pisot.Native hiding block incidence
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d] [Nat.AtLeastTwo AlphabetSize.card]

variable {σ : Sadic.Seq d} {K : ℕ} {q : ℝ}

omit [Nat.AtLeastTwo AlphabetSize.card] in
private theorem up (σ : Sadic.Seq d) (l : ℕ) (u : List Letter) (b : ℕ)
    (hb : ∀ i, (block σ 0 l i).length ≤ b) :
    (u.flatMap (block σ 0 l)).length ≤ u.length * b := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := hb i
    omega

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem Bounds.up_step (d : Bounds σ K q) (l b : ℕ)
    (hb : ∀ i, (block σ 0 l i).length ≤ b) (j : Letter) :
    (block σ 0 (l+1) j).length ≤ K*b :=
  (up σ l (σ (0+l) j) b hb).trans (Nat.mul_le_mul_right b (d.cap _ _))

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem Bounds.up_many (d : Bounds σ K q) (l b : ℕ)
    (hb : ∀ i, (block σ 0 l i).length ≤ b) (m : ℕ) :
    ∀ j, (block σ 0 (l+m) j).length ≤ K^m*b := by
  induction m with
  | zero => simpa using hb
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ',mul_assoc]
    exact d.up_step _ _ ih

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem Bounds.comparable (d : Bounds σ K q) (l : ℕ) (i j : Letter) :
    (block σ 0 l j).length ≤ K * (block σ 0 l i).length := by
  cases l with
  | zero => simpa using d.hk
  | succ l =>
    apply d.up_step
    intro a
    have h : [a] <:+: σ (0+l) i :=
      (List.singleton_infix_iff _ _).2 (List.count_pos_iff.mp
        (by exact_mod_cast (show (0:ℤ) < ((σ (0+l) i).count a : ℤ) from d.pos _ _ _)))
    have hh := (h.flatMap (block σ 0 l)).length_le
    rw [List.flatMap_singleton] at hh
    exact hh

/-- First true level with all letter images of length at least 2R. -/
theorem Bounds.scales (d : Bounds σ K q) (N : ℕ) :
    ∃ C : ℕ, 1 < C ∧ ∀ R : ℕ, 0 < R → ∃ l : ℕ,
      (∀ i, 2 * R ≤ (block σ 0 l i).length) ∧
      ∀ p ≤ N, ∀ i, 2 * (block σ 0 (l+p) i).length ≤ C*R := by
  classical
  refine ⟨2*(K^(N+1)*(K*2))+2,by omega,fun R hR => ?_⟩
  have h : ∃ m, ∀ i, 2 * R ≤ (block σ 0 m i).length := (d.pos.growth 0 (2*R)).exists
  have ne : Nat.find h ≠ 0 := by
    intro e
    have hh := Nat.find_spec h 0
    rw [e] at hh
    simp only [block,List.length_cons,List.length_nil] at hh
    omega
  refine ⟨Nat.find h,Nat.find_spec h,fun p hp i => ?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero ne
  have hn := Nat.find_min h (show m < Nat.find h by omega)
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  have hb (j) := (d.comparable m a j).trans (Nat.mul_le_mul_left K ha.le)
  rw [show Nat.find h+p = m+(p+1) by omega]
  have he := (d.up_many m _ hb (p+1) i).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right d.hk (Nat.succ_le_succ hp)))
  rw [Nat.pow_succ] at he
  apply (Nat.mul_le_mul_left 2 he).trans
  rw [Nat.add_mul]
  apply le_trans _ (Nat.le_add_right _ _)
  exact le_of_eq (by ring)

end Sadic


