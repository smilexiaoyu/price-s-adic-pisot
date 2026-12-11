import Nonunit.Pool
import Nonunit.Matches
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Nonunit

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

def powerRule (τ : Substitution) (k : ℕ) : Substitution := fun i => iterWord τ k [i]

theorem pushPower (τ : Substitution) (k : ℕ) (z : Population) :
    pushPopulation (powerRule τ k) z = (pushPopulation τ)^[k] z := by
  induction k generalizing z with
  | zero =>
    have e : incidence (powerRule τ 0) = 1 := by
      ext i j
      change population (iterWord τ 0 [j]) i = _
      simp [iterWord_zero,population_cons,population_nil,step,Pi.single_apply,
        Matrix.one_apply]
    change incidence _ *ᵥ z = z
    rw [e,one_mulVec]
  | succ k ih =>
    have e : incidence (powerRule τ (k+1)) = incidence τ * incidence (powerRule τ k) := by
      ext i j
      change population (iterWord τ (k+1) [j]) i = _
      rw [iterWord_succ,population_substitute]
      rfl
    rw [Function.iterate_succ_apply',← ih]
    change incidence _ *ᵥ z = incidence τ *ᵥ (incidence _ *ᵥ z)
    rw [e,mulVec_mulVec]

theorem power_succ (τ : Substitution) (k : ℕ) (i : Letter) :
    powerRule τ (k+1) i = (τ i).flatMap (powerRule τ k) := by
  induction k with
  | zero =>
    have e : powerRule τ 0 = fun a => [a] := funext fun a => iterWord_zero τ [a]
    rw [e]
    simp [powerRule,iterWord_succ,iterWord_zero,substitute_def]
  | succ k ih =>
    change iterWord τ (k+1+1) [i] = _
    rw [iterWord_succ,substitute_def, ← show powerRule τ (k+1) i =
      iterWord τ (k+1) [i] from rfl, ih, List.flatMap_assoc]
    apply congrArg (List.flatMap · (τ i))
    funext a
    exact ((iterWord_succ τ k [a]).trans (substitute_def _ _)).symm

theorem power_step (τ : Substitution) (k : ℕ) (i j : Letter) (z : Population)
    (h : Hit (powerRule τ (k+1)) i j z) :
    ∃ (x y : Word) (a b : Letter) (r s : Word), τ i = x ++ a :: r ∧ τ j = y ++ b :: s ∧
      Hit (powerRule τ k) a b (pushPopulation τ z + population y - population x) := by
  apply (meet_map _ _ _ _).mp
  unfold Hit at h
  rw [power_succ,power_succ,pushPower,Function.iterate_succ_apply,← pushPower] at h
  exact h

theorem hit_zero {τ σ : Substitution} {i j : Letter} {z : Population}
    (hn : σ i ≠ []) (h : Hit (powerRule τ 0) i j z) : Hit σ i j z := by
  unfold Hit at h
  rw [pushPower,Function.iterate_zero_apply,powerRule,iterWord_zero,powerRule,iterWord_zero] at h
  obtain ⟨x,y,a,r,s,hx,hy,he⟩ := h
  have h1 := congrArg List.length hx
  have h2 := congrArg List.length hy
  simp only [List.length_cons,List.length_append,List.length_nil] at h1 h2
  have ex : x = [] := List.length_eq_zero_iff.mp (by omega)
  have ey : y = [] := List.length_eq_zero_iff.mp (by omega)
  simp [ex,ey,population_nil] at hx hy he
  rw [← he,hy.1,← hx.1]
  exact hit_self σ i hn

namespace Model
variable (d : Model F)
variable [Nat.AtLeastTwo AlphabetSize.card]

theorem periodic (w : ℕ → I) (s : ℕ) {m : ℕ} (hm : 0 < m)
    (i j : Letter) (z : Population) (ho : PositiveParentOverlap d.ℓ i j z) :
    ∃ k, Hit (powerRule (B F w s m) k) i j z := by
  obtain ⟨k,⟨v,a⟩,hp,hq⟩ := exists_common_descendant_of_overlap _ _ _
    (primB d.ok w s hm) (pisot_power d.ok d.hb d.root w s hm) (d.lens w s m) i j z ho
  obtain ⟨x,r,hx,he⟩ := (mem_occurrences_iff ..).mp hp
  obtain ⟨y,t,hy,hf⟩ := (mem_occurrences_iff ..).mp hq
  rw [zero_add] at he
  exact ⟨k,x,y,a,r,t,hx,hy,by rw [pushPower]; exact he.symm.trans hf⟩

theorem pump (w : ℕ → I) (s p m : ℕ) (hm : 0 < m)
    (hc : ∀ z ∈ d.Pool, ∀ i, |Price.Directive.piVec d.f (F.matrix ^ m *ᵥ z) i| ≤ 1)
    (heq : ∀ i j, ∀ z ∈ d.Pool, Hit (B F w s (p+m)) i j z → Hit (B F w s p) i j z)
    (i j : Letter) (z : Population) (hz : z ∈ d.Pool) (ho : PositiveParentOverlap d.ℓ i j z) :
    Hit (B F w s p) i j z := by
  obtain ⟨k,hk⟩ := d.periodic w (s+p) hm i j z ho
  clear ho
  suffices aux : PositiveParentOverlap d.ℓ i j z ∧ Hit (B F w s p) i j z from aux.2
  induction k generalizing i j z with
  | zero =>
    have h := hit_zero (List.ne_nil_of_length_pos (d.ok.nonempty_block w s p i)) hk
    exact ⟨d.hit_positive w s p h,h⟩
  | succ k ih =>
    obtain ⟨x,y,a,b,r,t,hx,hy,hn⟩ := power_step _ _ _ _ _ hk
    have pos (k : ℕ) (a b : Letter) (v : Population)
        (h : Hit (powerRule (B F w (s+p) m) k) a b v) :
        PositiveParentOverlap d.ℓ a b v := by
      induction k generalizing a b v with
      | zero => exact d.hit_positive w s 0 (hit_zero (by simp [B]) h)
      | succ k ih' =>
        obtain ⟨x,y,u,v,r,t,hx,hy,hh⟩ := power_step _ _ _ _ _ h
        exact d.parent _ (pow_pos d.bpos m) (d.lens w (s+p) m) hx hy (ih' _ _ _ hh)
    have hov := pos _ _ _ _ hn
    have hp : ∀ i, |Price.Directive.piVec d.f (pushPopulation (B F w (s+p) m) z) i| ≤ 1 := by
      change ∀ i, |Price.Directive.piVec d.f (incidence _ *ᵥ z) i| ≤ 1
      rw [incB]
      exact hc z hz
    have hy' := d.pool_child (w := w) (s := s+p)
      (x := x) (y := y) ⟨m,i,[],a::r,by simpa [B] using hx.symm⟩
      ⟨m,j,[],b::t,by simpa [B] using hy.symm⟩ hp hov
    refine ⟨d.parent _ (pow_pos d.bpos m) (d.lens w (s+p) m) hx hy hov,heq i j z hz ?_⟩
    rw [hit_block,meet_map]
    exact ⟨x,y,a,b,r,t,hx,hy,(ih a b _ hy' hn).2⟩

/-- A single bound works for every ordering, including nonrecurrent directives. -/
theorem uniform [Nonempty I] :
    ∃ N : ℕ, ∀ (w : ℕ → I) (s : ℕ), ∃ p ≤ N, ∀ i j, ∀ z ∈ d.Pool,
      PositiveParentOverlap d.ℓ i j z → Hit (B F w s p) i j z := by
  classical
  obtain ⟨k,hk,hc⟩ := d.control
  let _ : Fintype d.Pool := d.finite_pool.fintype
  let V := Letter → Letter → d.Pool → Bool
  let r := Fintype.card V
  refine ⟨r*k,fun w s => ?_⟩
  let g : Fin (r+1) → V := fun t i j z => decide (Hit (B F w s (t.val*k)) i j z.val)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self r)
  suffices aux : ∀ a b : Fin (r+1), a < b → g a = g b →
      ∃ p ≤ r*k, ∀ i j, ∀ z ∈ d.Pool,
        PositiveParentOverlap d.ℓ i j z → Hit (B F w s p) i j z by
    rcases lt_or_gt_of_ne hab with h|h
    · exact aux a b h he
    · exact aux b a h he.symm
  intro a b hl he
  have hle : a.val*k+k ≤ b.val*k := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right k hl
  let m := b.val*k-a.val*k
  have hm : k ≤ m := by unfold m; omega
  refine ⟨a.val*k,Nat.mul_le_mul_right k (by omega),
    d.pump w s _ m (hk.trans_le hm) (hc m hm) ?_⟩
  intro i j z hz h
  have e := congrFun (congrFun (congrFun he i) j) ⟨z,hz⟩
  rw [show a.val*k+m = b.val*k by unfold m; omega] at h
  simpa [g,h] using e

end Model
end Nonunit
