import Powers.Frame
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open Nonunit (powerRule Hit power_step hit_zero pushPower meet_map)
open scoped Topology
noncomputable section
namespace Powers
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Bank Letter I}

namespace Frame
variable (d : Frame F)
variable [Nat.AtLeastTwo AlphabetSize.card]

theorem periodic (w : ℕ → I) (s : ℕ) {m : ℕ} (hm : 0 < m)
    (i j : Letter) (z : Population) (ho : PositiveParentOverlap d.data.ℓ i j z) :
    ∃ k, Hit (powerRule (B F w s m) k) i j z := by
  obtain ⟨k,⟨v,a⟩,hp,hq⟩ := exists_common_descendant_of_overlap _ _ _
    (d.primB w s hm) (d.pisotB w s hm) (d.lens w s m) i j z ho
  obtain ⟨x,r,hx,he⟩ := (mem_occurrences_iff ..).mp hp
  obtain ⟨y,t,hy,hf⟩ := (mem_occurrences_iff ..).mp hq
  rw [zero_add] at he
  exact ⟨k,x,y,a,r,t,hx,hy,by rw [pushPower]; exact he.symm.trans hf⟩

theorem pump (w : ℕ → I) (s p m : ℕ) (hm : 0 < m)
    (hc : ∀ z ∈ d.data.Pool, ∀ i, |Price.Directive.piVec d.data.f (F.matrix ^ F.E w (s+p) m *ᵥ z) i| ≤ 1)
    (heq : ∀ i j, ∀ z ∈ d.data.Pool, Hit (B F w s (p+m)) i j z → Hit (B F w s p) i j z)
    (i j : Letter) (z : Population) (hz : z ∈ d.data.Pool) (ho : PositiveParentOverlap d.data.ℓ i j z) :
    Hit (B F w s p) i j z := by
  obtain ⟨k,hk⟩ := d.periodic w (s+p) hm i j z ho
  clear ho
  suffices aux : PositiveParentOverlap d.data.ℓ i j z ∧ Hit (B F w s p) i j z from aux.2
  induction k generalizing i j z with
  | zero =>
    have h := hit_zero (List.ne_nil_of_length_pos (d.ok.nonempty_block w s p i)) hk
    exact ⟨d.hit_positive w s p h,h⟩
  | succ k ih =>
    obtain ⟨x,y,a,b,r,t,hx,hy,hn⟩ := power_step _ _ _ _ _ hk
    have pos (k : ℕ) (a b : Letter) (v : Population)
        (h : Hit (powerRule (B F w (s+p) m) k) a b v) :
        PositiveParentOverlap d.data.ℓ a b v := by
      induction k generalizing a b v with
      | zero => exact d.hit_positive w s 0 (hit_zero (by simp [B]) h)
      | succ k ih' =>
        obtain ⟨x,y,u,v,r,t,hx,hy,hh⟩ := power_step _ _ _ _ _ h
        exact d.data.parent _ (pow_pos d.data.bpos (F.E w (s+p) m)) (d.lens w (s+p) m) hx hy (ih' _ _ _ hh)
    have hov := pos _ _ _ _ hn
    have hp : ∀ i, |Price.Directive.piVec d.data.f (pushPopulation (B F w (s+p) m) z) i| ≤ 1 := by
      change ∀ i, |Price.Directive.piVec d.data.f (incidence _ *ᵥ z) i| ≤ 1
      rw [incB]
      exact hc z hz
    have hy' := d.pool_child (w := w) (s := s+p)
      (x := x) (y := y) ⟨m,i,[],a::r,by simpa [B] using hx.symm⟩
      ⟨m,j,[],b::t,by simpa [B] using hy.symm⟩ hp hov
    refine ⟨d.data.parent _ (pow_pos d.data.bpos (F.E w (s+p) m)) (d.lens w (s+p) m) hx hy hov,heq i j z hz ?_⟩
    rw [hit_block,meet_map]
    exact ⟨x,y,a,b,r,t,hx,hy,(ih a b _ hy' hn).2⟩

/-- A single bound works for every ordering, including nonrecurrent directives. -/
theorem uniform_levels :
    ∃ N : ℕ, ∀ (w : ℕ → I) (s : ℕ), ∃ p ≤ N, ∀ i j, ∀ z ∈ d.data.Pool,
      PositiveParentOverlap d.data.ℓ i j z → Hit (B F w s p) i j z := by
  classical
  obtain ⟨k,hk,hc⟩ := d.data.control
  let _ : Fintype d.data.Pool := d.data.finite_pool.fintype
  let V := Letter → Letter → d.data.Pool → Bool
  let r := Fintype.card V
  refine ⟨r*k,fun w s => ?_⟩
  let g : Fin (r+1) → V := fun t i j z => decide (Hit (B F w s (t.val*k)) i j z.val)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self r)
  suffices aux : ∀ a b : Fin (r+1), a < b → g a = g b →
      ∃ p ≤ r*k, ∀ i j, ∀ z ∈ d.data.Pool,
        PositiveParentOverlap d.data.ℓ i j z → Hit (B F w s p) i j z by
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
    d.pump w s _ m (hk.trans_le hm) (hc _ (hm.trans (F.lower w (s+a.val*k) m))) ?_⟩
  intro i j z hz h
  have e := congrFun (congrFun (congrFun he i) j) ⟨z,hz⟩
  rw [show a.val*k+m = b.val*k by unfold m; omega] at h
  simpa [g,h] using e


/-- The bound is on the elapsed exponent. The winning depth is a real cut. -/
theorem uniform :
    ∃ N : ℕ, ∀ (w : ℕ → I) (s : ℕ), ∃ p, F.E w s p ≤ N ∧ ∀ i j, ∀ z ∈ d.data.Pool,
      PositiveParentOverlap d.data.ℓ i j z → Hit (B F w s p) i j z := by
  obtain ⟨N,hN⟩ := d.uniform_levels
  refine ⟨N*F.Q,fun w s => ?_⟩
  obtain ⟨p,hp,hw⟩ := hN w s
  exact ⟨p,(F.upper w s p).trans (Nat.mul_le_mul_right F.Q hp),hw⟩

end Frame
end Powers
