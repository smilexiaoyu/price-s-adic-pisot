import Higher.Pool
import Higher.Periodic
open Matrix Filter Finset CommonMatrix
open PaperLib.Pisot.Native hiding block incidence
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d] [Nat.AtLeastTwo AlphabetSize.card]

open Nonunit (powerRule power_step hit_zero meet_map)
variable {σ : Sadic.Seq d} {q : ℝ} {K : ℕ} {f : ℕ → Vec d}

/-- At cut s+p the weights are the true lengths in the original alphabet. -/
def Wins (σ : Sadic.Seq d) (K : ℕ) (q : ℝ) (s p : ℕ) :=
  ∀ i j, ∀ z ∈ pool K q, Cross (mat σ 0 (s+p)) i j z → Hit (B σ s p) i j z

/-- Transfer at the later cut. Only the initial overlap needs a change of
lengths. The pullback induction uses the signs forced by a witnessed hit. -/
theorem pump (d : Bounds σ K q) (t : Track σ f) (s p m : ℕ) (hm : 0 < m)
    (hc : ∀ z ∈ pool K q, Short σ f (s+p) m z ∧
      ∀ i, Short σ f (s+p) m (step i-z) ∧ Short σ f (s+p) m (z+step i))
    (heq : ∀ i j, ∀ z ∈ pool K q, Hit (B σ s (p+m)) i j z ↔ Hit (B σ s p) i j z) :
    Wins σ K q s (p+m) := by
  intro i j z hz ho
  have hv : ∃ k, Hit (powerRule (B σ (s+p) m) k) i j z := by
    apply periodic σ (s+p) m (d.good_block _ hm)
    intro ℓ β hl hb he
    have hpath : mat σ 0 (s+(p+m)) = mat σ 0 (s+p) * mat σ (s+p) m := by
      rw [← Nat.add_assoc, mat_append σ 0 (s+p), Nat.zero_add]
    rw [hpath] at ho
    exact overlap_of_ends hl
      (transfer (mat_nonneg σ 0 (s+p)) (t.norm (s+p)) hl hb he ((hc z hz).2 i).1 ho.1)
      (transfer (mat_nonneg σ 0 (s+p)) (t.norm (s+p)) hl hb he ((hc z hz).2 j).2 ho.2)
  obtain ⟨k,hk⟩ := hv
  clear ho
  apply (heq i j z hz).mpr
  induction k generalizing i j z with
  | zero => exact hit_zero (List.ne_nil_of_length_pos (d.pos.nonempty_block s p i)) hk
  | succ k ih =>
    obtain ⟨x,y,a,b,r,u,hx,hy,hn⟩ := power_step _ _ _ _ _ hk
    have hp : ∀ i, |piVec (f (s+p)) (pushPopulation (B σ (s+p) m) z) i| ≤ 1 := by
      change ∀ i, |piVec _ (PaperLib.Pisot.Native.incidence _ *ᵥ z) i| ≤ 1
      rw [incB]
      exact fun i => ((hc z hz).1 i).le
    have hy' := child d t (s := s+p) (x := x) (y := y)
      ⟨m,i,[],a::r,by simpa [B] using hx.symm⟩
      ⟨m,j,[],b::u,by simpa [B] using hy.symm⟩ hp (hit_signs hn)
    apply (heq i j z hz).mp
    rw [hit_block,meet_map]
    exact ⟨x,y,a,b,r,u,hx,hy,ih a b _ hy' hn⟩

theorem uniform (K : ℕ) (q : ℝ) (hq : 0 ≤ q) (h1 : q < 1) :
    ∃ N : ℕ, ∀ {σ : Sadic.Seq d} {f : ℕ → Vec d}, Bounds σ K q → Track σ f →
      ∀ s, ∃ p ≤ N, Wins σ K q s p := by
  classical
  obtain ⟨k,hk,hc⟩ := control K q hq h1
  let _ : Fintype (pool K q) := (finite_pool K q).fintype
  let V := Letter → Letter → pool K q → Bool
  let r := Fintype.card V
  refine ⟨r*k,?_⟩
  intro σ f d t s
  let g : Fin (r+1) → V := fun u i j z => decide (Hit (B σ s (u.val*k)) i j z.val)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self r)
  suffices aux : ∀ a b : Fin (r+1), a < b → g a = g b → ∃ p ≤ r*k, Wins σ K q s p by
    rcases lt_or_gt_of_ne hab with h|h
    · exact aux a b h he
    · exact aux b a h he.symm
  intro a b hl he
  have hle : a.val*k+k ≤ b.val*k := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right k hl
  let m := b.val*k-a.val*k
  have hm : k ≤ m := by unfold m; omega
  have hsize : a.val*k+m = b.val*k := by unfold m; omega
  refine ⟨a.val*k+m,by rw [hsize]; exact Nat.mul_le_mul_right k (by omega),
    pump d t s _ m (hk.trans_le hm) (hc _ hm d t _) ?_⟩
  intro i j z hz
  have e := congrFun (congrFun (congrFun he i) j) ⟨z,hz⟩
  rw [hsize]
  constructor <;> intro h <;> simpa [g,h] using e

end Sadic

