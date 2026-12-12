import Commute.Balance
import Commute.Rates

open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset Price.Directive
open scoped Topology
noncomputable section
namespace Twin

variable {n : ℕ} [AlphabetSize n] {J : Type*} {F : Bank Letter J}

structure Frame (F : Bank Letter J) where
  data : Nonunit.Model (F.core F.first)
  freq : data.f = F.f
  len : data.ℓ = (F.mdl F.first).ℓ
  disc : ∀ w s, Discrepancy (F.directive w) s data.f data.D
  U : ℕ → ℝ
  summable : Summable U
  bound : ∀ w s m, mass data.f (F.T w s m) ≤ U m

theorem Bank.frame (F : Bank Letter J) [Fintype J] : Nonempty (Frame F) := by
  let d := F.mdl F.first
  have hs (j : J) : Summable (fun a : ℕ => mass F.f (F.M j ^ a)) := by
    have hh := sums_right d (F.mdl j) (F.comm F.first j)
    exact summable_sum fun i _ => summable_sum fun k _ => hh i k
  obtain ⟨U,hn,hu,h⟩ := F.bound_on (f := F.f) d.norm (fun j =>
    ⟨_,shared_eig d (F.mdl j) (F.comm F.first j)⟩) hs univ
  have hb (w : F.Path) (s m : ℕ) : mass F.f (F.T w s m) ≤ U m := by
    obtain ⟨l,hl,he⟩ := F.as_list w s m
    rw [he,← hl]
    exact h l (fun x _ => mem_univ x)
  obtain ⟨D,hD⟩ := F.uniform_discrepancy_of_summable hn hu hb
  let e : Nonunit.Model (F.core F.first) := {d with
    D := max d.D D
    hd := d.hd.trans (le_max_left ..)
    disc := fun w s u hu i => (d.disc w s u hu i).trans (le_max_left ..) }
  exact ⟨e,rfl,rfl,fun w s u hu i => (hD w s u hu i).trans (le_max_right ..),U,hu,hb⟩

namespace Frame
variable (d : Frame F)

theorem scale (w : F.Path) (s m : ℕ) (z : Population) :
    d.data.H (F.T w s m *ᵥ z) = F.rate w s m * d.data.H z := by
  unfold Nonunit.Model.H
  rw [d.len]
  exact F.rate_scale w s m z

/-- Uniform geometric decay on every suffix, including a residual length. -/
theorem geometric :
    ∃ k : ℕ, 0 < k ∧ ∀ (w : F.Path) (s r q : ℕ),
      mass d.data.f (F.T w s (k*q+r)) ≤ (1/2 : ℝ)^q * d.U r := by
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (d.summable.tendsto_atTop_zero.eventually_le_const (show (0:ℝ) < 1/2 by norm_num))).exists
  refine ⟨k,hk,fun w s r q => ?_⟩
  induction q generalizing s with
  | zero => simpa using d.bound w s r
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*q), Nat.add_assoc, pow_succ', mul_assoc]
    have he := F.rate_eig w s k
    rw [← d.freq] at he
    unfold Bank.T
    rw [mat_append]
    exact (mass_mul d.data.norm he _).trans (mul_le_mul ((d.bound w s k).trans h)
      (ih (s+k)) (mass_nn ..) (by norm_num))

theorem control :
    ∃ k : ℕ, 0 < k ∧ ∀ m ≥ k, ∀ w s, ∀ z ∈ d.data.Pool, ∀ i,
      |piVec d.data.f (F.T w s m *ᵥ z) i| ≤ 1 := by
  have he : ∀ᶠ m in atTop, ∀ z ∈ d.data.Pool, d.U m * (∑ j, |(z j : ℝ)|) ≤ 1 :=
    (eventually_all_finite d.data.finite_pool).mpr fun z _ =>
      (d.summable.tendsto_atTop_zero.mul_const (∑ j, |(z j : ℝ)|)).eventually_le_const (by simp)
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  refine ⟨k+1,by omega,fun m hm w s z hz i => ?_⟩
  rw [err_vec,mulVec,dotProduct]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (hk m (by omega) z hz)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((err_le ..).trans (d.bound w s m)) (abs_nonneg _)

end Frame
end Twin
