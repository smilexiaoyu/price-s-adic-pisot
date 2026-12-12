import Moving.Basic
open Matrix Filter Finset CommonMatrix
open PaperLib.Pisot.Native hiding block incidence
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Drift

scoped instance alphabet : AlphabetSize 2 := ⟨by decide⟩
scoped instance two_letters : Nat.AtLeastTwo AlphabetSize.card := ⟨by decide⟩
abbrev A := Fin 2
abbrev B (σ : Drift.Seq) (s m : ℕ) : Substitution := block σ s m

def Positive (σ : Drift.Seq) := ∀ k i j, 0 < Price.Directive.incidence (σ k) i j

structure Bounds (σ : Drift.Seq) (K : ℕ) (q : ℝ) : Prop where
  pos : Positive σ
  nz : ∀ k, (Price.Directive.incidence (σ k)).det ≠ 0
  cap : ∀ k i, (σ k i).length ≤ K
  hk : 1 ≤ K
  hq : 0 ≤ q
  small : q < 1
  ratio : ∀ k, tight (Price.Directive.incidence (σ k)) q

structure Track (σ : Drift.Seq) (f : ℕ → Vec) : Prop where
  norm : ∀ t, normed (f t)
  link : ∀ t, between (Price.Directive.incidence (σ t)) (f t) (f (t+1))

variable {σ : Drift.Seq}

theorem mat_one (σ : Drift.Seq) (s : ℕ) :
    mat σ s 1 = Price.Directive.incidence (σ s) := by
  have he : block σ s 1 = σ s := by funext a; simp [block]
  rw [mat,he]

theorem incB (σ : Drift.Seq) (s m : ℕ) :
    PaperLib.Pisot.Native.incidence (B σ s m) = mat σ s m := by
  ext i j
  exact congrFun (pop_eq _) i

theorem hit_block (σ : Drift.Seq) (s m k : ℕ)
    (i j : Letter) (z : Population) :
    Hit (B σ s (m+k)) i j z ↔
    Meet ((B σ (s+m) k i).flatMap (B σ s m))
      ((B σ (s+m) k j).flatMap (B σ s m))
      (pushPopulation (B σ s m) (pushPopulation (B σ (s+m) k) z)) := by
  have he : pushPopulation (B σ s (m+k)) z =
      pushPopulation (B σ s m) (pushPopulation (B σ (s+m) k) z) := by
    change PaperLib.Pisot.Native.incidence _ *ᵥ z =
      PaperLib.Pisot.Native.incidence _ *ᵥ (PaperLib.Pisot.Native.incidence _ *ᵥ z)
    rw [incB,incB,incB,mat_append,mulVec_mulVec]
  unfold Hit
  rw [he]
  simp only [B,block_append]

namespace Positive
variable (h : Positive σ)
include h

theorem mat_pos (s : ℕ) {m : ℕ} (hm : 0 < m) (i j : A) :
    0 < mat σ s m i j := by
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 0
    · subst m; rw [mat_one]; exact h _ _ _
    rw [mat_append,mat_one,Matrix.mul_apply]
    exact sum_pos (fun k _ => mul_pos (ih (by omega) i k) (h _ k j)) univ_nonempty

theorem eventually_positive (s : ℕ) :
    ∀ᶠ m in atTop, ∀ i j, 0 < mat σ s m i j :=
  (eventually_gt_atTop 0).mono fun _ hm => h.mat_pos s hm

theorem nonempty_block (s m : ℕ) (j : A) :
    0 < (block σ s m j).length := by
  by_cases hm : m = 0
  · simp [hm]
  have h0 := h.mat_pos s (Nat.pos_of_ne_zero hm) j j
  rw [mat_entry] at h0
  by_contra! hh
  simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hh)] at h0

end Positive
end Drift
