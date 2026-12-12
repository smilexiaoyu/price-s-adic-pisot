import Higher.Base
import Higher.Transport
open Matrix Filter Finset CommonMatrix
open PaperLib.Pisot.Native hiding block incidence
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d]

open List

variable {σ : Sadic.Seq d} {q : ℝ} {K : ℕ} {f : ℕ → Vec d}

omit [AlphabetSize d] in
theorem normed.le_one {v : Vec d} (h : normed v) (i : Fin d) : v i ≤ 1 :=
  (single_le_sum (fun k _ => h.1 k) (mem_univ i)).trans_eq h.2

theorem pi_step {v : Vec d} (h : normed v) (i j : Letter) :
    |piVec v (step j) i| ≤ 1 := by
  have e : ∑ a, ((step j a) : ℝ) = 1 := by
    simp [step,Pi.single_apply]
  rw [piVec,e,one_mul,step,Pi.single_apply]
  have h1 := h.le_one i
  have h0 := h.1 i
  split <;> simp only [Int.cast_one,Int.cast_zero] <;> exact abs_le.mpr (by constructor <;> linarith)

theorem col (d : Bounds σ K q) (t : Track σ f) (s n : ℕ) (i j : Letter) :
    |project (f s) (block σ s n j) i| ≤ q^n := by
  have e : mat σ s n *ᵥ step j = counts (block σ s n j) := by
    rw [step,Matrix.mulVec_single_one]
    rfl
  rw [← piVec_counts,← e]
  have h := decay_raw (s := s) (m := n) d.hq d.ratio f t.norm t.link (step j) i
  simpa [step,Pi.single_apply,apply_ite abs] using h

private theorem inflated_bound (σ : Sadic.Seq d) (s n : ℕ) (v : Vec d)
    (i : Letter) (u : List Letter) {R : ℝ} (hb : ∀ i j, |project v (block σ s n j) i| ≤ R) :
    |project v (u.flatMap (block σ s n)) i| ≤ u.length * R := by
  induction u with
  | nil => simp [project, num, counts]
  | cons a u ih =>
    rw [flatMap_cons, project_append, Pi.add_apply, length_cons, Nat.cast_succ, add_mul, one_mul]
    apply (abs_add_le _ _).trans
    rw [add_comm ((u.length : ℝ) * _)]
    exact add_le_add (hb _ _) ih

def D (K : ℕ) (q : ℝ) := (2*(K:ℝ)+1) * ∑' n : ℕ, q^n

theorem discrepancy (d : Bounds σ K q) (t : Track σ f) (s : ℕ) :
    Discrepancy σ s (f s) (D K q) := by
  let E : ℕ → ℝ := fun n => q^n
  have hE (n) : 0 ≤ E n := pow_nonneg d.hq _
  have hS : Summable E := summable_geometric_of_lt_one d.hq d.small
  let C := 2 * (K : ℝ) + 1
  let v := f s
  have hB (n) : ∀ i j, |project v (block σ s n j) i| ≤ E n := col d t s n
  intro u hu i
  obtain ⟨m,j,hj⟩ := hu
  have step (m n : ℕ) (j : Letter) (u : List Letter) (hu : u <:+: block σ (s+n) m j) :
      |project v (u.flatMap (block σ s n)) i| ≤ C * ∑ r ∈ range (m+1), E (n+r) := by
    induction m generalizing n j u with
    | zero =>
      have hl : u.length ≤ 1 := by simpa using hu.length_le
      have hC : (u.length : ℝ) ≤ C := by
        dsimp [C]
        have : (u.length : ℝ) ≤ 1 := by exact_mod_cast hl
        linarith [Nat.cast_nonneg (α := ℝ) K]
      simpa using (inflated_bound σ s n v i u (hB n)).trans (mul_le_mul_of_nonneg_right hC (hE n))
    | succ m ih =>
      have hflat : block σ (s+n) (m+1) j =
          (block σ (s+(n+1)) m j).flatMap (σ (s+n)) := by
        rw [Nat.add_comm m 1, block_append, Nat.add_assoc]
        congr 1
        funext a
        simp [block]
      rw [hflat] at hu
      obtain ⟨p,w,q,hv,hp,hq,rfl⟩ := split_factor (σ (s+n)) (fun a => d.cap (s+n) a) hu
      have hmid := ih (n+1) j w hv
      have hcompose : (w.flatMap (σ (s+n))).flatMap (block σ s n) =
          w.flatMap (block σ s (n+1)) := by rw [flatMap_assoc]; rfl
      rw [flatMap_append, flatMap_append, hcompose, project_append, project_append,
        Pi.add_apply, Pi.add_apply]
      have h₁ := inflated_bound σ s n v i p (hB n)
      have h₂ := inflated_bound σ s n v i q (hB n)
      have hp' : (p.length : ℝ) * E n ≤ (K : ℝ) * E n := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (hE n)
      have hq' : (q.length : ℝ) * E n ≤ (K : ℝ) * E n := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (hE n)
      rw [Finset.sum_range_succ', Nat.add_zero, mul_add]
      simp only [Nat.add_succ, ← Nat.succ_add] at *
      apply (abs_add_le _ _).trans
      apply (add_le_add (abs_add_le (project v (p.flatMap (block σ s n)) i)
        (project v (w.flatMap (block σ s (n+1))) i)) le_rfl).trans
      dsimp [C] at *
      linarith [h₁.trans hp', h₂.trans hq', hE n]
  have h := step m 0 j u (by simpa using hj)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∑ r ∈ range (m+1), E r ≤ ∑' n, E n := by
    exact hS.sum_le_tsum _ (fun k _ => hE k)
  simp only [Nat.zero_add] at h
  simpa [project, block, v, C, D, E] using h.trans (mul_le_mul_of_nonneg_left hb hC)

end Sadic




