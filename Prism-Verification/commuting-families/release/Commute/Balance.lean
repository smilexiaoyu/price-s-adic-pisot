import Commute.Decay

/-! A factor of a level word has at most two incomplete substituted words per
level. Summing their projected errors gives a single discrepancy constant for
all directives, all levels and all legal factors. -/

open Matrix Finset List Filter Topology
open Price Price.Directive
open CommonMatrix
namespace Twin

variable {A J : Type*} [Fintype A] [DecidableEq A] {F : Bank A J}

theorem Bank.project_block (F : Bank A J) (w : F.Path) (s n : ℕ) (f : A → ℝ) (i j : A) :
    project f (block (F.directive w) s n j) i = err f (F.T w s n) i j := by
  have he := sum_counts (block (F.directive w) s n j)
  have hl : (∑ k, ((F.T w s n) k j : ℝ)) = ((block (F.directive w) s n j).length : ℝ) := by
    exact_mod_cast he
  simp only [project, err, Matrix.of_apply, hl]
  rfl

private theorem inflated_bound (F : Bank A J) (w : F.Path) (s n : ℕ) (f : A → ℝ)
    (i : A) (u : List A) {R : ℝ} (hb : mass f (F.T w s n) ≤ R) :
    |project f (u.flatMap (block (F.directive w) s n)) i| ≤
      u.length * R := by
  induction u with
  | nil => simp [project, num, counts]
  | cons a u ih =>
    rw [flatMap_cons, project_append, Pi.add_apply, length_cons, Nat.cast_succ, add_mul, one_mul]
    apply (abs_add_le _ _).trans
    rw [add_comm ((u.length : ℝ) * _)]
    apply add_le_add _ ih
    rw [F.project_block]
    exact (err_le ..).trans hb

theorem Bank.uniform_discrepancy_of_summable [Fintype J]
    (F : Bank A J) {f : A → ℝ}
    {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) (hS : Summable E)
    (hB : ∀ w s n, mass f (F.T w s n) ≤ E n) :
    ∃ D : ℝ, ∀ w : F.Path, ∀ s, Discrepancy (F.directive w) s f D := by
  classical
  obtain ⟨K, hK⟩ := F.length_bound
  let C := 2 * (K : ℝ) + 1
  refine ⟨C * ∑' n, E n, fun w s u hu i => ?_⟩
  obtain ⟨m, j, hj⟩ := hu
  let σ := F.directive w
  have step (m n : ℕ) (j : A) (u : List A) (hu : u <:+: block σ (s+n) m j) :
      |project f (u.flatMap (block σ s n)) i| ≤ C * ∑ r ∈ range (m+1), E (n+r) := by
    induction m generalizing n j u with
    | zero =>
      have hl : u.length ≤ 1 := by simpa using hu.length_le
      have hC : (u.length : ℝ) ≤ C := by
        dsimp [C]
        have : (u.length : ℝ) ≤ 1 := by exact_mod_cast hl
        linarith [Nat.cast_nonneg (α := ℝ) K]
      simpa using (inflated_bound F w s n f i u (hB w s n)).trans (mul_le_mul_of_nonneg_right hC (hE n))
    | succ m ih =>
      have hflat : block σ (s+n) (m+1) j =
          (block σ (s+(n+1)) m j).flatMap (σ (s+n)) := by
        rw [Nat.add_comm m 1, block_append, Nat.add_assoc]
        congr 1
        funext a
        simp [block]
      rw [hflat] at hu
      obtain ⟨p,v,q,hv,hp,hq,rfl⟩ := split_factor (σ (s+n)) (fun a => hK (w (s+n)) a) hu
      have hmid := ih (n+1) j v hv
      have hcompose : (v.flatMap (σ (s+n))).flatMap (block σ s n) =
          v.flatMap (block σ s (n+1)) := by rw [flatMap_assoc]; rfl
      rw [flatMap_append, flatMap_append, hcompose, project_append, project_append,
        Pi.add_apply, Pi.add_apply]
      have h₁ := inflated_bound F w s n f i p (hB w s n)
      have h₂ := inflated_bound F w s n f i q (hB w s n)
      have hp' : (p.length : ℝ) * E n ≤ (K : ℝ) * E n := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (hE n)
      have hq' : (q.length : ℝ) * E n ≤ (K : ℝ) * E n := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (hE n)
      rw [Finset.sum_range_succ', Nat.add_zero, mul_add]
      simp only [Nat.add_succ, ← Nat.succ_add] at *
      apply (abs_add_le _ _).trans
      apply (add_le_add (abs_add_le (project f (p.flatMap (block σ s n)) i)
        (project f (v.flatMap (block σ s (n+1))) i)) le_rfl).trans
      dsimp [C] at *
      linarith [h₁.trans hp', h₂.trans hq', hE n]
  have h := step m 0 j u (by simpa using hj)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∑ r ∈ range (m+1), E r ≤ ∑' n, E n := by
    exact hS.sum_le_tsum _ (fun k _ => hE k)
  simp only [Nat.zero_add] at h
  simpa [project, block] using h.trans (mul_le_mul_of_nonneg_left hb hC)

end Twin
