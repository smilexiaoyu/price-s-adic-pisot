import Powers.Levels

/-! A factor of a level word has at most two incomplete substituted words per
level. Summing their projected errors gives a single discrepancy constant for
all directives, all levels and all legal factors. -/

open Matrix Finset List Filter Topology
open Price Price.Directive
open CommonMatrix
namespace Powers

variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Bank A I}

theorem Bank.project_block (F : Bank A I) (w : ℕ → I) (s n : ℕ) (f : A → ℝ) (i j : A) :
    project f (block (F.directive w) s n j) i = columnError F.matrix f (F.E w s n) i j := by
  have he := sum_counts (block (F.directive w) s n j)
  have hl : (∑ k, ((F.matrix ^ F.E w s n) k j : ℝ)) = ((block (F.directive w) s n j).length : ℝ) := by
    rw [← F.mat_eq_pow w s n]
    exact_mod_cast he
  simp only [project, columnError, hl]
  rw [← F.mat_eq_pow w s n]
  rfl

private noncomputable def envelope (M : Matrix A A ℤ) (f : A → ℝ) (n : ℕ) :=
  ∑ i, ∑ j, |columnError M f n i j|

private theorem envelope_nonneg (M : Matrix A A ℤ) (f : A → ℝ) (n : ℕ) :
    0 ≤ envelope M f n := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

private theorem inflated_bound (F : Bank A I) (w : ℕ → I) (s n : ℕ) (f : A → ℝ)
    (i : A) (u : List A) :
    |project f (u.flatMap (block (F.directive w) s n)) i| ≤
      u.length * envelope F.matrix f (F.E w s n) := by
  induction u with
  | nil => simp [project, num, counts]
  | cons a u ih =>
    rw [flatMap_cons, project_append, Pi.add_apply, length_cons, Nat.cast_succ, add_mul, one_mul]
    apply (abs_add_le _ _).trans
    rw [add_comm ((u.length : ℝ) * _)]
    apply add_le_add _ ih
    rw [F.project_block]
    exact (single_le_sum (fun j _ => abs_nonneg (columnError F.matrix f (F.E w s n) i j)) (mem_univ a)).trans
      (single_le_sum (fun k _ => sum_nonneg (fun j _ => abs_nonneg (columnError F.matrix f (F.E w s n) k j)))
        (mem_univ i))

theorem Bank.uniform_discrepancy_of_summable
    (F : Bank A I) {f : A → ℝ}
    (hs : ∀ i j, Summable fun n => |columnError F.matrix f n i j|) :
    ∃ D : ℝ, ∀ w : ℕ → I, ∀ s, Discrepancy (F.directive w) s f D := by
  classical
  obtain ⟨K, hK⟩ := F.length_bound
  let C := 2 * (K : ℝ) + 1
  let E := envelope F.matrix f
  have hE (n : ℕ) : 0 ≤ E n := envelope_nonneg _ _ _
  have hS : Summable E := summable_sum fun i _ => summable_sum fun j _ => hs i j
  refine ⟨C * ∑' n, E n, fun w s u hu i => ?_⟩
  obtain ⟨m, j, hj⟩ := hu
  let σ := F.directive w
  have step (m n : ℕ) (j : A) (u : List A) (hu : u <:+: block σ (s+n) m j) :
      |project f (u.flatMap (block σ s n)) i| ≤ C * ∑ r ∈ range (m+1), E (F.E w s (n+r)) := by
    induction m generalizing n j u with
    | zero =>
      have hl : u.length ≤ 1 := by simpa using hu.length_le
      have hC : (u.length : ℝ) ≤ C := by
        dsimp [C]
        have : (u.length : ℝ) ≤ 1 := by exact_mod_cast hl
        linarith [Nat.cast_nonneg (α := ℝ) K]
      simpa using (inflated_bound F w s n f i u).trans (mul_le_mul_of_nonneg_right hC (hE (F.E w s n)))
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
      have h₁ := inflated_bound F w s n f i p
      have h₂ := inflated_bound F w s n f i q
      have hp' : (p.length : ℝ) * E (F.E w s n) ≤ (K : ℝ) * E (F.E w s n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (hE (F.E w s n))
      have hq' : (q.length : ℝ) * E (F.E w s n) ≤ (K : ℝ) * E (F.E w s n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (hE (F.E w s n))
      rw [Finset.sum_range_succ', Nat.add_zero, mul_add]
      simp only [Nat.add_succ, ← Nat.succ_add] at *
      apply (abs_add_le _ _).trans
      apply (add_le_add (abs_add_le (project f (p.flatMap (block σ s n)) i)
        (project f (v.flatMap (block σ s (n+1))) i)) le_rfl).trans
      dsimp [C] at *
      linarith [h₁.trans hp', h₂.trans hq', hE (F.E w s n)]
  have h := step m 0 j u (by simpa using hj)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∑ r ∈ range (m+1), E (F.E w s r) ≤ ∑' n, E n := by
    rw [← Finset.sum_image (F.mono w s).injective.injOn]
    exact hS.sum_le_tsum _ (fun k _ => hE k)
  simp only [Nat.zero_add] at h
  simpa [project, block] using h.trans (mul_le_mul_of_nonneg_left hb hC)

end Powers
