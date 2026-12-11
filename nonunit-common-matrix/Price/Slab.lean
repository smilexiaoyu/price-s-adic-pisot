/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-! # Uniform inversion of a finite convolution on a slab

The ambient edge type can be infinite. Shifts must be injective and,
after the leading term has been normalized, lower the height by one or more.
-/

open Finset Filter Topology

namespace Price

variable {E I : Type*} [Fintype I]

/-- The constant for a slab of width k in units of the smallest height drop. -/
def cost (a : I → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 + (∑ i, |a i|) * cost a k

private theorem pull_sum (S : Finset E) (b h : E → ℝ) (hb : ∀ x, x ∉ S → b x = 0)
    (u : E → E) (hu : Function.Injective u) (hd : ∀ x, h (u x) ≤ h x - 1)
    (k : ℕ) :
    (∑ x ∈ S with h x < ↑(k + 1 : ℕ), |b (u x)|) ≤
      ∑ x ∈ S with h x < (k : ℝ), |b x| := by
  classical
  let T := (S.filter fun x => h x < ↑(k + 1 : ℕ)).image u
  rw [← Finset.sum_image (f := fun x => |b x|) hu.injOn]
  change (∑ x ∈ T, |b x|) ≤ _
  rw [← Finset.sum_filter_of_ne (s := T) (p := fun x => x ∈ S) (by
    intro x _ hx
    by_contra hx'
    exact hx (by simp [hb x hx']))]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => abs_nonneg _)
  intro x hx
  obtain ⟨hxT, hxS⟩ := mem_filter.mp hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hxT
  have hy' := (mem_filter.mp hy).2
  rw [Nat.cast_add, Nat.cast_one] at hy'
  exact mem_filter.mpr ⟨hxS, by linarith [hd y]⟩

/-- A finite convolution estimate, with no factor depending on the number of edges. -/
theorem slab_bound (S : Finset E) (b p h : E → ℝ) (hb : ∀ x, x ∉ S → b x = 0)
    (a : I → ℝ) (u : I → E → E) (hu : ∀ i, Function.Injective (u i))
    (hd : ∀ i x, h (u i x) ≤ h x - 1)
    (hp : ∀ x ∈ S, p x = b x + ∑ i, a i * b (u i x))
    (lo : ∀ x ∈ S, 0 ≤ h x) (K : ℕ) (hi : ∀ x ∈ S, h x < (K : ℝ)) :
    (∑ x ∈ S, |b x|) ≤ cost a K * ∑ x ∈ S, |p x| := by
  let P := ∑ x ∈ S, |p x|
  have hrec (k : ℕ) :
      (∑ x ∈ S with h x < (k : ℝ), |b x|) ≤ cost a k * P := by
    induction k with
    | zero =>
      have he : (S.filter fun x => h x < ((0 : ℕ) : ℝ)) = ∅ := by
        ext x
        simp only [mem_filter, Nat.cast_zero, notMem_empty, iff_false]
        exact fun hx => (not_lt_of_ge (lo x hx.1)) hx.2
      rw [he]
      simp [cost]
    | succ k ih =>
      let T := S.filter fun x => h x < ↑(k + 1 : ℕ)
      have ht : T ⊆ S := filter_subset _ _
      have pt (x : E) (hx : x ∈ T) :
          |b x| ≤ |p x| + ∑ i, |a i| * |b (u i x)| := by
        calc
          _ = |p x - ∑ i, a i * b (u i x)| := by rw [hp x (ht hx), add_sub_cancel_right]
          _ ≤ |p x| + |∑ i, a i * b (u i x)| := abs_sub _ _
          _ ≤ _ := by
            apply add_le_add le_rfl
            simpa only [Real.norm_eq_abs, abs_mul] using
              norm_sum_le Finset.univ (fun i => a i * b (u i x))
      calc
        _ ≤ ∑ x ∈ T, (|p x| + ∑ i, |a i| * |b (u i x)|) := sum_le_sum pt
        _ = (∑ x ∈ T, |p x|) + ∑ i, |a i| * ∑ x ∈ T, |b (u i x)| := by
          rw [sum_add_distrib, Finset.sum_comm (s := T)]
          simp only [mul_sum]
        _ ≤ P + ∑ i, |a i| * (cost a k * P) := by
          apply add_le_add (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => abs_nonneg _))
          exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((pull_sum S b h hb _ (hu i) (hd i) k).trans ih) (abs_nonneg _)
        _ = cost a (k + 1) * P := by rw [cost, add_mul, one_mul, mul_assoc, sum_mul]
  simpa only [Finset.sum_filter_of_ne (fun x hx _ => hi x hx)] using hrec K

/-- The uniform bound survives passage to normalized asymptotics. -/
theorem slab_decay (S : ℕ → Finset E) (b p h : ℕ → E → ℝ)
    (hb : ∀ n x, x ∉ S n → b n x = 0)
    (a : I → ℝ) (u : ℕ → I → E → E) (hu : ∀ n i, Function.Injective (u n i))
    (hd : ∀ n i x, h n (u n i x) ≤ h n x - 1)
    (hp : ∀ n x, x ∈ S n → p n x = b n x + ∑ i, a i * b n (u n i x))
    (lo : ∀ n x, x ∈ S n → 0 ≤ h n x) (K : ℕ) (hi : ∀ n x, x ∈ S n → h n x < (K : ℝ))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hs : Tendsto (fun n => (∑ x ∈ S n, |p n x|) / L n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ x ∈ S n, |b n x|) / L n) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (hL n).le)
    (g := fun n => cost a K * ((∑ x ∈ S n, |p n x|) / L n))
  · intro n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (slab_bound _ _ _ _ (hb n) a (u n) (hu n)
      (hd n) (hp n) (lo n) K (hi n)) (hL n).le
  · simpa using hs.const_mul (cost a K)

end Price
