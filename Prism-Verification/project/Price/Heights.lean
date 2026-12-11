/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Faithfulness of a limiting normalized height on nested cuts

Apply the argument to the column M_n v for each fixed nonzero lattice vector v.
The unsigned weights are the entries of the row h N for M_n = N M_b.
-/

open Filter Finset Topology

namespace Price

variable {ι : Type*}

private theorem int_one {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast (show (1 : ℤ) ≤ |z| from Int.add_one_le_iff.mpr (abs_pos.mpr hz))

/-- Lattice discreteness upgrades line contraction to a uniform sign at a cut. -/
theorem signed_cut (v : ι → ℤ) (t : ℤ) (f : ι → ℝ) (hf : ∀ i, 0 < f i)
    (hv : ∃ i, v i ≠ 0)
    (hs : ∀ i, |(v i : ℝ) - f i * (t : ℝ)| < min 1 (f i)) :
    ∃ s : ℝ, ∀ i, 1 ≤ s * (v i : ℝ) := by
  have ht : t ≠ 0 := by
    intro he
    obtain ⟨i, hi⟩ := hv
    have h := (lt_min_iff.mp (hs i)).1
    rw [he, Int.cast_zero, mul_zero, sub_zero] at h
    exact (not_lt_of_ge (int_one hi)) h
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · refine ⟨-1, fun i => ?_⟩
    have h1 : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
    have h2 := (abs_lt.mp (lt_min_iff.mp (hs i)).2).2
    have hi : (v i : ℝ) < 0 := by linarith [mul_le_mul_of_nonneg_left h1 (hf i).le]
    have h := int_one (show v i ≠ 0 by intro he; simp [he] at hi)
    rwa [abs_of_neg hi, ← neg_one_mul] at h
  · refine ⟨1, fun i => ?_⟩
    have h1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have h2 := (abs_lt.mp (lt_min_iff.mp (hs i)).2).1
    have hi : 0 < (v i : ℝ) := by linarith [mul_le_mul_of_nonneg_left h1 (hf i).le]
    have h := int_one (show v i ≠ 0 by intro he; simp [he] at hi)
    rwa [one_mul, ← abs_of_pos hi]

/-- Nonzero lattice vectors retain nonzero limiting normalized height.
The last hypothesis expresses the nonnegative suffix factorization for
each fixed cut b, with an upper bound on the length at b. -/
theorem normalized_height_ne_zero [Fintype ι] (v : ℕ → ι → ℤ) (t : ℕ → ℤ)
    (L : ℕ → ℝ) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i, 0 < f i) (hv : ∀ n, ∃ i, v n i ≠ 0) (hL : ∀ n, 0 < L n)
    (hc : ∀ i, Tendsto (fun n => (v n i : ℝ) - f i * (t n : ℝ)) atTop (𝓝 0))
    (hr : Tendsto (fun n => (t n : ℝ) / L n) atTop (𝓝 r))
    (suffix : ∀ b, ∃ D : ℝ, ∀ᶠ n in atTop, ∃ a : ι → ℝ,
      (∀ i, 0 ≤ a i) ∧ (t n : ℝ) = ∑ i, a i * (v b i : ℝ) ∧ L n ≤ D * ∑ i, a i) :
    r ≠ 0 := by
  have he : ∀ᶠ n in atTop, ∀ i, |(v n i : ℝ) - f i * (t n : ℝ)| < min 1 (f i) := by
    apply eventually_all.mpr
    intro i
    have h := (hc i).abs
    rw [abs_zero] at h
    exact h.eventually_lt_const (lt_min one_pos (hf i))
  obtain ⟨b, hb⟩ := he.exists
  obtain ⟨s, hs⟩ := signed_cut _ _ _ hf (hv b) hb
  obtain ⟨D, hD⟩ := suffix b
  have ha : ∀ᶠ n in atTop, 1 ≤ D * (s * ((t n : ℝ) / L n)) := by
    filter_upwards [hD] with n hn
    obtain ⟨a, ha, ht, hD'⟩ := hn
    have hpos : 0 < D := by
      by_contra! h
      exact (not_lt_of_ge (hD'.trans (mul_nonpos_of_nonpos_of_nonneg h
        (sum_nonneg fun i _ => ha i)))) (hL n)
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (hL n), one_mul, ht]
    refine hD'.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (ha i) (hs i)
  have hl := ge_of_tendsto ((hr.const_mul s).const_mul D) ha
  intro hzero
  simp [hzero] at hl
  exact (not_le.mpr zero_lt_one) hl

end Price
