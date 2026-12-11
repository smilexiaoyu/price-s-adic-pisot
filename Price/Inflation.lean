/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Price.Slab
import Price.Cycles
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Saturation for a sequence of Laurent-equivariant inflations

The edge weights in `Inflation.val` already include the normalization by the
length scale. `height` is measured in the same units. No stationarity is required.
-/

open Filter Topology Finset

namespace Price

variable {G E C : Type*} [AddCommGroup G] [AddCommGroup C]
  [Module (AddMonoidAlgebra ℝ G) C]

/-- Data used to remove a Laurent multiplier. Supports can overestimate
the true supports. The action on functions is written by pullback. -/
structure Inflation (G E C : Type*) [AddCommGroup G] [AddCommGroup C]
    [Module (AddMonoidAlgebra ℝ G) C] where
  val : ℕ → C → E → ℝ
  supp : ℕ → C → Finset E
  off : ∀ n x z, z ∉ supp n x → val n x z = 0
  shift : ℕ → G → E ≃ E
  height : ℕ → E → ℝ
  g : ℕ → G → ℝ
  lim : G → ℝ
  faithful : Function.Injective lim
  conv : ∀ u, Tendsto (fun n => g n u) atTop (𝓝 (lim u))
  drop : ∀ n u z, height n (shift n u z) = height n z - g n u
  bounded : ∀ x, ∃ D : ℝ, ∀ n z, z ∈ supp n x → |height n z| ≤ D
  act : ∀ n (p : AddMonoidAlgebra ℝ G) x z,
    val n (p • x) z = ∑ u ∈ p.coeff.support, p.coeff u * val n x (shift n u z)

namespace Inflation

variable (F : Inflation G E C)

/-- Total variation of a normalized inflated chain. -/
def mass (n : ℕ) (x : C) : ℝ := ∑ z ∈ F.supp n x, |F.val n x z|

private theorem restricted_le (n : ℕ) (x : C) (S : Finset E) (e : E ≃ E) :
    (∑ z ∈ S, |F.val n x (e z)|) ≤ F.mass n x := by
  classical
  rw [← sum_image (f := fun z => |F.val n x z|) e.injective.injOn]
  rw [← sum_filter_of_ne (s := S.image e) (p := fun z => z ∈ F.supp n x) (by
    intro z _ hz
    by_contra hn
    exact hz (by simp [F.off n x z hn]))]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => abs_nonneg _)

private theorem gap (s : Finset G) (q : G) (h : ∀ u ∈ s, F.lim q < F.lim u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ u ∈ s, δ ≤ F.g n u - F.g n q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Eventually.of_forall fun _ _ h' => (notMem_empty _ h').elim⟩
  | @insert u s _ ih =>
    obtain ⟨δ, hδ, h₁⟩ := ih fun v hv => h v (mem_insert_of_mem hv)
    obtain ⟨ε, hε, hu⟩ := exists_between (sub_pos.mpr (h u (mem_insert_self _ _)))
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    filter_upwards [h₁, ((F.conv u).sub (F.conv q)).eventually_const_le hu] with n hn he
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact (min_le_right _ _).trans he
    exact (min_le_left _ _).trans (hn v hv)

/-- A uniform inverse estimate on the image of each fixed chain. -/
theorem remove_factor_bound (p : AddMonoidAlgebra ℝ G) (hp : p ≠ 0) (x : C) :
    ∃ A : ℝ, ∀ᶠ n in atTop, F.mass n x ≤ A * F.mass n (p • x) := by
  classical
  have hne : p.coeff.support.Nonempty := by
    by_contra hn
    have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hp
    have he := AddMonoidAlgebra.sum_coeff_single p
    rw [Finsupp.sum, h0, sum_empty] at he
    exact he.symm
  obtain ⟨q, hq, hmin⟩ := exists_min_image p.coeff.support F.lim hne
  have hq0 := Finsupp.mem_support_iff.mp hq
  let t := p.coeff.support.erase q
  obtain ⟨δ, hδ, hg⟩ := F.gap t q (by
    intro u hu
    obtain ⟨hne', hu'⟩ := mem_erase.mp hu
    exact lt_of_le_of_ne (hmin u hu') (F.faithful.ne (Ne.symm hne')))
  obtain ⟨D, hD⟩ := F.bounded x
  obtain ⟨K, hK⟩ := exists_nat_gt ((D + D) / δ)
  let a : t → ℝ := fun u => p.coeff u / p.coeff q
  refine ⟨cost a K / |p.coeff q|, ?_⟩
  filter_upwards [hg] with n hn
  let e := (F.shift n q).symm
  let U : t → E → E := fun u z => F.shift n u (e z)
  let H : E → ℝ := fun z => (F.height n z + D) / δ
  let P : E → ℝ := fun z => F.val n (p • x) (e z) / p.coeff q
  have hd (u : t) (z : E) : H (U u z) ≤ H z - 1 := by
    have he := F.drop n q (e z)
    rw [show F.shift n q (e z) = z from Equiv.apply_symm_apply _ _] at he
    unfold H U
    rw [F.drop, div_sub_one hδ.ne']
    exact div_le_div_of_nonneg_right (by linarith [hn u u.property]) hδ.le
  have hP (z : E) (_ : z ∈ F.supp n x) :
      P z = F.val n x z + ∑ u : t, a u * F.val n x (U u z) := by
    unfold P
    rw [F.act, ← sum_erase_add _ _ hq, add_div,
      show F.shift n q (e z) = z from Equiv.apply_symm_apply _ _,
      mul_div_cancel_left₀ _ hq0, add_comm]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_attach t]
    apply sum_congr rfl
    intro u _
    unfold a U
    ring
  have hlow (z : E) (hz : z ∈ F.supp n x) : 0 ≤ H z :=
    div_nonneg (by linarith [(abs_le.mp (hD n z hz)).1]) hδ.le
  have hupp (z : E) (hz : z ∈ F.supp n x) : H z < K :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (add_le_add (abs_le.mp (hD n z hz)).2 le_rfl) hδ.le) hK
  have hc : 0 ≤ cost a K := by
    clear hlow hupp hK
    induction K with
    | zero => exact le_rfl
    | succ k ih =>
      rw [cost]
      exact add_nonneg zero_le_one
        (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) ih)
  calc
    _ ≤ cost a K * ∑ z ∈ F.supp n x, |P z| :=
      slab_bound _ _ _ H (F.off n x) a U
        (fun i => (F.shift n i).injective.comp e.injective) hd hP hlow K hupp
    _ = cost a K * ((∑ z ∈ F.supp n x, |F.val n (p • x) (e z)|) / |p.coeff q|) := by
      simp only [P, abs_mul, abs_inv, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ cost a K * (F.mass n (p • x) / |p.coeff q|) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (F.restricted_le _ _ _ _) (abs_nonneg _)) hc
    _ = _ := by rw [← mul_div_assoc, div_mul_eq_mul_div]

/-- Vanishing normalized variation is saturated over the Laurent ring. -/
theorem remove_factor (p : AddMonoidAlgebra ℝ G) (hp : p ≠ 0) (x : C)
    (hs : Tendsto (fun n => F.mass n (p • x)) atTop (𝓝 0)) :
    Tendsto (fun n => F.mass n x) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := F.remove_factor_bound p hp x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => A * F.mass n (p • x)) atTop (𝓝 0) by simpa using hs.const_mul A)
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => abs_nonneg _) hA

end Inflation
end Price
