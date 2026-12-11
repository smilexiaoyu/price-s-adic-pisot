/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First moments of cycles and bounded endpoint data -/

open Filter Topology Finset

namespace Price

variable {E V : Type*} [Fintype E]

/-- A finite weighted edge list is closed if its boundary annihilates all tests. -/
def Closed (s t : E → V) (c : E → ℝ) : Prop :=
  ∀ F : V → ℝ, ∑ e, c e * (F (t e) - F (s e)) = 0

/-- Apply the boundary condition to a product. In the lattice application,
A is a coordinate, L is the limiting height, and the mixed increment
vanishes after summation because each edge type has total weight zero. -/
theorem moment_identity {s t : E → V} {c : E → ℝ} (hc : Closed s t c)
    (L A : V → ℝ) (hm : ∑ e, c e * ((L (t e) - L (s e)) * (A (t e) - A (s e))) = 0) :
    (∑ e, c e * (L (s e) * (A (t e) - A (s e)))) =
    - ∑ e, c e * ((L (t e) - L (s e)) * A (s e)) := by
  have h := hc (fun v => L v * A v)
  have he : (∑ e, c e * (L (t e) * A (t e) - L (s e) * A (s e))) =
      (∑ e, c e * (L (s e) * (A (t e) - A (s e)))) +
      (∑ e, c e * ((L (t e) - L (s e)) * A (s e))) +
      (∑ e, c e * ((L (t e) - L (s e)) * (A (t e) - A (s e)))) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h, hm, add_zero] at he
  exact eq_neg_of_add_eq_zero_left he.symm

/-- In particular the moment vector is annihilated by the height row. -/
theorem moment_height_zero {s t : E → V} {c : E → ℝ} (hc : Closed s t c)
    (L : V → ℝ) (hm : ∑ e, c e * ((L (t e) - L (s e)) * (L (t e) - L (s e))) = 0) :
    (∑ e, c e * (L (s e) * (L (t e) - L (s e)))) = 0 := by
  have h := moment_identity hc L L hm
  have he : (∑ e, c e * ((L (t e) - L (s e)) * L (s e))) =
      (∑ e, c e * (L (s e) * (L (t e) - L (s e)))) :=
    sum_congr rfl fun _ _ => by ring
  rw [he] at h
  linarith

/-- Distinct limiting scalar averages force a nonzero difference between
two samples with the same endpoint pattern. The patterns can vary with n. -/
theorem equal_endpoint_separation {J P : Type*} [Fintype J] [Fintype P]
    (hcard : Fintype.card P < Fintype.card J)
    (label : ℕ → J → P) (v : ℕ → J → ℝ) (lim : J → ℝ)
    (hlim : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (lim i)))
    (hinj : Function.Injective lim) :
    ∀ᶠ n in atTop, ∃ i j, label n i = label n j ∧ v n i ≠ v n j := by
  classical
  have hd (i j : J) : ∀ᶠ n in atTop, i ≠ j → v n i ≠ v n j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hn := hinj.ne hij
    have ht := (hlim i).sub (hlim j)
    have he := ht.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hn))
    exact he.mono fun n h _ => sub_ne_zero.mp h
  have ha : ∀ᶠ n in atTop, ∀ i j, i ≠ j → v n i ≠ v n j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hd i j
  filter_upwards [ha] with n hn
  by_contra! h
  have hi : Function.Injective (label n) := by
    intro i j hij
    by_contra hne
    exact hn i j hne (h i j hij)
  exact (not_le.mpr hcard) (Fintype.card_le_of_injective _ hi)

end Price
