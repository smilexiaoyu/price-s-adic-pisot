import Higher.Base
import Higher.Pisot
open Matrix Filter Finset CommonMatrix
open PaperLib.Pisot.Native hiding block incidence
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d] [Nat.AtLeastTwo AlphabetSize.card]

open Nonunit (powerRule pushPower)
variable {σ : Sadic.Seq d} {K : ℕ} {q : ℝ}

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem Bounds.good (d : Bounds σ K q) (s : ℕ) :
    Good (incidence (σ s)) := by
  refine ⟨d.pos s,d.nz s,fun j => ?_⟩
  have hc : 0 < ∑ i, (incidence (σ s) i j : ℝ) :=
    sum_pos (fun i _ => by exact_mod_cast (d.pos s i j)) univ_nonempty
  have h := (d.ratio s j).trans_lt (mul_lt_of_lt_one_left hc d.small)
  exact_mod_cast h

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem Bounds.good_block (d : Bounds σ K q) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    Good (mat σ s m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      rw [mat_one]
      exact d.good s
    rw [mat_append,mat_one]
    exact (ih (by omega)).mul (d.good _)

/-- Every nonempty actual block can be used as a stationary substitution.
Its Perron lengths are only used inside this lemma and its premise. -/
theorem periodic (σ : Sadic.Seq d) (s m : ℕ) (hg : Good (mat σ s m))
    (i j : Letter) (z : Population)
    (ho : ∀ (ℓ : Letter → ℝ) (β : ℝ), (∀ a, 0 < ℓ a) → 0 < β →
      (∀ x, physicalHeight ℓ (mat σ s m *ᵥ x) = β * physicalHeight ℓ x) →
      PositiveParentOverlap ℓ i j z) :
    ∃ k, Hit (powerRule (B σ s m) k) i j z := by
  let G : Family Letter Unit := ⟨fun _ => B σ s m,mat σ s m,fun _ => rfl⟩
  have ok : Nonunit.DataOK G := ⟨by simpa using (Nat.AtLeastTwo.prop (n := AlphabetSize.card)),hg.primitive,hg.nz,hg.pisot (Nat.AtLeastTwo.prop (n := d))⟩
  obtain ⟨e⟩ := ok.model
  have hp : IsPrimitive (B σ s m) := by
    rw [IsPrimitive,incB]
    exact hg.primitive
  have he : Nonunit.B G (fun _ => ()) 0 1 = B σ s m := by
    funext a
    simp [Nonunit.B,block,G,Family.directive]
  have hi : IsIrreduciblePisot (B σ s m) e.β := by
    have h := Nonunit.pisot_power ok e.hb e.root (fun _ => ()) 0 one_pos
    simpa only [he,pow_one] using h
  have hl : IsPerronLength (B σ s m) e.β e.ℓ := by
    have h := e.lens (fun _ => ()) 0 1
    simpa only [he,pow_one] using h
  obtain ⟨k,⟨v,a⟩,hp,hq⟩ := exists_common_descendant_of_overlap _ _ _ hp hi hl i j z
    (ho e.ℓ e.β e.pos e.bpos e.push)
  obtain ⟨x,r,hx,he⟩ := (mem_occurrences_iff ..).mp hp
  obtain ⟨y,t,hy,hf⟩ := (mem_occurrences_iff ..).mp hq
  rw [zero_add] at he
  exact ⟨k,x,y,a,r,t,hx,hy,by rw [pushPower]; exact he.symm.trans hf⟩

end Sadic



