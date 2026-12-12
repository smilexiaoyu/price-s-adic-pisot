import Powers.Balance
import Nonunit.Uniform

/-! Transfer matrix facts at the elapsed exponent. Words and their cuts always
come from the prescribed substitutions. -/

open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open Nonunit (Hit Meet pop_eq)
open scoped Topology
noncomputable section
namespace Powers

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Bank Letter I}

abbrev B (F : Bank Letter I) (w : ℕ → I) (s m : ℕ) : Substitution :=
  Price.Directive.block (F.directive w) s m

theorem incB (F : Bank Letter I) (w : ℕ → I) (s m : ℕ) :
    incidence (B F w s m) = F.matrix ^ F.E w s m := by
  rw [← F.mat_eq_pow w s m]
  ext i j
  exact congrFun (pop_eq _) i

structure Frame (F : Bank Letter I) where
  ok : Good F
  data : Nonunit.Model F.core
  disc : ∀ w s, Price.Directive.Discrepancy (F.directive w) s data.f data.D

theorem Good.frame (h : Good F) : Nonempty (Frame F) := by
  obtain ⟨d⟩ := h.base.model
  obtain ⟨D,hD⟩ := F.uniform_discrepancy_of_summable d.sums
  let e : Nonunit.Model F.core := {d with
    D := max d.D D
    hd := d.hd.trans (le_max_left ..)
    disc := fun w s u hu i => (d.disc w s u hu i).trans (le_max_left ..) }
  exact ⟨h,e,fun w s u hu i => (hD w s u hu i).trans (le_max_right ..)⟩

theorem hit_block (F : Bank Letter I) (w : ℕ → I) (s m k : ℕ)
    (i j : Letter) (z : Population) :
    Hit (B F w s (m+k)) i j z ↔
    Meet ((B F w (s+m) k i).flatMap (B F w s m))
      ((B F w (s+m) k j).flatMap (B F w s m))
      (pushPopulation (B F w s m) (pushPopulation (B F w (s+m) k) z)) := by
  have he : pushPopulation (B F w s (m+k)) z =
      pushPopulation (B F w s m) (pushPopulation (B F w (s+m) k) z) := by
    change incidence _ *ᵥ z = incidence _ *ᵥ (incidence _ *ᵥ z)
    rw [incB,incB,incB,F.add,pow_add,mulVec_mulVec]
  unfold Hit
  rw [he]
  simp only [B, Price.Directive.block_append]

namespace Frame
variable (d : Frame F)


include d in
theorem primB (w : ℕ → I) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    IsPrimitive (B F w s m) := by
  have h := Nonunit.primB d.data.ok (fun _ => ()) 0 (hm.trans_le (F.lower w s m))
  simpa only [IsPrimitive,Nonunit.incB,incB,Bank.matrix] using h

theorem pisotB (w : ℕ → I) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    IsIrreduciblePisot (B F w s m) (d.data.β ^ F.E w s m) := by
  have h := Nonunit.pisot_power d.data.ok d.data.hb d.data.root (fun _ => ()) 0
    (hm.trans_le (F.lower w s m))
  simpa only [IsIrreduciblePisot,rationalCharpoly,Nonunit.incB,incB,Bank.matrix] using h

theorem lens (w : ℕ → I) (s m : ℕ) :
    IsPerronLength (B F w s m) (d.data.β ^ F.E w s m) d.data.ℓ := by
  simpa only [IsPerronLength,Nonunit.incB,incB,Bank.matrix] using
    d.data.lens (fun _ => ()) 0 (F.E w s m)

theorem size (w : ℕ → I) (s m : ℕ) (i : Letter) :
    d.data.H (population (B F w s m i)) = d.data.β ^ F.E w s m * d.data.ℓ i := by
  rw [Nonunit.Model.H, physicalHeight_eq_int_dot]
  exact (d.lens w s m).2 i

theorem hit_positive (w : ℕ → I) (s m : ℕ) {i j : Letter} {z : Population}
    (h : Hit (B F w s m) i j z) : PositiveParentOverlap d.data.ℓ i j z := by
  obtain ⟨x,y,a,r,t,hx,hy,he⟩ := h
  apply d.data.parent _ (pow_pos d.data.bpos (F.E w s m)) (d.lens w s m) hx hy
  rw [← he,sub_self]
  exact ⟨0,d.data.ℓ a,d.data.pos a,le_rfl,le_rfl,by simp,by simp⟩

open Price.Directive

theorem proj_bound {w : ℕ → I} {s : ℕ} {u : Word}
    (hu : u ∈ language (F.directive w) s) (i : Letter) :
    |piVec d.data.f (population u) i| ≤ d.data.D := by
  rw [pop_eq,piVec_counts]
  exact d.disc w s u hu i

theorem error {w : ℕ → I} {s : ℕ} {u : Word}
    (hu : u ∈ language (F.directive w) s) :
    |d.data.H (population u) - u.length * d.data.ρ| ≤ d.data.L * d.data.D := by
  have e := d.data.dot_bound _ (d.proj_bound hu)
  rw [d.data.proj_dot, ← Int.cast_sum, pop_eq, sum_counts, Int.cast_natCast, ← pop_eq] at e
  exact e

theorem pool_child {w : ℕ → I} {s : ℕ} {x y : Word} (hx : x ∈ language (F.directive w) s)
    (hy : y ∈ language (F.directive w) s) {z : Population} (hz : ∀ i, |piVec d.data.f z i| ≤ 1)
    {a b : Letter} (ho : PositiveParentOverlap d.data.ℓ a b (z + population y - population x)) :
    z + population y - population x ∈ d.data.Pool := by
  obtain ⟨r,t,hr,h0,ht,h1,h2⟩ := ho
  refine ⟨abs_le.mpr ⟨?_,?_⟩,fun i => ?_⟩
  · unfold Nonunit.Model.H; linarith [d.data.upper b]
  · unfold Nonunit.Model.H; linarith [d.data.upper a]
  · rw [piVec_sub,piVec_add,Pi.sub_apply,Pi.add_apply]
    exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add (hz i) (d.proj_bound hy i))) (d.proj_bound hx i))

end Frame
end Powers
