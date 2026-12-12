import Commute.Estimate
import Commute.Block
import Nonunit.Uniform
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open Nonunit (Hit Meet pop_eq)
open scoped Topology
noncomputable section
namespace Twin

variable {n : ℕ} [AlphabetSize n] {J : Type*} {F : Bank Letter J}

namespace Frame
variable (d : Frame F)

theorem lens (w : F.Path) (s m : ℕ) :
    IsPerronLength (B F w s m) (F.rate w s m) d.data.ℓ := by
  refine ⟨d.data.pos, fun j => ?_⟩
  have h := d.scale w s m (Pi.single j 1)
  rw [incB]
  rw [Matrix.mulVec_single_one] at h
  simp [Nonunit.Model.H, physicalHeight_eq_int_dot, dotProduct, Pi.single_apply, mul_ite] at h
  exact h

theorem size (w : F.Path) (s m : ℕ) (i : Letter) :
    d.data.H (population (B F w s m i)) = F.rate w s m * d.data.ℓ i := by
  rw [Nonunit.Model.H, physicalHeight_eq_int_dot]
  exact (d.lens w s m).2 i

theorem hit_positive (w : F.Path) (s m : ℕ) {i j : Letter} {z : Population}
    (h : Hit (B F w s m) i j z) : PositiveParentOverlap d.data.ℓ i j z := by
  obtain ⟨x,y,a,r,t,hx,hy,he⟩ := h
  apply d.data.parent _ (F.rate_pos w s m) (d.lens w s m) hx hy
  rw [← he,sub_self]
  exact ⟨0,d.data.ℓ a,d.data.pos a,le_rfl,le_rfl,by simp,by simp⟩

open Price.Directive

theorem proj_bound {w : F.Path} {s : ℕ} {u : Word}
    (hu : u ∈ language (F.directive w) s) (i : Letter) :
    |piVec d.data.f (population u) i| ≤ d.data.D := by
  rw [pop_eq,piVec_counts]
  exact d.disc w s u hu i

theorem error {w : F.Path} {s : ℕ} {u : Word}
    (hu : u ∈ language (F.directive w) s) :
    |d.data.H (population u) - u.length * d.data.ρ| ≤ d.data.L * d.data.D := by
  have e := d.data.dot_bound _ (d.proj_bound hu)
  rw [d.data.proj_dot, ← Int.cast_sum, pop_eq, sum_counts, Int.cast_natCast, ← pop_eq] at e
  exact e

theorem pool_child {w : F.Path} {s : ℕ} {x y : Word} (hx : x ∈ language (F.directive w) s)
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
end Twin
