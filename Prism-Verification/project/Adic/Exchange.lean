import Adic.Regular
import Adic.Completion
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

def move (i : Letter) : c.E :=
  (⟨castZ (population [i]) - c.d.f,by
    change ∑ j, (castZ (population [i]) - c.d.f) j = 0
    simp only [Pi.sub_apply,sum_sub_distrib,castZ,← Int.cast_sum,pop_eq,sum_counts,c.d.norm]
    simp⟩,c.integer (population [i]))

theorem exchange (x : c.X) : c.draw (c.T x) = c.draw x + c.move (x.val 0) := by
  have hg : c.g (c.T x) = c.g x + (castZ (population [x.val 0]) - c.d.f) := by
    have ht : c.g (c.T x) = c.g x + disp c.d.f x 1 := c.realModel.lift_shift x
    rw [ht]
    congr 1
    have he : window x.val 0 1 = [x.val 0] := by simp [window,List.ofFn_succ]
    unfold disp
    rw [he,pop_eq]
    funext i
    simp [project,castZ,num]
  apply Prod.ext
  · exact Subtype.ext hg
  · apply Subtype.ext;apply Subtype.ext
    change (c.phase (c.T x)).val + c.phi (c.g (c.T x)) =
      ((c.phase x).val + c.phi (c.g x)) + c.phi (castZ (population [x.val 0]))
    rw [c.one,hg,map_add,map_sub]
    change (c.phase x).val + c.phi c.d.f + _ = _
    abel

theorem finite_labels {A : Set c.E} (ha : IsCompact A) :
    {p : c.Labels | (c.patch p ∩ A).Nonempty}.Finite := by
  let B := (fun p : c.E × c.X => p.1 - c.draw p.2) '' (A ×ˢ Set.univ)
  have hb : IsCompact B :=
    (ha.prod isCompact_univ).image (continuous_fst.sub (c.draw_con.comp continuous_snd))
  let f := fun e : c.E => e.1.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_fst
  let V := fun v : V Letter => Metric.ball v (1/2)
  obtain ⟨S,hS⟩ := (hb.image hf).elim_finite_subcover V (fun _ => Metric.isOpen_ball)
    (by intro v _; exact mem_iUnion.mpr ⟨v, Metric.mem_ball_self (by norm_num : (0:ℝ)<1/2)⟩)
  let T := {u : c.q.ker | u.val ∈ B}
  have hu (u : T) : ∃ v : S, dist (f u.val.val) v.val < 1/2 := by
    obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp (hS (Set.mem_image_of_mem _ u.property))
    exact ⟨⟨v,hv⟩,h⟩
  choose g hg using hu
  have hi : Injective g := by
    intro u v he
    apply Subtype.ext; apply Subtype.ext
    apply c.apart (u.val.property.trans v.val.property.symm)
    have h := hg u
    rw [he] at h
    exact (dist_triangle_right (f u.val.val) (f v.val.val) (g v).val).trans_lt
      (by linarith [hg v])
  have ht : T.Finite := Finite.of_injective g hi
  refine (Set.finite_univ.prod ht).subset ?_
  rintro ⟨i,u⟩ ⟨e,⟨x,hx,he⟩,ha⟩
  refine ⟨Set.mem_univ _,(e,x),⟨ha,Set.mem_univ _⟩,?_⟩
  change c.draw x = e-u.val at he
  change e-c.draw x = u.val
  rw [he,sub_sub_cancel]

end Frame
end Prism
