import Adic.Words
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

abbrev tileWord (m : ℕ) := B F c.w 0 m

private theorem split (W : Letter → List Letter) (u : List Letter) (t L : ℕ)
    (h : t+L < (u.flatMap W).length) (hs : ∀ i, (W i).length ≤ L) :
    ∃ x a b v, u = x ++ a::b::v ∧ (x.flatMap W).length ≤ t ∧
      t < (x.flatMap W).length + (W a).length := by
  induction u generalizing t with
  | nil => simp at h
  | cons i u ih =>
    rw [List.flatMap_cons,List.length_append] at h
    by_cases he : t < (W i).length
    · cases u with
      | nil => simp at h; have := hs i; omega
      | cons j v => exact ⟨[],i,j,v,rfl,by simp,by simpa⟩
    obtain ⟨x,a,b,v,hx,h1,h2⟩ := ih (t-(W i).length) (by omega)
    refine ⟨i::x,a,b,v,by rw [hx]; rfl,?_⟩
    rw [List.flatMap_cons,List.length_append]; omega

abbrev pattern (W : Letter → List Letter) (R : ℕ) (a b : Letter) (r : ℕ) :=
  fun i : Fin R => ((W a ++ W b)[r+i.val]?).getD a

structure Cut (m R t : ℕ) where
  x : List Letter
  a : Letter
  b : Letter
  r : ℕ
  legal : x ∈ language (F.directive c.w) m
  bound : r < (c.tileWord m a).length
  pos : t = (x.flatMap (c.tileWord m)).length + r
  pre : c.pref t = x.flatMap (c.tileWord m) ++ (c.tileWord m a).take r
  read : c.seg R (c.orb t) = pattern (c.tileWord m) R a b r

theorem cut (m R t : ℕ) (hr : ∀ i, R ≤ (c.tileWord m i).length) :
    Nonempty (c.Cut m R t) := by
  let W := c.tileWord m
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (W i).length) univ_nonempty
  obtain ⟨l,hl,hm⟩ := ((c.d.ok.growth c.w 0 (t+(W i).length+1)).and (eventually_ge_atTop m)).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨j,hj⟩ := c.align (m+k)
  specialize hl j
  rw [block_append,zero_add] at hj hl
  obtain ⟨x,a,b,v,hx,h1,h2⟩ := split W (block (F.directive c.w) m k j) t (W i).length
    hl (fun l => hi l (mem_univ _))
  have hx' : x ∈ language (F.directive c.w) m :=
    ⟨k,j,[],a::b::v,by simpa using hx.symm⟩
  rw [hx,List.flatMap_append,List.flatMap_cons,List.flatMap_cons] at hj
  let P := x.flatMap W
  let U := W a ++ W b
  let Y := v.flatMap W
  change Starts c.o (P ++ (W a ++ (W b ++ Y))) at hj
  rw [← List.append_assoc (W a)] at hj
  let r := t - P.length
  have ep : t = P.length + r := by unfold r P; omega
  have br : r < (W a).length := by unfold P at ep; omega
  refine ⟨x,a,b,r,hx',br,ep,?_,?_⟩
  · have eq : c.pref t = (P ++ (U ++ Y)).take t := by
      apply List.ext_getElem?
      intro z
      by_cases hz : z < t
      · rw [List.getElem?_take_of_lt hz]
        simpa only [pref,window_at _ _ _ _ hz,zero_add] using
          (hj z (by simp only [List.length_append]; omega)).symm
      · rw [List.getElem?_eq_none (by simp [pref];omega),
          List.getElem?_eq_none (by simp;omega)]
    rw [eq,ep,List.take_append,List.take_of_length_le (by simp : P.length ≤ P.length+r)]
    simp only [P,U,Nat.add_sub_cancel_left,List.take_append_of_le_length (le_trans br.le (by simp : (W a).length ≤ (W a ++ W b).length)),List.take_append_of_le_length br.le]
    rfl
  · funext z
    have hzr : r + z.val < (W a ++ W b).length := by
      rw [List.length_append]; have := hr b; change R ≤ (W b).length at this; omega
    have hz := hj (z.val+t) (by simp only [List.length_append] at *;omega)
    rw [List.getElem?_append_right (by omega),show z.val+t-P.length = r+z.val by omega,
      List.getElem?_append_left hzr] at hz
    unfold seg orb T pattern
    rw [shift_iterate]
    change c.o.val ((z.val:ℤ)+t) = ((W a ++ W b)[r+z.val]?).getD a
    rw [hz,Nat.cast_add]; rfl

end Frame
end Prism
