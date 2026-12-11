import Adic.Tiling
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

open MeasureTheory

theorem apart {u v : c.E} (he : c.q u = c.q v)
    (h : dist u.1.val v.1.val < 1) : u = v := by
  obtain ⟨z,_,hz,ha⟩ := (c.lattice (u-v)).mp (by rw [map_sub,he,sub_self])
  rw [dist_eq_norm] at h
  change u.1.val - v.1.val = castZ z at hz
  rw [hz] at h
  have hu : z = 0 := by
    funext i
    have hh := (pi_norm_lt_iff one_pos).mp h i
    rw [Real.norm_eq_abs] at hh
    have hi : |z i| < 1 := by exact_mod_cast (show |(z i : ℝ)| < 1 from hh)
    have := abs_lt.mp hi
    change z i = 0
    omega
  have hc : castZ z = 0 := by rw [hu];funext i;simp [castZ]
  rw [hc,map_zero] at ha
  rw [hc] at hz
  apply sub_eq_zero.mp
  exact Prod.ext (Subtype.ext hz) (Subtype.ext (Subtype.ext ha))

theorem interior_at {x : c.X} (hx : c.phase x ∈ c.coding.core) {i : Letter}
    (hi : x ∈ c.cyl i) : c.draw x ∈ interior (c.piece i) := by
  let U := c.cyl i ∩ c.g ⁻¹' Metric.ball (c.g x) (1/2)
  have hu : IsOpen U := (c.op_cyl i).inter (Metric.isOpen_ball.preimage c.gcont)
  have h : c.phase x ∉ c.phase '' Uᶜ := by
    rintro ⟨z,hz,he⟩
    have e : x = z := c.coding.fiber_unique hx he.symm
    subst z
    exact hz ⟨hi,by change c.g x ∈ Metric.ball (c.g x) (1/2); exact Metric.mem_ball_self (by norm_num)⟩
  let W := c.q ⁻¹' (c.phase '' Uᶜ)ᶜ ∩
    (fun e : c.E => e.1.val) ⁻¹' Metric.ball (c.g x) (1/2)
  have hw : IsOpen W := (((hu.isClosed_compl.isCompact.image c.con).isClosed.isOpen_compl).preimage
    c.q_con).inter (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst))
  have hs : W ⊆ c.piece i := by
    intro e he
    obtain ⟨z,hz⟩ := c.onto (c.q e)
    have hz' : z ∈ U := by
      by_contra hn
      exact he.1 ⟨z,hn,hz⟩
    refine ⟨z,hz'.1,c.apart ((c.q_draw _).trans hz) ?_⟩
    have h1 : dist (c.g z) (c.g x) < 1/2 := hz'.2
    have h2 : dist e.1.val (c.g x) < 1/2 := he.2
    exact (dist_triangle_right (c.g z) e.1.val (c.g x)).trans_lt (by linarith)
  apply interior_maximal hs hw
  exact ⟨by change c.q (c.draw x) ∉ c.phase '' Uᶜ; rwa [q_draw],by change c.g x ∈ Metric.ball (c.g x) (1/2); exact Metric.mem_ball_self (by norm_num)⟩

variable [Nat.AtLeastTwo AlphabetSize.card]

omit [Nat.AtLeastTwo AlphabetSize.card] in
private theorem null_of_ae {A : Set c.E} (h : ∀ᵐ e ∂c.volumeE, e ∉ A) : c.volumeE A = 0 := by
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h

theorem boundary (i : Letter) : c.volumeE (frontier (c.piece i)) = 0 := by
  apply null_of_ae
  filter_upwards [c.ae_core] with e he
  intro h
  have hp : e ∈ c.piece i := (c.piece_compact i).isClosed.closure_subset h.1
  obtain ⟨x,hx,rfl⟩ := hp
  rw [q_draw] at he
  exact h.2 (c.interior_at he hx)

theorem regular (i : Letter) : closure (interior (c.piece i)) = c.piece i := by
  apply Set.Subset.antisymm (closure_minimal interior_subset (c.piece_compact i).isClosed)
  obtain ⟨y,hy⟩ := (c.coding.ae_core c.Haar (measurePreserving_add_right c.Haar c.stepK) c.null).exists
  obtain ⟨x,rfl⟩ := c.onto y
  have hr (m : ℕ) : c.phase (c.T^[m] x) ∈ c.coding.core := by
    induction m with
    | zero => exact hy
    | succ m ih =>
      rw [iterate_succ_apply',c.one]
      exact (c.coding.rotation_mem_core_iff _).mpr ih
  rintro _ ⟨u,hu,rfl⟩
  apply mem_closure_iff.mpr
  intro V hv h
  obtain ⟨_,⟨h1,h2⟩,t,rfl⟩ := (mem_closure_iff.mp (c.d.ok.minimal c.w 0 x u)) _
    ((hv.preimage c.draw_con).inter (c.op_cyl i)) ⟨h,hu⟩
  exact ⟨_,h1,c.interior_at (hr t) h2⟩

theorem disjoint {p r : c.Labels} (h : p ≠ r) :
    Disjoint (interior (c.patch p)) (interior (c.patch r)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hn
  have hp := (isOpen_interior (s := c.patch p)).inter (isOpen_interior (s := c.patch r))
  have hm := hp.measure_pos c.volumeE (Set.nonempty_iff_ne_empty.mpr hn)
  have he : c.volumeE (interior (c.patch p) ∩ interior (c.patch r)) = 0 := by
    apply null_of_ae
    filter_upwards [c.tiles] with e he
    exact fun hh => h (he.unique (interior_subset hh.1) (interior_subset hh.2))
  exact hm.ne' he

end Frame
end Prism
