import Adic.Theorem
import Mathlib.MeasureTheory.Group.FundamentalDomain
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

open MeasureTheory
open scoped Pointwise

instance count_lattice : Countable c.q.ker := by
  choose z hz using fun p : c.q.ker => (c.lattice p.val).mp p.property
  suffices Injective z from this.countable
  intro u v he
  have hu := hz u
  have hv := hz v
  rw [he] at hu
  exact Subtype.ext (Prod.ext (Subtype.ext (hu.2.1.trans hv.2.1.symm))
    (Subtype.ext (Subtype.ext (hu.2.2.trans hv.2.2.symm))))

abbrev region := Set.range c.draw
theorem region_compact : IsCompact c.region := isCompact_range c.draw_con

variable [Nat.AtLeastTwo AlphabetSize.card]
theorem fundamental (μ : Measure c.E) [μ.IsAddHaarMeasure] :
    IsAddFundamentalDomain c.q.ker c.region μ := by
  refine ⟨c.region_compact.measurableSet.nullMeasurableSet,Eventually.of_forall ?_,?_⟩
  · intro e
    obtain ⟨x,hx⟩ := c.onto (c.q e)
    refine ⟨⟨c.draw x-e,by rw [AddMonoidHom.mem_ker,map_sub,q_draw,hx,sub_self]⟩,x,?_⟩
    exact (sub_add_cancel _ _).symm
  · intro u v huv
    change μ ((u +ᵥ c.region) ∩ (v +ᵥ c.region)) = 0
    have ht := (Measure.absolutelyContinuous_isAddHaarMeasure μ c.volumeE).ae_le c.ae_core
    have he : ∀ᵐ e ∂μ, e ∉ (u +ᵥ c.region) ∩ (v +ᵥ c.region) := by
      filter_upwards [ht] with e he
      rintro ⟨⟨_,⟨x,rfl⟩,hx⟩,⟨_,⟨y,rfl⟩,hy⟩⟩
      change u.val + c.draw x = e at hx
      change v.val + c.draw y = e at hy
      have hu : c.q e = c.phase x := by rw [← hx,map_add,u.property,zero_add,q_draw]
      have hv : c.q e = c.phase y := by rw [← hy,map_add,v.property,zero_add,q_draw]
      rw [hu] at he
      have eq : x = y := c.coding.fiber_unique he (hu.symm.trans hv)
      subst y
      exact huv (Subtype.ext (add_right_cancel (hx.trans hy.symm)))
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using he

def domain : TopologicalSpace.PositiveCompacts c.E :=
  ⟨⟨c.region,c.region_compact⟩,by
    obtain ⟨i⟩ := c.d.ok.alphabet
    exact (c.interior_nonempty i).mono (interior_mono (Set.image_subset_range _ _))⟩

abbrev ambient : Measure c.E := Measure.addHaarMeasure c.domain
def tileLaw := c.ambient.restrict c.region
instance : IsProbabilityMeasure c.tileLaw := by
  constructor
  rw [tileLaw,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact Measure.addHaarMeasure_self (K₀ := c.domain)

theorem volume_shift (t : c.E) (A : Set c.K) (ha : MeasurableSet A) :
    c.tileLaw (c.q ⁻¹' ((fun x => x + c.q t) ⁻¹' A)) = c.tileLaw (c.q ⁻¹' A) := by
  let U := c.q ⁻¹' A
  have hu : MeasurableSet U := ha.preimage c.q_con.measurable
  have he : c.q ⁻¹' ((fun x => x + c.q t) ⁻¹' A) = (fun e => e + t) ⁻¹' U := by
    ext x; simp [U]
  have ht : Measurable (fun e : c.E => e+t) := measurable_id.add_const t
  rw [he,tileLaw,Measure.restrict_apply (hu.preimage ht)]
  change _ = (c.ambient.restrict c.region) U
  rw [Measure.restrict_apply hu]
  have eq : (fun e => e+t) ⁻¹' U ∩ c.region =
      (fun e => e+t) ⁻¹' (U ∩ (t +ᵥ c.region)) := by
    ext e
    refine and_congr_right fun _ => ?_
    change e ∈ c.region ↔ e+t ∈ t +ᵥ c.region
    constructor
    · intro h; exact ⟨e,h,add_comm t e⟩
    rintro ⟨x,hx,h⟩
    change t+x=e+t at h
    rw [add_comm] at h
    rwa [← add_right_cancel h]
  rw [eq,measure_preimage_add_right]
  have hf := c.fundamental c.ambient
  apply (hf.vadd_of_comm t).measure_set_eq hf hu
  intro p
  ext e
  change c.q (p.val+e) ∈ A ↔ c.q e ∈ A
  rw [map_add,p.property,zero_add]

theorem projection_measure : MeasurePreserving c.q c.tileLaw c.Haar := by
  let ν := c.tileLaw.map c.q
  have hm := c.q_con.measurable
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm,invariantProbability_eq_haar c.Haar ν c.stepK c.rot_dense ?_⟩
  have hr : Measurable (fun y : c.K => y+c.stepK) := measurable_id.add_const _
  refine ⟨hr,?_⟩
  ext A ha
  rw [Measure.map_apply hr ha]
  unfold ν
  rw [Measure.map_apply hm (ha.preimage hr),Measure.map_apply hm ha]
  obtain ⟨t,ht⟩ := c.q_onto c.stepK
  rw [← ht]
  exact c.volume_shift t A ha

end Frame
end Prism
