import Adic.Domain
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

open MeasureTheory

def readout (e : c.E) : c.X := c.coding.decode c.o (c.q e)
theorem readout_meas : Measurable c.readout :=
  (c.coding.measurable_decode c.o).comp c.q_con.measurable

theorem back (x : c.X) (h : c.phase x ∈ c.coding.core) : c.readout (c.draw x) = x := by
  unfold readout
  rw [c.q_draw]
  exact c.coding.decode_phase c.o x h

variable [Nat.AtLeastTwo AlphabetSize.card]
theorem readout_law : MeasurePreserving c.readout c.tileLaw c.realization.source := by
  refine ⟨c.readout_meas,?_⟩
  change c.tileLaw.map (c.coding.decode c.o ∘ c.q) = c.Haar.map (c.coding.decode c.o)
  rw [← Measure.map_map (c.coding.measurable_decode c.o) c.q_con.measurable,c.projection_measure.map_eq]

theorem back_ae : ∀ᵐ x ∂c.realization.source, c.readout (c.draw x) = x :=
  c.realization.source_conull.mono c.back

theorem forth_ae : ∀ᵐ e ∂c.tileLaw, c.draw (c.readout e) = e := by
  have he : ∀ᵐ e ∂c.tileLaw, e ∈ c.region := ae_restrict_mem c.region_compact.measurableSet
  have hc := c.projection_measure.quasiMeasurePreserving.ae c.realization.target_conull
  filter_upwards [he,hc] with e h hh
  obtain ⟨x,rfl⟩ := h
  rw [q_draw] at hh
  rw [c.back x hh]

theorem drawing_law : MeasurePreserving c.draw c.realization.source c.tileLaw := by
  refine ⟨c.draw_con.measurable,?_⟩
  calc
    _ = (c.tileLaw.map c.readout).map c.draw := by rw [c.readout_law.map_eq]
    _ = c.tileLaw.map (c.draw ∘ c.readout) := Measure.map_map c.draw_con.measurable c.readout_meas
    _ = c.tileLaw.map id := Measure.map_congr c.forth_ae
    _ = c.tileLaw := Measure.map_id

def rearrange (e : c.E) : c.E := e + c.move ((c.readout e).val 0)
theorem exchange_ae :
    ∀ᵐ x ∂c.realization.source, c.draw (c.T x) = c.rearrange (c.draw x) := by
  filter_upwards [c.back_ae] with x hx
  rw [exchange,rearrange,hx]

theorem exchange_law : MeasurePreserving c.rearrange c.tileLaw c.tileLaw := by
  have hm : Measurable c.rearrange :=
    measurable_id.add ((measurable_of_countable c.move).comp
      ((measurable_pi_apply (0:ℤ)).comp (measurable_subtype_coe.comp c.readout_meas)))
  refine ⟨hm,?_⟩
  calc
    _ = (c.realization.source.map c.draw).map c.rearrange := by rw [c.drawing_law.map_eq]
    _ = c.realization.source.map (c.rearrange ∘ c.draw) := Measure.map_map hm c.draw_con.measurable
    _ = c.realization.source.map (c.draw ∘ c.T) := Measure.map_congr (c.exchange_ae.mono fun _ h => h.symm)
    _ = c.tileLaw := (c.drawing_law.comp c.realization.invariant).map_eq

theorem symbol (i : Letter) : ∀ᵐ e ∂c.tileLaw, e ∈ c.piece i ↔ (c.readout e).val 0 = i := by
  have hc := c.projection_measure.quasiMeasurePreserving.ae c.realization.target_conull
  filter_upwards [c.forth_ae,hc] with e he hq
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [q_draw] at hq
    rw [c.back x hq]
    exact hx
  exact fun h => ⟨_,h,he⟩

theorem piece_mass (i : Letter) :
    c.ambient (c.piece i) = c.realization.source (c.cyl i) := by
  have hi : MeasurableSet (c.piece i) := (c.piece_compact i).measurableSet
  have ha : c.piece i ⊆ c.region := Set.image_subset_range _ _
  calc
    _ = c.tileLaw (c.piece i) := by rw [tileLaw,Measure.restrict_apply hi,inter_eq_left.mpr ha]
    _ = c.tileLaw (c.readout ⁻¹' c.cyl i) := measure_congr (c.symbol i)
    _ = c.realization.source (c.cyl i) := c.readout_law.measure_preimage
      (c.cl_cyl i).measurableSet.nullMeasurableSet

end Frame
end Prism
