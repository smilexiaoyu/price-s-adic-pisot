/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Unique ergodicity of a dense compact group translation -/

open Function Set MeasureTheory Filter Topology

namespace Price

/-- Integrate translates of a continuous test function. The resulting continuous function
is constant on the dense cyclic semigroup, so every translation preserves the probability. -/
theorem invariantProbability_eq_haar {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [CompactSpace Y] [FirstCountableTopology Y] [HasOuterApproxClosed Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν μ : Measure Y) [IsProbabilityMeasure ν]
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure μ] (δ : Y) (hd : DenseRange fun n : ℕ => n • δ)
    (h : MeasurePreserving (fun x => x + δ) μ μ) : μ = ν := by
  have hnat (n : ℕ) : MeasurePreserving (fun x => x + n • δ) μ μ := by
    induction n with
    | zero => simp only [zero_smul, add_zero]; exact MeasurePreserving.id μ
    | succ n ih =>
      simpa only [comp_def, succ_nsmul, add_assoc] using h.comp ih
  let _ : μ.IsAddLeftInvariant := ⟨fun g => by
    let m : MeasurePreserving (fun x : Y => g + x) μ (μ.map fun x => g + x) :=
      ⟨(continuous_const.add continuous_id).measurable, rfl⟩
    let _ : IsProbabilityMeasure (μ.map fun x => g + x) :=
      (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).mpr inferInstance
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map m.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    let F (t : Y) := ∫ x, f (x + t) ∂μ
    have hF : Continuous F := continuous_of_dominated
      (fun t => (f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun x => f.norm_coe_le_norm (x + t))
      (integrable_const (μ := μ) ‖f‖)
      (Eventually.of_forall fun x => f.continuous.comp (continuous_const.add continuous_id))
    have he : F = fun _ => ∫ x, f x ∂μ := hd.equalizer hF continuous_const (funext fun n =>
      (hnat n).integral_comp (Homeomorph.addRight (n • δ)).toMeasurableEquiv.measurableEmbedding f)
    simpa only [F, add_comm g] using congrFun he g⟩
  let _ : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ univ
    isCompact_univ (by simp) (by simp) (by simp)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ ν

end Price
