import Adic.Measure
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

open MeasureTheory
variable [Nat.AtLeastTwo AlphabetSize.card]

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem growth_identity (i : Letter) (x : c.X) :
    c.g (c.T x) i + c.d.f i = c.g x i + (c.cyl i).indicator (1 : c.X → ℝ) x := by
  have e := congrArg (fun p : c.E => p.1.val i) (c.exchange x)
  change c.g (c.T x) i = c.g x i +
    ((castZ (population [x.val 0]) i) - c.d.f i) at e
  rw [e,add_assoc,sub_add_cancel]
  congr 1
  rw [pop_eq]
  by_cases h : x.val 0 = i
  · rw [Set.indicator_of_mem (show x ∈ c.cyl i from h)]
    simp [h,castZ,Price.Directive.counts]
  rw [Set.indicator_of_notMem (show x ∉ c.cyl i from h)]
  simp [castZ,Price.Directive.counts,h]

theorem mass_formula (i : Letter) : c.ambient.real (c.piece i) = c.d.f i := by
  let μ := c.realization.source
  let _ : IsProbabilityMeasure μ := c.realization.probability
  let g := fun x => c.g x i
  have hg : Continuous g := (continuous_apply i).comp c.gcont
  have hm : MeasurePreserving c.T μ μ := c.realization.invariant
  have ht : (∫ x, g (c.T x) ∂μ) = ∫ x, g x ∂μ :=
    hm.integral_comp c.T.toMeasurableEquiv.measurableEmbedding g
  have hi : Integrable g μ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := (c.cl_cyl i).measurableSet
  have he : (∫ x, g (c.T x) + c.d.f i ∂μ) =
      ∫ x, g x + (c.cyl i).indicator (1 : c.X → ℝ) x ∂μ :=
    integral_congr_ae (Eventually.of_forall (c.growth_identity i))
  have hu : Integrable ((c.cyl i).indicator (1 : c.X → ℝ)) μ := (integrable_const 1).indicator hc
  have hi' : Integrable (fun x => g (c.T x)) μ := hm.integrable_comp_of_integrable hi
  rw [integral_add hi' (integrable_const _),
    integral_add hi hu,integral_indicator_one hc,integral_const,probReal_univ,one_smul] at he
  rw [ht] at he
  rw [measureReal_def,c.piece_mass]
  exact (add_left_cancel he).symm

end Frame
end Prism
