import Nonunit.Unique

open Function Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace Nonunit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]

abbrev op (hp : MeasurePreserving T μ μ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ T hp

theorem iter_toLp (hp : MeasurePreserving T μ μ) (f : C(X,ℂ)) (k : ℕ) :
    ⇑((op hp)^[k] (ContinuousMap.toLp 2 μ ℂ f)) =ᵐ[μ] (fun x => f (T^[k] x)) := by
  induction k with
  | zero => exact ContinuousMap.coeFn_toLp μ f
  | succ k ih =>
    rw [iterate_succ_apply']
    filter_upwards [Lp.coeFn_compMeasurePreserving
      ((op hp)^[k] (ContinuousMap.toLp 2 μ ℂ f)) hp,
      hp.quasiMeasurePreserving.ae ih] with x hx he
    exact hx.trans (he.trans (congrArg f (iterate_succ_apply T k x).symm))

theorem Mean.returns_L2 (h : Mean T) (ht : Continuous T) (hp : MeasurePreserving T μ μ)
    (f : C(X,ℂ)) (ε : ℝ) (hε : 0 < ε) :
    let z := ContinuousMap.toLp 2 μ ℂ f
    Near fun k => ‖(op hp)^[k] z - z‖ ≤ ε := by
  let z := ContinuousMap.toLp 2 μ ℂ f
  let g : C(X × X,ℝ) := ⟨fun p => ‖f p.2 - f p.1‖ ^ 2,by fun_prop⟩
  obtain ⟨R,hr,hh⟩ := h g (by simp [g]) (ε^2) (by positivity)
  refine hh.mono fun k hk => ?_
  let u : C(X,ℝ) := ⟨fun x => g (x,T^[k] x), g.continuous.comp
    (continuous_id.prodMk (ht.iterate k))⟩
  have hg : (∫ x, u x ∂μ) ≤ ε^2 := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hr : (0:ℝ) < R)).mp
    rw [← integral_total ht hp]
    have hu : Integrable (total ht u R) μ :=
      (total ht u R).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa using integral_mono hu (integrable_const (R*ε^2)) hk
  have eq : ‖(op hp)^[k] z - z‖ ^ 2 = ∫ x, u x ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((op hp)^[k] z) z,iter_toLp hp f k,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f] with x hx he hy
    simp only [real_inner_self_eq_norm_sq,hx, Pi.sub_apply]
    change ‖((op hp)^[k] (ContinuousMap.toLp 2 μ ℂ f)) x - (ContinuousMap.toLp 2 μ ℂ f) x‖^2 = _
    rw [he,hy]; rfl
  change ‖(op hp)^[k] z - z‖ ≤ ε
  nlinarith

end Nonunit
