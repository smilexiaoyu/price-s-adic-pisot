import Price.Outer

/-! # Convergence in measure from compact return and convergence of masses -/
open Filter Topology Set MeasureTheory
open scoped symmDiff
noncomputable section
namespace Price.Directive

theorem compact_symmDiff {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular]
    {K : Set X} {S : ℕ → Set X} (hk : IsCompact K) (hs : ∀ k, IsCompact (S k))
    (ho : ∀ U, IsOpen U → K ⊆ U → ∀ᶠ k in atTop, S k ⊆ U)
    (hm : Tendsto (fun k => μ.real (S k)) atTop (𝓝 (μ.real K))) :
    Tendsto (fun k => μ.real (S k ∆ K)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hh : μ K < ENNReal.ofReal (μ.real K + ε/3) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hk.measure_lt_top.ne).mpr (by
      rw [measureReal_def]; linarith)
  obtain ⟨U,hu,hU,hmU⟩ := Set.exists_isOpen_lt_of_lt _ _ hh
  have hfin := hmU.trans_le le_top
  have hsmall : μ.real U < μ.real K + ε/3 := ENNReal.toReal_lt_of_lt_ofReal hmU
  filter_upwards [ho _ hU hu, hm.eventually_const_lt
    (show μ.real K - ε/3 < μ.real K by linarith)] with k hku hkv
  have h₁ : μ.real (S k \ K) ≤ μ.real U - μ.real K := by
    rw [← measureReal_sdiff hu hk.isClosed.measurableSet hfin.ne]
    exact measureReal_mono (sdiff_subset_sdiff hku subset_rfl)
      ((measure_mono sdiff_subset).trans_lt hfin).ne
  have h₂ : μ.real (K \ S k) ≤ μ.real U - μ.real (S k) := by
    rw [← measureReal_sdiff hku (hs k).isClosed.measurableSet hfin.ne]
    exact measureReal_mono (sdiff_subset_sdiff hu subset_rfl)
      ((measure_mono sdiff_subset).trans_lt hfin).ne
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,
    measureReal_symmDiff_eq (hs k).isClosed.measurableSet hk.isClosed.measurableSet
      (hs k).measure_lt_top.ne hk.measure_lt_top.ne]
  linarith

end Price.Directive
