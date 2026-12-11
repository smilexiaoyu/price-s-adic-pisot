import Price.Frame

open Filter Topology Set MeasureTheory
open scoped symmDiff

namespace Price.Directive

/-- A finite family of measurable tests has a constant record on a positive
measurable subset of any positive measurable domain. -/
private theorem positive_record_cell {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Finset ι) (M : ι → Set X) (hm : ∀ e, MeasurableSet (M e))
    {D : Set X} (hD : MeasurableSet D) (hp : 0 < μ D) :
    ∃ C ⊆ D, MeasurableSet C ∧ 0 < μ C ∧
      ∀ x ∈ C, ∀ y ∈ C, ∀ e ∈ S, (x ∈ M e ↔ y ∈ M e) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨D, Subset.rfl, hD, hp, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨C, hCD, hC, hpos, hrec⟩ := ih
    by_cases hi : 0 < μ (C ∩ M e)
    · refine ⟨C ∩ M e, inter_subset_left.trans hCD, hC.inter (hm e), hi, ?_⟩
      intro x hx y hy d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact iff_of_true hx.2 hy.2
      · exact hrec x hx.1 y hy.1 d hd
    · have hz : μ (C ∩ M e) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hi)
      have hs := measure_sdiff_add_inter (μ := μ) C (hm e)
      rw [hz, add_zero] at hs
      refine ⟨C \ M e, sdiff_subset.trans hCD, hC.diff (hm e), hs.symm ▸ hpos, ?_⟩
      intro x hx y hy d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact iff_of_false hx.2 hy.2
      · exact hrec x hx.1 y hy.1 d hd

private theorem positive_ball_slice {X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] [MeasurableSpace X]
    {μ : Measure X} {C : Set X} (hc : 0 < μ C) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c, 0 < μ (C ∩ Metric.ball c ρ) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  by_contra! hn
  have cover : C ⊆ ⋃ n, C ∩ Metric.ball (u n) ρ := by
    intro x hx
    obtain ⟨n, hxn⟩ := hu.exists_dist_lt x hρ
    exact mem_iUnion.mpr ⟨n, hx, hxn⟩
  exact hc.ne' (measure_mono_null cover (measure_iUnion_null fun n =>
    nonpos_iff_eq_zero.mp (hn (u n))))

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

theorem LimitSystem.transfer_record (L : LimitSystem h) (S : Finset (Edge A))
    (D : Set (A → ℝ)) (hD : MeasurableSet D) (hp : 0 < volume D) (hf : volume D ≠ ⊤)
    (good : ℕ → Set (A → ℝ)) (hg : ∀ r, ∀ᵐ x ∂volume, x ∈ good r) :
    ∃ y ∈ D, ∀ δ : ℝ, 0 < δ → ∃ β : ℝ, 0 < β ∧ ∀ᶠ r in atTop, ∃ E : Set (A → ℝ),
        IsCompact E ∧ β ≤ volume.real E ∧ (∀ x ∈ E, ∀ z ∈ E, ‖x-z‖ < δ) ∧
        ∀ x ∈ E, x ∈ D ∧ x ∈ good r ∧ ∀ e ∈ S,
          (x ∈ markSet (h.freq (L.cut r)) (h.band (L.cut r) e.2) e.1 ↔
            y ∈ markSet L.f (L.K e.2) e.1) := by
  classical
  let M (e : Edge A) := markSet L.f (L.K e.2) e.1
  let U (r : ℕ) (e : Edge A) := markSet (h.freq (L.cut r)) (h.band (L.cut r) e.2) e.1
  have hm (e : Edge A) : MeasurableSet (M e) :=
    (L.measurable e.2).preimage (measurable_const_add _)
  obtain ⟨C, hCD, hC, hpos, hrec⟩ := positive_record_cell S M hm hD hp
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨y, hCD hy, ?_⟩
  intro δ hδ
  obtain ⟨c, hc⟩ := positive_ball_slice hpos (half_pos hδ)
  let Q := C ∩ Metric.ball c (δ / 2)
  have hQ : MeasurableSet Q := hC.inter Metric.isOpen_ball.measurableSet
  have hQf : volume Q ≠ ⊤ := measure_ne_top_of_subset (inter_subset_left.trans hCD) hf
  let β := volume.real Q / 2
  have hβ : 0 < β := half_pos (ENNReal.toReal_pos hc.ne' hQf)
  have ht : Tendsto (fun r => ∑ e ∈ S, volume (U r e ∆ M e)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum S (fun e _ => L.mark_limit e.1 e.2)
  refine ⟨β, hβ, ?_⟩
  filter_upwards [ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hβ)] with r hr
  let bad := (good r)ᶜ ∪ (⋃ e ∈ S, U r e ∆ M e)
  let B := toMeasurable volume bad
  have hB := measurableSet_toMeasurable volume bad
  have hloss : volume B < ENNReal.ofReal β := by
    rw [show volume B = volume bad from measure_toMeasurable bad]
    have hn : volume (good r)ᶜ = 0 := ae_iff.mp (hg r)
    apply lt_of_le_of_lt (measure_union_le _ _) _
    rw [hn, zero_add]
    exact (measure_biUnion_finset_le S _).trans_lt hr
  have hret : β < volume.real (Q \ B) := by
    have hsum := measureReal_sdiff_add_inter (s := Q) hB hQf
    have hl := (measureReal_mono (μ := volume) (s₁ := Q ∩ B) inter_subset_right
      (lt_top_of_lt hloss).ne).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hloss)
    dsimp only [β] at *
    linarith
  have hfin : volume (Q \ B) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hQf
  obtain ⟨E, hE, hcompact, hmass⟩ := (hQ.diff hB).exists_lt_isCompact_of_ne_top hfin
    ((ENNReal.ofReal_lt_iff_lt_toReal hβ.le hfin).mpr hret)
  refine ⟨E, hcompact, ((ENNReal.ofReal_lt_iff_lt_toReal hβ.le
    (measure_ne_top_of_subset hE hfin)).mp hmass).le, ?_, ?_⟩
  · intro x hx z hz
    have hx' : dist x c < δ / 2 := (hE hx).1.2
    have hz' : dist z c < δ / 2 := (hE hz).1.2
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x z c]
  · intro x hx
    have hxC := (hE hx).1.1
    have hbad : x ∉ bad := fun hxb => (hE hx).2 (subset_toMeasurable volume bad hxb)
    refine ⟨hCD hxC, by_contra (fun hn => hbad (Or.inl hn)), ?_⟩
    intro e he
    apply Iff.trans _ (hrec x hxC y hy e he)
    have hdiff : x ∉ U r e ∆ M e := fun hd => hbad (Or.inr (mem_iUnion₂.mpr ⟨e, he, hd⟩))
    change x ∈ U r e ↔ x ∈ M e
    rw [mem_symmDiff] at hdiff
    tauto

end Price.Directive
