import Price.Volume

/-! # Limits of compact bands in symmetric-difference measure -/

open Filter Topology Set MeasureTheory
open scoped symmDiff

namespace Price.Directive

variable {A : Type*} [Fintype A]

/-- Outside the union of all changes after time `i`, membership is constant. -/
private theorem band_tail_cover {X : Type*} (S : ℕ → Set X) (i : ℕ) :
    S i ∆ (⋃ m, ⋂ k : ℕ, S (m+k)) ⊆ ⋃ k : ℕ, S (i+k+1) ∆ S (i+k) := by
  classical
  intro x hx
  by_contra hn
  have step (k : ℕ) : x ∈ S (i+k+1) ↔ x ∈ S (i+k) := by
    have h := fun hmem => hn (mem_iUnion.mpr ⟨k, hmem⟩)
    rw [mem_symmDiff] at h
    tauto
  have stable (k : ℕ) : x ∈ S (i+k) ↔ x ∈ S i := by
    induction k with
    | zero => simp
    | succ k ih => exact (step k).trans ih
  have equiv : x ∈ ⋃ m, ⋂ k : ℕ, S (m+k) ↔ x ∈ S i := by
    simp only [mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨m, hm⟩
      exact (stable m).mp (by simpa [Nat.add_comm] using hm i)
    · exact fun hi => ⟨i, fun k => (stable k).mpr hi⟩
  rw [mem_symmDiff] at hx
  tauto

/-- Summable successive changes give a finite measurable limit inside the union of the bands. -/
theorem limit_of_bands (S : ℕ → Set (A → ℝ)) (hs : ∀ i, IsCompact (S i))
    (hd : ∀ i : ℕ, volume.real (S (i+1) ∆ S i) ≤ (1/2 : ℝ)^i) :
    ∃ K : Set (A → ℝ), MeasurableSet K ∧ volume K ≠ ⊤ ∧
      K ⊆ ⋃ i, S i ∧ Tendsto (fun i => volume.real (S i ∆ K)) atTop (𝓝 0) ∧
      Tendsto (fun i => volume.real (S i)) atTop (𝓝 (volume.real K)) := by
  classical
  let K := ⋃ m, ⋂ k : ℕ, S (m+k)
  have hK : MeasurableSet K := MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun k => (hs (m+k)).isClosed.measurableSet
  have hchange (i : ℕ) : volume (S (i+1) ∆ S i) ≤ ENNReal.ofReal ((1/2 : ℝ)^i) := by
    have hfin := (measure_mono (μ := volume) (symmDiff_subset_union
      (s := S (i+1)) (t := S i))).trans_lt
        (measure_union_lt_top (hs _).measure_lt_top (hs _).measure_lt_top)
    simpa only [measureReal_def, ENNReal.ofReal_toReal hfin.ne] using
      ENNReal.ofReal_le_ofReal (hd i)
  have bound (i : ℕ) : volume (S i ∆ K) ≤ ENNReal.ofReal ((1/2 : ℝ)^i * 2) := by
    have hsum : HasSum (fun k : ℕ => (1/2 : ℝ)^(i+k)) ((1/2 : ℝ)^i * 2) := by
      simpa only [pow_add, show (1 - (1/2 : ℝ))⁻¹ = 2 by norm_num] using
        (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left
          ((1/2 : ℝ)^i)
    apply (measure_mono (band_tail_cover S i)).trans
    apply (measure_iUnion_le _).trans
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable]
    exact tsum_le_tsum fun k => hchange (i+k)
  have hdiff (i : ℕ) : volume (S i ∆ K) < ⊤ := (bound i).trans_lt ENNReal.ofReal_lt_top
  have left_cover (i : ℕ) : S i ⊆ K ∪ (S i ∆ K) := by
    intro x hx
    simp only [mem_union, mem_symmDiff]
    tauto
  have right_cover (i : ℕ) : K ⊆ S i ∪ (S i ∆ K) := by
    intro x hx
    simp only [mem_union, mem_symmDiff]
    tauto
  have hfin : volume K < ⊤ := (measure_mono (right_cover 0)).trans_lt
    (measure_union_lt_top (hs 0).measure_lt_top (hdiff 0))
  have hlim : Tendsto (fun i => volume.real (S i ∆ K)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => measureReal_nonneg)
      (g := fun i : ℕ => (1/2 : ℝ)^i * 2)
    · intro i
      simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1/2 : ℝ)^i * 2)]
        using ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound i)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_const 2
  refine ⟨K, hK, hfin.ne, ?_, hlim, ?_⟩
  · intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨m+0, mem_iInter.mp hm 0⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hlim
    intro i
    have h₁ := (measureReal_mono (left_cover i)
      (measure_union_lt_top hfin (hdiff i)).ne).trans (measureReal_union_le _ _)
    have h₂ := (measureReal_mono (right_cover i)
      (measure_union_lt_top (hs i).measure_lt_top (hdiff i)).ne).trans (measureReal_union_le _ _)
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩

private def shiftPre (u : A → ℝ) (E : Set (A → ℝ)) : Set (A → ℝ) :=
  (fun y => u + y) ⁻¹' E

omit [Fintype A] in
private theorem shiftPre_compact (u : A → ℝ) {C : Set (A → ℝ)} (hc : IsCompact C) :
    IsCompact (shiftPre u C) :=
  (Homeomorph.addLeft u).isCompact_preimage.mpr hc

private theorem shiftPre_diff_real (u : A → ℝ) (E F : Set (A → ℝ)) :
    volume.real (shiftPre u E ∆ shiftPre u F) = volume.real (E ∆ F) := by
  rw [shiftPre, shiftPre, ← preimage_symmDiff, measureReal_def, measure_preimage_add]
  rfl

private theorem compact_shift_limit {C : Set (A → ℝ)} (hc : IsCompact C)
    {v : ℕ → A → ℝ} {w : A → ℝ} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun i => volume.real (shiftPre (v i) C ∆ shiftPre w C)) atTop (𝓝 0) := by
  apply compact_symmDiff volume (shiftPre_compact w hc) (fun i => shiftPre_compact (v i) hc)
  · intro U hU hu
    obtain ⟨δ, hδ, hsub⟩ := (shiftPre_compact w hc).exists_thickening_subset_open hU hu
    filter_upwards [Metric.tendsto_nhds.mp hv δ hδ] with i hi
    intro x hx
    apply hsub
    refine Metric.mem_thickening_iff.mpr ⟨-w + (v i + x), ?_, ?_⟩
    · change w + (-w + (v i + x)) ∈ C
      simpa using (show v i + x ∈ C from hx)
    · rw [dist_eq_norm] at hi ⊢
      rwa [show x - (-w + (v i + x)) = -(v i - w) by abel, norm_neg]
  · simpa only [shiftPre, measureReal_def, measure_preimage_add] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (volume C).toReal) atTop (𝓝 (volume C).toReal))

/-- Translation by convergent vectors preserves convergence in symmetric-difference measure. -/
theorem translated_limit {K : Set (A → ℝ)} (hK : MeasurableSet K) (hf : volume K ≠ ⊤)
    {S : ℕ → Set (A → ℝ)} (hs : ∀ i, IsCompact (S i))
    (hd : Tendsto (fun i => volume.real (S i ∆ K)) atTop (𝓝 0))
    {v : ℕ → A → ℝ} {w : A → ℝ} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun i => volume.real (((fun y => v i + y) ⁻¹' S i) ∆
      ((fun y => w + y) ⁻¹' K))) atTop (𝓝 0) := by
  change Tendsto (fun i => volume.real (shiftPre (v i) (S i) ∆ shiftPre w K)) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < ε / 4 := by positivity
  obtain ⟨C, hCK, hc, hsmall⟩ := hK.exists_isCompact_sdiff_lt hf (ENNReal.ofReal_pos.mpr hpos).ne'
  have hKC : volume.real (K ∆ C) < ε / 4 := by
    rw [Set.symmDiff_def, sdiff_eq_empty.mpr hCK, union_empty]
    exact ENNReal.toReal_lt_of_lt_ofReal hsmall
  have hCK' : volume.real (C ∆ K) < ε / 4 := by rwa [symmDiff_comm]
  filter_upwards [hd.eventually_lt_const hpos, (compact_shift_limit hc hv).eventually_lt_const hpos]
    with i hi hmove
  have hS := (hs i).measure_lt_top (μ := volume)
  have hSC := (shiftPre_compact (v i) (hs i)).measure_lt_top (μ := volume)
  have h₁ := measureReal_symmDiff_le (μ := volume) (s := shiftPre (v i) (S i))
    (t := shiftPre (v i) C) (shiftPre w K) hSC.ne (shiftPre_compact _ hc).measure_lt_top.ne
  have h₂ := measureReal_symmDiff_le (μ := volume) (s := shiftPre (v i) C)
    (t := shiftPre w C) (shiftPre w K) (shiftPre_compact _ hc).measure_lt_top.ne
      (shiftPre_compact _ hc).measure_lt_top.ne
  have h₃ := measureReal_symmDiff_le (μ := volume) (s := S i) (t := K) C hS.ne hf
  rw [shiftPre_diff_real] at h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

end Price.Directive
