import Price.Approximate

/-! # Comparing the two base markings on a positive set of phases -/
open Matrix Filter Topology Set MeasureTheory Finset
open scoped symmDiff
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

def displacement (σ : Seq A) (h : PRIC σ a b) (r : ℕ) (v : A → ℤ) : A → ℝ :=
  piVec (h.freq 0) (mat σ 0 r *ᵥ v)

def shiftedBand (h : PRIC σ a b) (r : ℕ) (v : A → ℤ) (i : A) :=
  (fun y => displacement σ h r v + y) ⁻¹' h.band 0 i

theorem shifted_compact (h : PRIC σ a b) (r : ℕ) (v : A → ℤ) (i : A) :
    IsCompact (shiftedBand h r v i) :=
  (Homeomorph.addLeft _).isCompact_preimage.mpr (h.band_compact 0 i)

private theorem band_error (h : PRIC σ a b) (v : A → ℤ) (i : A) :
    Tendsto (fun r => volume.real (shiftedBand h r v i ∆ h.band 0 i)) atTop (𝓝 0) := by
  have hd : Tendsto (fun r => displacement σ h r v) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [displacement,piVec,Int.cast_sum,mul_comm,Pi.zero_apply] using h.signed_limit 0 v j
  have hb := h.band_compact 0 i
  have he : Tendsto (fun _ : ℕ => volume.real (h.band 0 i ∆ h.band 0 i)) atTop (𝓝 0) := by
    simp
  simpa only [zero_add,Set.preimage_id',shiftedBand] using translated_limit hb.isClosed.measurableSet
    hb.measure_lt_top.ne (fun _ => hb) he hd

def baseError (h : PRIC σ a b) (r : ℕ) (u v : A → ℤ) (i : A) :=
  shiftedBand h r u i ∆ shiftedBand h r v i

theorem error_finite (h : PRIC σ a b) (r : ℕ) (u v : A → ℤ) (i : A) :
    volume (baseError h r u v i) ≠ ⊤ :=
  measure_ne_top_of_subset (symmDiff_subset_union ..) (measure_union_ne_top
    (shifted_compact h r u i).measure_lt_top.ne (shifted_compact h r v i).measure_lt_top.ne)

theorem error_vanishes (h : PRIC σ a b) (u v : A → ℤ) (i : A) :
    Tendsto (fun r => volume.real (baseError h r u v i)) atTop (𝓝 0) := by
  have ht := (band_error h u i).add (band_error h v i)
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ => measureReal_nonneg
  intro r
  dsimp only
  rw [symmDiff_comm (shiftedBand h r v i)]
  exact measureReal_symmDiff_le (s := shiftedBand h r u i) (t := h.band 0 i) (shiftedBand h r v i) (shifted_compact h _ _ _).measure_lt_top.ne
    (h.band_compact _ _).measure_lt_top.ne

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem scale_le_total (h : PRIC σ a b) (m : ℕ) :
    scale (block σ 0 m) (h.freq m) ≤ total (mat σ 0 m) := by
  unfold scale total
  apply sum_le_sum
  intro i _
  rw [sizes_mat,Int.cast_natCast]
  have hi : h.freq m i ≤ 1 := by
    rw [← h.freq_sum (h.freq_spec m)]
    exact single_le_sum (fun j _ => (h.freq_pos m j).le) (mem_univ i)
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hi

def probePoint (h : PRIC σ a b) (m : ℕ) (x : A → ℤ) (y : A → ℝ) :=
  piVec (h.freq 0) x + (prismMatrix (h.freq 0) (block σ 0 m)) *ᵥ y

/-- Each surviving edge detects a translated discrepancy. Disjoint probes
convert the fine count directly into a base-volume estimate. -/
theorem LimitSystem.probe_bound (L : LimitSystem h) (r : ℕ) (C : Chain A)
    (u v : A → ℤ) (E : Set (A → ℝ)) (hE : IsCompact E)
    (hsep : ∀ e ∈ L.inflation.supp r C, ∀ d ∈ L.inflation.supp r C,
      ∀ x ∈ E, ∀ y ∈ E, probePoint h (L.cut r) e.1 x = probePoint h (L.cut r) d.1 y →
        e.1 = d.1)
    (hbad : ∀ e ∈ L.inflation.supp r C, L.inflation.val r C e ≠ 0 →
      |L.inflation.val r C e| ≤ (total (mat σ 0 (L.cut r)))⁻¹ ∧
      ∀ x ∈ E, probePoint h (L.cut r) e.1 x ∈ baseError h (L.cut r) u v e.2) :
    L.inflation.mass r C * volume.real E ≤
      ∑ i, volume.real (baseError h (L.cut r) u v i) := by
  classical
  let S := (L.inflation.supp r C).filter fun e => L.inflation.val r C e ≠ 0
  let P (e : Edge A) := probePoint h (L.cut r) e.1 '' E
  have hp (e : Edge A) : IsCompact (P e) := by
    apply hE.image
    apply continuous_const.add
    exact (prismMatrix (h.freq 0) (block σ 0 (L.cut r))).toLin'.continuous_of_finiteDimensional
  have heq : L.inflation.mass r C = ∑ e ∈ S, |L.inflation.val r C e| := by
    unfold Inflation.mass
    symm
    exact sum_filter_of_ne (fun e _ he hn => he (by simp [hn]))
  rw [heq,Finset.sum_mul,← Finset.sum_fiberwise S Prod.snd]
  apply sum_le_sum
  intro i _
  let I := S.filter (fun e => e.2 = i)
  have hmem (e : Edge A) (he : e ∈ I) :
      (e ∈ L.inflation.supp r C ∧ L.inflation.val r C e ≠ 0) ∧ e.2 = i :=
    ⟨mem_filter.mp (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have hd : (I : Set (Edge A)).PairwiseDisjoint P := by
    rw [Set.pairwiseDisjoint_iff]
    rintro e he d hd ⟨_,⟨x,hx,rfl⟩,⟨y,hy,hxy⟩⟩
    exact Prod.ext (hsep e (hmem e he).1.1 d (hmem d hd).1.1 x hx y hy hxy.symm)
      ((hmem e he).2.trans (hmem d hd).2.symm)
  have hi : (⋃ e ∈ I, P e) ⊆ baseError h (L.cut r) u v i := by
    apply iUnion₂_subset
    intro e he
    obtain ⟨⟨ha,hb⟩,hc⟩ := hmem e he
    rw [← hc]
    exact Set.image_subset_iff.mpr (hbad e ha hb).2
  apply le_trans _ (measureReal_mono hi (error_finite h (L.cut r) u v i))
  rw [measureReal_biUnion_finset hd (fun e _ => (hp e).isClosed.measurableSet)
    (fun e _ => (hp e).measure_lt_top.ne)]
  apply sum_le_sum
  intro e he
  obtain ⟨⟨ha,hb⟩,_⟩ := hmem e he
  unfold P
  unfold probePoint
  rw [h.prism_image_volume,zero_add]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  apply (hbad e ha hb).1.trans
  apply inv_anti₀ _ (scale_le_total h _)
  exact h.scale_pos _ (by rw [zero_add]; exact h.freq_spec _)

end Price.Directive
