import CommonMatrix.PrismGraph

open Matrix Finset Set MeasureTheory
open Price Price.Directive
noncomputable section
namespace CommonMatrix
variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Family A I}

theorem FrequencyData.scale_rule (d : FrequencyData F) (a : I) :
    scale (F.rule a) d.freq = d.β := by
  have hs (j : A) : ((F.rule a j).length : ℝ) = ∑ i, (F.matrix i j : ℝ) := by
    rw [← F.incidence_eq a]
    exact_mod_cast (sum_counts _).symm
  calc
    _ = ∑ j, ∑ i, (F.matrix i j : ℝ) * d.freq j := by simp [scale, hs, Finset.sum_mul]
    _ = ∑ i, d.β * d.freq i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => congrFun d.eigen i
    _ = _ := by rw [← Finset.mul_sum, d.normalized, mul_one]

theorem FrequencyData.affine_volume [Fintype I] [Nonempty I] (d : FrequencyData F)
    (a : I) (p : List A) (K : Set (A → ℝ)) :
    volume.real (affine d a p '' K) = d.β⁻¹ * volume.real K := by
  let u : ℕ → I := fun _ => a
  obtain ⟨n,l,H⟩ := d.family.recurrent_pric u (fun _ N => ⟨N,le_rfl, fun _ _ => rfl⟩)
  have he := H.prism_image_volume 0 1 (project d.freq p) K
  rw [← d.freq_eq H 0, ← d.freq_eq H (0+1), block_one_rule] at he
  unfold affine
  simpa only [u, d.scale_rule] using he

private def occurrenceUnion (i : A) (w : List A) (F : List A → Set (A → ℝ)) :
    Set (A → ℝ) := {u | ∃ p t, w = p ++ i :: t ∧ u ∈ F p}

omit [Fintype A] in
private theorem occurrenceUnion_cons (i a : A) (w : List A) (F : List A → Set (A → ℝ)) :
    occurrenceUnion i (a :: w) F =
      (if a = i then F [] else ∅) ∪ occurrenceUnion i w (fun p => F (a :: p)) := by
  ext u
  constructor
  · rintro ⟨p, t, he, hu⟩
    cases p with
    | nil =>
      have hi : a = i := (List.cons.inj he).1
      exact Or.inl (by simpa [hi] using hu)
    | cons b p =>
      obtain ⟨rfl, ht⟩ := List.cons.inj he
      exact Or.inr ⟨p, t, ht, hu⟩
  · rintro (hu | ⟨p, t, ht, hu⟩)
    · split_ifs at hu with hi
      · exact ⟨[], w, by simp [hi], hu⟩
      · exact False.elim hu
    · exact ⟨a :: p, t, by simp [ht], hu⟩

private theorem occurrenceUnion_volume_le (i : A) (w : List A) (F : List A → Set (A → ℝ))
    (c : ℝ) (hF : ∀ p, volume.real (F p) = c) :
    volume.real (occurrenceUnion i w F) ≤ (w.count i : ℝ) * c := by
  induction w generalizing F with
  | nil =>
    have he : occurrenceUnion i [] F = ∅ := by ext u; simp [occurrenceUnion]
    simp [he]
  | cons a w ih =>
    rw [occurrenceUnion_cons]
    apply (measureReal_union_le _ _).trans
    have ht := ih (fun p => F (a :: p)) (fun p => hF (a :: p))
    by_cases hi : a = i
    · subst a
      simpa [hF, List.count_cons, add_mul, add_comm] using add_le_add_left ht c
    · simpa [hi, List.count_cons] using ht


variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace I] [T2Space I]
  [Fintype I] [Nonempty I]

theorem FrequencyData.mass_step (d : FrequencyData F) (w : ℕ → I) (i : A) :
    volume.real (d.fiber w i) ≤ d.β⁻¹ * ∑ j, (F.matrix i j : ℝ) * volume.real (d.fiber (leftShift w) j) := by
  let U (j : A) (p : List A) := affine d (w 0) p '' d.fiber (leftShift w) j
  have sub : d.fiber w i ⊆ ⋃ j, occurrenceUnion i (F.rule (w 0) j) (U j) := by
    intro z hz
    obtain ⟨j,p,⟨t,ht⟩,hm⟩ := d.fiber_step w i hz
    exact mem_iUnion.mpr ⟨j,p,t,ht,hm⟩
  have finiteU (j : A) : IsCompact (occurrenceUnion i (F.rule (w 0) j) (U j)) := by
    have he : occurrenceUnion i (F.rule (w 0) j) (U j) = ⋃ p ∈ prefixes (F.rule (w 0) j) i, U j p := by
      ext z
      simp [occurrenceUnion, prefixes]
    rw [he]
    apply (finite_prefixes _ _).isCompact_biUnion
    intro p _
    exact (d.fiber_compact _ j).image (continuous_const.add
      (prismMatrix d.freq (F.rule (w 0))).toLin'.continuous_of_finiteDimensional)
  calc
    _ ≤ volume.real (⋃ j, occurrenceUnion i (F.rule (w 0) j) (U j)) :=
      measureReal_mono sub (isCompact_iUnion finiteU).measure_lt_top.ne
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j, ((F.rule (w 0) j).count i : ℝ) * (d.β⁻¹ * volume.real (d.fiber (leftShift w) j)) :=
      Finset.sum_le_sum fun j _ => occurrenceUnion_volume_le _ _ _ _
        (fun p => d.affine_volume _ _ _)
    _ = _ := by
      rw [Finset.mul_sum, ← F.incidence_eq (w 0)]
      exact Finset.sum_congr rfl fun j _ => by simp [incidence, counts]; ring
end CommonMatrix
