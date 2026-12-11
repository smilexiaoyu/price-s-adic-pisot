import Price.Volume

/-! # Disjoint occurrences and inflation of jointly marked edges -/
open Set MeasureTheory Matrix
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ}

/-- The translated prism associated to a parent letter and an occurrence prefix. -/
def PRIC.piece (h : PRIC σ n l) (s m : ℕ) (j : A) (p : List A) : Set (A → ℝ) :=
  (fun w => project (h.freq s) p + (prismMatrix (h.freq s) (block σ s m)) *ᵥ w) ''
    h.band (s+m) j

/-- Prefixes immediately preceding the specified letter, in word order. -/
private def occPrefixes (i : A) : List A → List (List A)
  | [] => []
  | a :: v =>
    let rest := (occPrefixes i v).map (List.cons a)
    if a = i then [] :: rest else rest

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] in
private theorem occPrefixes_length (i : A) (v : List A) :
    (occPrefixes i v).length = v.count i := by
  induction v with
  | nil => simp [occPrefixes]
  | cons a v ih => by_cases ha : a = i <;> simp [occPrefixes, ha, ih]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] in
private theorem mem_occPrefixes (i : A) (v p : List A) :
    p ∈ occPrefixes i v ↔ ∃ t, v = p ++ i :: t := by
  induction v generalizing p with
  | nil => simp [occPrefixes]
  | cons a v ih =>
    cases p with
    | nil => by_cases ha : a = i <;> simp [occPrefixes, ha]
    | cons b p =>
      by_cases ha : a = i <;>
        simp [occPrefixes, ha, List.mem_map, List.cons.injEq, ih] <;> tauto

omit [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
/-- Removing a second member from one member leaves the union unchanged. Equality
in the finite union bound therefore forces their overlap to have zero volume. -/
private theorem null_inter_of_exact_union {ι : Type*} [Fintype ι]
    (F : ι → Set (A → ℝ)) (hc : ∀ a, IsCompact (F a))
    (he : volume.real (⋃ a, F a) = ∑ a, volume.real (F a))
    (a b : ι) (hab : a ≠ b) : volume (F a ∩ F b) = 0 := by
  classical
  let G := fun c => if c = a then F a \ F b else F c
  have hs (c) : G c ⊆ F c := by
    by_cases hca : c = a
    · subst c; simp [G]
    · simp [G, hca]
  have hu : (⋃ c, G c) = ⋃ c, F c := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c, hx⟩
      exact ⟨c, hs c hx⟩
    · rintro ⟨c, hx⟩
      by_cases hca : c = a
      · subst c
        by_cases hb : x ∈ F b
        · exact ⟨b, by simpa [G, hab.symm] using hb⟩
        · exact ⟨a, by simpa [G] using And.intro hx hb⟩
      · exact ⟨c, by simpa [G, hca] using hx⟩
  have hle (c) : volume.real (G c) ≤ volume.real (F c) :=
    measureReal_mono (hs c) (hc c).measure_lt_top.ne
  have hsum : (∑ c, volume.real (G c)) = ∑ c, volume.real (F c) := by
    apply le_antisymm (Finset.sum_le_sum fun c _ => hle c)
    rw [← he, ← hu]
    exact measureReal_iUnion_fintype_le _
  have ha := (Finset.sum_eq_sum_iff_of_le (fun c _ => hle c)).mp hsum a (Finset.mem_univ a)
  simp [G] at ha
  have hd := measureReal_sdiff_add_inter (μ := volume) (s := F a)
    (hc b).isClosed.measurableSet (hc a).measure_lt_top.ne
  rw [ha] at hd
  apply (measureReal_eq_zero_iff (measure_ne_top_of_subset inter_subset_left
    (hc a).measure_lt_top.ne)).mp
  linarith

/-- Different occurrences of a given letter give pieces with null intersection. -/
theorem PRIC.disjoint_occurrences (h : PRIC σ n l) (s m : ℕ) (i j k : A) (p q t u : List A)
    (hj : block σ s m j = p ++ i :: t) (hk : block σ s m k = q ++ i :: u)
    (hne : j ≠ k ∨ p ≠ q) :
    volume (h.piece s m j p ∩ h.piece s m k q) = 0 := by
  classical
  let words := fun a => occPrefixes i (block σ s m a)
  let I := (a : A) × Fin (words a).length
  let pref := fun e : I => (words e.1).get e.2
  let F := fun e : I => h.piece s m e.1 (pref e)
  have hc (e : I) : IsCompact (F e) := by
    apply (h.band_compact (s+m) e.1).image
    exact continuous_const.add ((prismMatrix (h.freq s) (block σ s m)).toLin'.continuous_of_finiteDimensional)
  have cover : h.band s i = ⋃ e, F e := by
    ext x
    rw [PRIC.band, h.prism_equation m _ (h.origin (s+m)) (h.origin_spec s) (h.origin_spec _),
      mem_iUnion]
    constructor
    · rintro ⟨a, v, r, y, hv, hy, rfl⟩
      obtain ⟨d, hd⟩ := List.mem_iff_get.mp ((mem_occPrefixes i _ v).2 ⟨r, hv⟩)
      exact ⟨⟨a,d⟩, y, hy, by change project _ ((occPrefixes i _).get d) + _ = _; rw [hd]⟩
    · rintro ⟨⟨a,d⟩, y, hy, rfl⟩
      obtain ⟨r, hr⟩ := (mem_occPrefixes i _ _).1 ((words a).get_mem d)
      exact ⟨a, _, r, y, hr, hy, rfl⟩
  let L := scale (block σ s m) (h.freq (s+m))
  have hL : 0 < L := h.scale_pos m (h.freq_spec _)
  have vol (e : I) : volume.real (F e) = L⁻¹ * volume.real (h.band (s+m) e.1) :=
    h.prism_image_volume s m _ _
  have he := h.exact_volume_step s m _ _ (h.origin_spec s) (h.origin_spec (s+m)) i
  change volume.real (h.band s i) * L =
    ∑ a, num i (block σ s m a) * volume.real (h.band (s+m) a) at he
  have total : volume.real (⋃ e, F e) = ∑ e, volume.real (F e) := by
    rw [← eq_div_iff hL.ne'] at he
    rw [← cover]
    rw [he, Finset.sum_div]
    simp only [vol]
    rw [Fintype.sum_sigma (fun e : (a : A) × Fin (words a).length =>
      L⁻¹ * volume.real (h.band (s+m) e.1))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, words, occPrefixes_length, num, counts, Int.cast_natCast, div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intro a _
    ring
  obtain ⟨d, hd⟩ := List.mem_iff_get.mp ((mem_occPrefixes i _ p).2 ⟨t,hj⟩)
  obtain ⟨e, he'⟩ := List.mem_iff_get.mp ((mem_occPrefixes i _ q).2 ⟨u,hk⟩)
  let a : I := ⟨j,d⟩
  let b : I := ⟨k,e⟩
  have ha : pref a = p := hd
  have hb : pref b = q := he'
  have hab : a ≠ b := fun eq => hne.elim (fun ne => ne (congrArg Sigma.fst eq))
    (fun ne => ne (ha.symm.trans ((congrArg pref eq).trans hb)))
  simpa only [F, ha, hb, a, b] using null_inter_of_exact_union F hc total a b hab

/-- Projection of a signed lattice displacement along a normalized frequency. -/
def piVec (f : A → ℝ) (z : A → ℤ) : A → ℝ :=
  fun i => (z i : ℝ) - (∑ a, (z a : ℝ)) * f i

omit [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
theorem piVec_add (f : A → ℝ) (z w : A → ℤ) :
    piVec f (z + w) = piVec f z + piVec f w := by
  funext i
  simp only [piVec, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib]
  ring

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem piVec_counts (f : A → ℝ) (p : List A) : piVec f (counts p) = project f p := by
  funext i
  simp only [piVec, ← Int.cast_sum, sum_counts, Int.cast_natCast, project, num]

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- Inflation commutes with projection of arbitrary signed lattice displacements. -/
theorem PRIC.prismMatrix_piVec (h : PRIC σ n l) (s m : ℕ) (z : A → ℤ) :
    prismMatrix (h.freq s) (block σ s m) *ᵥ piVec (h.freq (s+m)) z =
      piVec (h.freq s) (mat σ s m *ᵥ z) := by
  let φ := block σ s m
  let f := h.freq s
  let g := h.freq (s+m)
  let T := prismMatrix f φ
  have action (v : A → ℝ) (i : A) : (T *ᵥ v) i =
      (∑ j, num i (φ j) * v j) - (∑ j, (φ j).length * v j) * f i +
      (∑ j, v j) * f i := by
    change (∑ j, (num i (φ j) - (φ j).length * f i + f i) * v j) = _
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hg : T *ᵥ g = f := by
    funext i
    have hf : f i * scale φ g = ∑ j, num i (φ j) * g j :=
      (eq_div_iff (h.scale_pos m (h.freq_spec (s+m))).ne').mp (congrFun (h.compatible s m) i)
    rw [action, ← hf, show ∑ j, g j = 1 from h.freq_sum (h.freq_spec _)]
    change f i * scale φ g - scale φ g * f i + 1 * f i = _
    ring
  let v := fun j => (z j : ℝ)
  change T *ᵥ (v - (∑ j, v j) • g) = _
  rw [mulVec_sub, mulVec_smul, hg]
  funext i
  have hlen := congrArg (Int.cast : ℤ → ℝ) (sizes_height (mat σ s m) z)
  simp only [sizes_mat, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hlen
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, action, piVec, hlen]
  rw [add_sub_cancel_right]
  congr 1
  change (∑ j, (counts (φ j) i : ℝ) * z j) = ((∑ j, counts (φ j) i * z j : ℤ) : ℝ)
  simp

/-- Jointly marked distinct parent edges at positive phase volume cannot
produce the same child start with the same child letter. -/
theorem PRIC.no_coincident_child (h : PRIC σ n l) (s m : ℕ) (z w : A → ℤ)
    (i j k : A) (p q t u : List A)
    (hj : block σ s m j = p ++ i :: t) (hk : block σ s m k = q ++ i :: u)
    (hne : z ≠ w ∨ j ≠ k)
    (hpos : 0 < volume ({y | piVec (h.freq (s+m)) z + y ∈ h.band (s+m) j} ∩
      {y | piVec (h.freq (s+m)) w + y ∈ h.band (s+m) k})) :
    mat σ s m *ᵥ z + counts p ≠ mat σ s m *ᵥ w + counts q := by
  intro he
  have hocc : j ≠ k ∨ p ≠ q := by
    by_contra! same
    obtain ⟨rfl, rfl⟩ := same
    have hv := add_right_cancel he
    have hinv := congrArg (fun v => (mat σ s m)⁻¹ *ᵥ v) hv
    simp only [mulVec_mulVec, nonsing_inv_mul _ (h.unit_det s m), one_mulVec] at hinv
    exact hne.elim (fun hz => hz hinv) (fun hj => hj rfl)
  let f := h.freq s
  let g := h.freq (s+m)
  let T := prismMatrix f (block σ s m)
  let K := {y | piVec g z + y ∈ h.band (s+m) j} ∩ {y | piVec g w + y ∈ h.band (s+m) k}
  let b := piVec f (mat σ s m *ᵥ z + counts p)
  have mem_piece (v : A → ℤ) (a : A) (r : List A) (y : A → ℝ)
      (hm : piVec g v + y ∈ h.band (s+m) a) :
      piVec f (mat σ s m *ᵥ v + counts r) + T *ᵥ y ∈ h.piece s m a r := by
    refine ⟨piVec g v + y, hm, ?_⟩
    change project f r + T *ᵥ (piVec g v + y) = _
    rw [mulVec_add, h.prismMatrix_piVec s m v, piVec_add, piVec_counts]
    abel
  have sub : (fun y => b + T *ᵥ y) '' K ⊆ h.piece s m j p ∩ h.piece s m k q := by
    rintro _ ⟨y, ⟨hz, hw⟩, rfl⟩
    refine ⟨mem_piece z j p y hz, ?_⟩
    dsimp only [b]
    rw [he]
    exact mem_piece w k q y hw
  have null := measure_mono_null sub (h.disjoint_occurrences s m i j k p q t u hj hk hocc)
  have zero : volume.real ((fun y => b + T *ᵥ y) '' K) = 0 := by
    simp only [Measure.real_def, null, ENNReal.toReal_zero]
  rw [h.prism_image_volume s m b K] at zero
  have hK : volume K ≠ ⊤ := by
    have hsub : K ⊆ (fun y => piVec g z + y) ⁻¹' h.band (s+m) j := inter_subset_left
    apply measure_ne_top_of_subset hsub
    rw [measure_preimage_add]
    exact (h.band_compact (s+m) j).measure_lt_top.ne
  apply hpos.ne'
  exact (measureReal_eq_zero_iff hK).mp
    ((mul_eq_zero.mp zero).resolve_left (inv_ne_zero (h.scale_pos m (h.freq_spec _)).ne'))

end Price.Directive
