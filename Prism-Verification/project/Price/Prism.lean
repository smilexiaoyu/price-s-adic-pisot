import Price.Aligned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Volumes of frequency prisms over letter tiles -/
open Set MeasureTheory Matrix
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

def prism (f : A → ℝ) (K : Set (A → ℝ)) : Set (A → ℝ) :=
  {u | ∃ v ∈ K, ∃ t ∈ Set.Icc (0 : ℝ) 1, u = v + t • f}

def tileVol (f : A → ℝ) (x : space σ s) (i : A) : ℝ :=
  volume.real (prism f (tile f x i))

theorem PRIC.prism_compact (h : PRIC σ n l) (x : space σ s) (i : A) :
    IsCompact (prism (h.freq s) (tile (h.freq s) x i)) := by
  let K := tile (h.freq s) x i
  let F := fun z : (A → ℝ) × ℝ => z.1 + z.2 • h.freq s
  have hc : Continuous F := continuous_fst.add (continuous_snd.smul continuous_const)
  have he : prism (h.freq s) K = F '' (K ×ˢ Icc 0 1) := by
    ext u
    constructor
    · rintro ⟨v, hv, t, ht, rfl⟩
      exact ⟨(v,t), ⟨hv,ht⟩, rfl⟩
    · rintro ⟨⟨v,t⟩, ⟨hv, ht⟩, rfl⟩
      exact ⟨v, hv, t, ht, rfl⟩
  rw [he]
  exact ((h.compact_tile x i).prod isCompact_Icc).image hc

/-- Ambient extension of the transverse map. Each column gains the fine frequency. -/
def prismMatrix (f : A → ℝ) (φ : Rule A) : Matrix A A ℝ :=
  Matrix.of fun i j => project f (φ j) i + f i

/-- Compatibility sends the coarse frequency to the fine frequency times the scale. -/
private theorem PRIC.incidence_freq (h : PRIC σ n l) (s m : ℕ) :
    ((Int.castRingHom ℝ).mapMatrix (mat σ s m)) *ᵥ h.freq (s+m) =
      scale (block σ s m) (h.freq (s+m)) • h.freq s := by
  funext i
  change (∑ j, num i (block σ s m j) * h.freq (s+m) j) = _ * h.freq s i
  conv_rhs => rw [h.compatible s m]
  exact (mul_div_cancel₀ _ (h.scale_pos m (h.freq_spec (s+m))).ne').symm

/-- The rank-one correction divides the absolute determinant by the block scale. -/
theorem PRIC.abs_det_prismMatrix (h : PRIC σ n l) (s m : ℕ) :
    |(prismMatrix (h.freq s) (block σ s m)).det| =
      (scale (block σ s m) (h.freq (s+m)))⁻¹ := by
  let φ := block σ s m
  let f := h.freq s
  let g := h.freq (s+m)
  let L := scale φ g
  let M := (Int.castRingHom ℝ).mapMatrix (mat σ s m)
  let q := fun j => (1 - ((φ j).length : ℝ)) / L
  have hL : 0 < L := h.scale_pos m (h.freq_spec (s+m))
  have hMg : M *ᵥ g = L • f := h.incidence_freq s m
  have factor : prismMatrix f φ = M * (1 + vecMulVec g q) := by
    rw [mul_add, mul_one, mul_vecMulVec, hMg]
    ext i j
    change num i (φ j) - ((φ j).length : ℝ) * f i + f i =
      num i (φ j) + (L * f i) * ((1 - ((φ j).length : ℝ)) / L)
    field_simp [hL.ne']
    ring
  have outer : vecMulVec g q = replicateCol Unit g * replicateRow Unit q := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec]
  have hdot : q ⬝ᵥ g = (1 - L) / L := by
    unfold dotProduct
    calc
      _ = (∑ j, (g j - ((φ j).length : ℝ) * g j)) / L := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by dsimp [q]; ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, show ∑ j, g j = 1 from h.freq_sum (h.freq_spec _)]
        rfl
  have hM : |M.det| = 1 := by
    change |((Int.castRingHom ℝ).mapMatrix (mat σ s m)).det| = 1
    rw [← RingHom.map_det]
    rcases Int.isUnit_iff.mp (h.unit_det s m) with hp | hn <;> simp [*]
  change |(prismMatrix f φ).det| = L⁻¹
  rw [factor, det_mul, outer, det_one_add_replicateCol_mul_replicateRow, hdot, abs_mul, hM,
    one_mul, show 1 + (1 - L) / L = L⁻¹ by field_simp [hL.ne']; ring,
    abs_of_pos (inv_pos.mpr hL)]

/-- Every translated ambient image has the same reciprocal-scale Jacobian. -/
theorem PRIC.prism_image_volume (h : PRIC σ n l) (s m : ℕ) (b : A → ℝ)
    (K : Set (A → ℝ)) :
    volume.real ((fun u => b + (prismMatrix (h.freq s) (block σ s m)) *ᵥ u) '' K) =
      (scale (block σ s m) (h.freq (s+m)))⁻¹ * volume.real K := by
  let T := prismMatrix (h.freq s) (block σ s m)
  change volume.real ((fun u => b + T.toLin' u) '' K) = _
  rw [← image_image (fun v => b + v) (⇑T.toLin') K, image_add_left, Measure.real_def, measure_preimage_add,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), h.abs_det_prismMatrix]
  rfl

theorem PRIC.tile_zero_sum (h : PRIC σ n l) (x : space σ s) (i : A)
    {v : A → ℝ} (hv : v ∈ tile (h.freq s) x i) : ∑ a, v a = 0 := by
  have hc : IsClosed {z : A → ℝ | ∑ a, z a = 0} :=
    isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
  apply (closure_minimal (t := {z : A → ℝ | ∑ a, z a = 0}) _ hc :
    tile (h.freq s) x i ⊆ _) hv
  rintro _ ⟨k, _, rfl⟩
  exact h.zero_sum s (window x.val 0 k)

/-- The ambient matrix adds the sum of the input coordinates in the frequency direction. -/
private theorem prismMatrix_action (f : A → ℝ) (φ : Rule A) (v : A → ℝ) :
    (prismMatrix f φ) *ᵥ v = transverse f φ v + (∑ j, v j) • f := by
  funext i
  change (∑ j, (project f (φ j) i + f i) * v j) =
    (∑ j, project f (φ j) i * v j) + (∑ j, v j) * f i
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_comm (f i)]

private theorem PRIC.prismMatrix_freq (h : PRIC σ n l) (s m : ℕ) :
    (prismMatrix (h.freq s) (block σ s m)) *ᵥ h.freq (s+m) = h.freq s := by
  let φ := block σ s m
  let f := h.freq s
  let g := h.freq (s+m)
  funext i
  have he := congrFun (h.incidence_freq s m) i
  change (∑ j, num i (φ j) * g j) = scale φ g * f i at he
  change (∑ j, (num i (φ j) - ((φ j).length : ℝ) * f i + f i) * g j) = f i
  calc
    _ = (∑ j, num i (φ j) * g j) - (scale φ g) * f i + (∑ j, g j) * f i := by
      simp only [scale, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [he, sub_self, zero_add, show ∑ j, g j = 1 from h.freq_sum (h.freq_spec _),
                  one_mul]

private theorem PRIC.prismMatrix_layer (h : PRIC σ n l) (m : ℕ) (y : space σ (s+m))
    (j : A) {v : A → ℝ} (hv : v ∈ tile (h.freq (s+m)) y j) (t : ℝ) :
    (prismMatrix (h.freq s) (block σ s m)) *ᵥ (v + t • h.freq (s+m)) =
      transverse (h.freq s) (block σ s m) v + t • h.freq s := by
  rw [mulVec_add, mulVec_smul, h.prismMatrix_freq, prismMatrix_action, h.tile_zero_sum y j hv,
    zero_smul, add_zero]

/-- The union indexed by the occurrences of a letter in one word. -/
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

variable [TopologicalSpace A] [DiscreteTopology A]

/-- Each occurrence in the aligned tile equation contributes one translated coarse prism. -/
theorem PRIC.prism_equation (h : PRIC σ n l) (m : ℕ) (x : space σ s)
    (y : space σ (s+m)) (hx : Aligned x) (hy : Aligned y) (i : A) (u : A → ℝ) :
    u ∈ prism (h.freq s) (tile (h.freq s) x i) ↔
      ∃ (j : A) (p t : List A) (w : A → ℝ), block σ s m j = p ++ i :: t ∧
        w ∈ prism (h.freq (s+m)) (tile (h.freq (s+m)) y j) ∧
        u = project (h.freq s) p + (prismMatrix (h.freq s) (block σ s m)) *ᵥ w := by
  constructor
  · rintro ⟨z, hz, r, hr, rfl⟩
    obtain ⟨j, p, t, v, hs, hv, rfl⟩ := (h.tile_equation m x y hx hy i z).1 hz
    exact ⟨j, p, t, v + r • h.freq (s+m), hs, ⟨v, hv, r, hr, rfl⟩,
      by rw [h.prismMatrix_layer m y j hv, add_assoc]⟩
  · rintro ⟨j, p, t, _, hs, ⟨v, hv, r, hr, rfl⟩, rfl⟩
    refine ⟨_, (h.tile_equation m x y hx hy i _).2 ⟨j, p, t, v, hs, hv, rfl⟩, r, hr, ?_⟩
    rw [h.prismMatrix_layer m y j hv, add_assoc]

theorem PRIC.volume_step (h : PRIC σ n l) (m : ℕ) (x : space σ s)
    (y : space σ (s+m)) (hx : Aligned x) (hy : Aligned y) (i : A) :
    tileVol (h.freq s) x i * scale (block σ s m) (h.freq (s+m)) ≤
      ∑ j, num i (block σ s m j) * tileVol (h.freq (s+m)) y j := by
  let φ := block σ s m
  let f := h.freq s
  let g := h.freq (s+m)
  let L := scale φ g
  let F := fun (j : A) (p : List A) =>
    (fun w => project f p + (prismMatrix f φ) *ᵥ w) '' prism g (tile g y j)
  have cover : prism f (tile f x i) = ⋃ j, occurrenceUnion i (φ j) (F j) := by
    ext u
    rw [h.prism_equation m x y hx hy i, mem_iUnion]
    constructor
    · rintro ⟨j, p, t, w, hs, hw, he⟩
      exact ⟨j, p, t, hs, w, hw, he.symm⟩
    · rintro ⟨j, p, t, hs, w, hw, he⟩
      exact ⟨j, p, t, w, hs, hw, he.symm⟩
  have piece (j : A) (p : List A) : volume.real (F j p) = L⁻¹ * tileVol g y j :=
    h.prism_image_volume s m (project f p) (prism g (tile g y j))
  apply (le_div_iff₀ (h.scale_pos m (h.freq_spec (s+m)))).mp
  calc
    tileVol f x i = volume.real (⋃ j, occurrenceUnion i (φ j) (F j)) := congrArg volume.real cover
    _ ≤ ∑ j, volume.real (occurrenceUnion i (φ j) (F j)) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j, ((φ j).count i : ℝ) * (L⁻¹ * tileVol g y j) :=
      Finset.sum_le_sum fun j _ => occurrenceUnion_volume_le i (φ j) (F j) _ (piece j)
    _ = (∑ j, num i (φ j) * tileVol g y j) / L := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [num, counts, Int.cast_natCast, div_eq_mul_inv]
      ring

end Price.Directive
