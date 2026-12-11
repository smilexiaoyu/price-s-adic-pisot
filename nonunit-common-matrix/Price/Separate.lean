import Price.Frame

open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

/-- A lattice vector on the limiting frequency line vanishes. -/
private theorem LimitSystem.kernel_zero (L : LimitSystem h) (z : A → ℤ)
    (hz : piVec L.f z = 0) : z = 0 := by
  classical
  let _ : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp h.letters
  let t := ∑ k, z k
  funext i
  have hi : (z i : ℝ) - (t : ℝ) * L.f i = 0 := by
    simpa only [piVec, t, Int.cast_sum, Pi.zero_apply] using congrFun hz i
  let q (k : A) : ℤ := (if k = i then t else 0) - z i
  have hq : q = 0 := by
    apply L.generic.2.2
    simp only [q, Int.cast_sub, sub_mul, sum_sub_distrib, ← mul_sum,
      L.generic.2.1, mul_one]
    simp [ite_mul, apply_ite Int.cast, sub_eq_zero.mp hi]
  obtain ⟨j, hj⟩ := exists_ne i
  simpa [q, hj] using congrFun hq j

/-- On a finite set of lattice vectors, the positive limiting projection
lengths give one lower bound valid at all sufficiently late cuts. -/
private theorem LimitSystem.finite_gap (L : LimitSystem h) (S : Finset (A → ℤ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ r in atTop, ∀ z ∈ S,
      ‖piVec (h.freq (L.cut r)) z‖ < δ → z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, .of_forall (by simp)⟩
  | @insert z S _ ih =>
    obtain ⟨d, hd, hd₁, hS⟩ := ih
    by_cases hz : z = 0
    · refine ⟨d, hd, hd₁, ?_⟩
      filter_upwards [hS] with r hr
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact fun _ => hz
      · exact hr w hw
    have hp : 0 < ‖piVec L.f z‖ := norm_pos_iff.mpr (fun he => hz (L.kernel_zero z he))
    have ht : Tendsto (fun r => piVec (h.freq (L.cut r)) z) atTop (𝓝 (piVec L.f z)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_pi_nhds.mp L.frequency i))
    refine ⟨min d (‖piVec L.f z‖ / 2), lt_min hd (half_pos hp),
      (min_le_left ..).trans hd₁, ?_⟩
    filter_upwards [hS, ht.norm.eventually_const_lt (half_lt_self hp)] with r hr hzr
    intro w hw hw'
    rcases mem_insert.mp hw with rfl | hw
    · exact False.elim ((not_lt.mpr hzr.le) (hw'.trans_le (min_le_right ..)))
    · exact hr w hw (hw'.trans_le (min_le_left ..))

/-- Bounded normalized height and a projection of norm at most one put the
integral preimage in a fixed finite box. -/
private theorem LimitSystem.preimage_pool (L : LimitSystem h) (B : ℝ) :
    ∃ S : Finset (A → ℤ), ∀ᶠ r in atTop, ∀ z : A → ℤ,
      |ratio (mat σ 0 (L.cut r)) ⬝ᵥ (fun i => (z i : ℝ))| ≤ B →
      ‖piVec (h.freq (L.cut r)) z‖ ≤ 1 → z ∈ S := by
  classical
  let _ := h.alphabet
  let M r := mat σ 0 (L.cut r)
  let g r := ratio (M r)
  let f r := h.freq (L.cut r)
  let c := (L.g ⬝ᵥ L.f) / 2
  have hgf : 0 < L.g ⬝ᵥ L.f :=
    sum_pos (fun i _ => mul_pos (L.positive i) (L.generic.1 i)) univ_nonempty
  have hc : 0 < c := half_pos hgf
  have ht : Tendsto (fun r => g r ⬝ᵥ f r) atTop (𝓝 (L.g ⬝ᵥ L.f)) :=
    tendsto_finsetSum univ fun i _ =>
      (tendsto_pi_nhds.mp L.height i).mul (tendsto_pi_nhds.mp L.frequency i)
  obtain ⟨N, hN⟩ := exists_int_ge (1 + (B + 1) / c)
  let box := Set.univ.pi (fun _ : A => Set.Icc (-N) N)
  have hbox : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine ⟨hbox.toFinset, ?_⟩
  filter_upwards [ht.eventually_const_lt (half_lt_self hgf)] with r hr
  intro z hz hp
  let Z (i : A) := (z i : ℝ)
  let t := ∑ i, Z i
  let p := piVec (f r) z
  have gn (i : A) : 0 ≤ g r i := by
    apply div_nonneg _ (h.total_pos _).le
    rw [sizes_mat]
    positivity
  have gs : ∑ i, g r i = 1 := by
    change ∑ i, (sizes (M r) i : ℝ) / total (M r) = 1
    rw [← sum_div]
    exact div_self (h.total_pos _).ne'
  have hgp : |g r ⬝ᵥ p| ≤ 1 := calc
    _ ≤ ∑ i, |g r i * p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, g r i := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (gn i)]
      exact mul_le_of_le_one_right (gn i) ((norm_le_pi_norm p i).trans hp)
    _ = 1 := gs
  have he : t * (g r ⬝ᵥ f r) = g r ⬝ᵥ Z - g r ⬝ᵥ p := by
    change _ = g r ⬝ᵥ Z - g r ⬝ᵥ (Z - t • f r)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hsum : |t| ≤ (B + 1) / c := by
    apply (le_div_iff₀ hc).2
    calc
      _ ≤ |t| * (g r ⬝ᵥ f r) := mul_le_mul_of_nonneg_left hr.le (abs_nonneg _)
      _ = |g r ⬝ᵥ Z - g r ⬝ᵥ p| := by
        rw [← he, abs_mul, abs_of_pos (hc.trans hr)]
      _ ≤ _ := (abs_sub ..).trans (add_le_add hz hgp)
  apply hbox.mem_toFinset.mpr
  intro i _
  have hcoord : Z i = p i + t * f r i := (sub_add_cancel ..).symm
  have hzi : |(z i : ℝ)| ≤ (N : ℝ) := calc
    |Z i| = |p i + t * f r i| := congrArg abs hcoord
    _ ≤ |p i| + |t * f r i| := abs_add_le ..
    _ ≤ 1 + (B + 1) / c := by
      rw [abs_mul]
      exact add_le_add ((norm_le_pi_norm p i).trans hp)
        ((mul_le_of_le_one_right (abs_nonneg _) ((norm_le_pi_norm (f r) i).trans
          (h.freq_norm _))).trans hsum)
    _ ≤ _ := hN
  exact abs_le.mp (by exact_mod_cast hzi : |z i| ≤ N)

theorem LimitSystem.separate (L : LimitSystem h) (D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop, ∀ x y : A → ℤ,
      |((∑ i, x i : ℤ) : ℝ) / total (mat σ 0 (L.cut r))| ≤ D →
      |((∑ i, y i : ℤ) : ℝ) / total (mat σ 0 (L.cut r))| ≤ D →
      ∀ u v : A → ℝ, ‖u-v‖ < δ →
      piVec (h.freq 0) x + (prismMatrix (h.freq 0) (block σ 0 (L.cut r))) *ᵥ u =
      piVec (h.freq 0) y + (prismMatrix (h.freq 0) (block σ 0 (L.cut r))) *ᵥ v → x = y := by
  classical
  obtain ⟨S, hS⟩ := L.preimage_pool (D + D)
  obtain ⟨δ, hδ, hδ₁, hgap⟩ := L.finite_gap S
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hS, hgap] with r hpool hsep
  intro x y hx hy u v huv heq
  let m := L.cut r
  let M := mat σ 0 m
  let T := prismMatrix (h.freq 0) (block σ 0 m)
  let z := M⁻¹ *ᵥ (x - y)
  have hMz : M *ᵥ z = x - y := by
    rw [show z = M⁻¹ *ᵥ (x - y) from rfl, mulVec_mulVec,
      mul_nonsing_inv M (h.unit_det 0 m), one_mulVec]
  have hdet : IsUnit T.det := by
    apply isUnit_iff_ne_zero.mpr
    apply abs_pos.mp
    rw [show T = prismMatrix (h.freq 0) (block σ 0 m) from rfl, h.abs_det_prismMatrix]
    exact inv_pos.mpr (h.scale_pos _ (h.freq_spec _))
  have hp : piVec (h.freq m) z = v - u := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (T.isUnit_iff_isUnit_det.mpr hdet)
    have hpr : T *ᵥ piVec (h.freq m) z = piVec (h.freq 0) (M *ᵥ z) := by
      simpa only [zero_add] using h.prismMatrix_piVec 0 m z
    rw [hpr, hMz, mulVec_sub, eq_sub_iff_add_eq]
    have hadd := piVec_add (h.freq 0) (x - y) y
    rw [sub_add_cancel] at hadd
    rw [hadd, add_comm (piVec _ (x - y)), add_assoc] at heq
    exact add_left_cancel heq
  have hnorm : ‖piVec (h.freq m) z‖ < δ := by rwa [hp, norm_sub_rev]
  have hheight : |ratio M ⬝ᵥ (fun i => (z i : ℝ))| ≤ D + D := by
    have hrow : ratio M ⬝ᵥ (fun i => (z i : ℝ)) =
        ((∑ i, (M *ᵥ z) i : ℤ) : ℝ) / total M := by
      simp only [dotProduct, ratio, sizes_height, Int.cast_sum, Int.cast_mul, sum_div,
        div_mul_eq_mul_div]
    rw [hrow, hMz]
    simp only [Pi.sub_apply, sum_sub_distrib, Int.cast_sub, sub_div]
    exact (abs_sub ..).trans (add_le_add hx hy)
  have hz := hsep z (hpool z hheight (hnorm.le.trans hδ₁)) hnorm
  exact sub_eq_zero.mp (by simpa only [hz, mulVec_zero] using hMz.symm)

end Price.Directive
