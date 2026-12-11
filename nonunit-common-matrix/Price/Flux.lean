import Price.Frame

/-! # Testing the boundary of a slow chain against height functions -/

open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem flux_edges_one (a : A) : edges [a] = {(0,a)} := by
  rfl

private theorem flux_edges_snoc (w : List A) (a : A) :
    edges (w ++ [a]) = insert (counts w,a) (edges w) := by
  ext ⟨z,i⟩
  rw [edges_split, flux_edges_one, mem_singleton, mem_insert]
  simp only [Prod.mk.injEq, sub_eq_zero]
  tauto

private theorem flux_path_sum (w : List A) (F : (A → ℤ) → ℝ) :
    ∑ e ∈ edges w, (F (e.1 + counts [e.2]) - F e.1) = F (counts w) - F 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    have hz : counts ([] : List A) = 0 := by ext; simp [counts]
    simp [hz, show edges ([] : List A) = ∅ from rfl]
  | append_singleton w a ih =>
    have hoff : (counts w,a) ∉ edges w := by
      intro hm
      obtain ⟨p,t,hw,he⟩ := (mem_edges ..).mp hm
      have hh := congrArg (fun v : A → ℤ => ∑ i, v i) he
      simp only [sum_counts] at hh
      have hl := congrArg List.length hw
      simp only [List.length_append, List.length_cons] at hl
      omega
    rw [flux_edges_snoc, sum_insert hoff, ih, counts_append]
    abel

private theorem flux_atom_expansion (C : Chain A) :
    ∑ i, ∑ z ∈ (C i).coeff.support, (C i).coeff z • atom z i = C := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [sum_eq_single j]
  · simpa [atom, AddMonoidAlgebra.smul_single, Finsupp.sum] using
      (AddMonoidAlgebra.sum_coeff_single (C j))
  · intro i _ hij
    simp [atom, Ne.symm hij]
  · simp

private def fluxPair (f : (A → ℤ) → ℝ) : Laurent A →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ f).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private theorem fluxPair_boundary_atom (f : (A → ℤ) → ℝ) (z : A → ℤ) (i : A) :
    fluxPair f (boundaryZ (atom z i)) = f (z + counts [i]) - f z := by
  change fluxPair f (boundaryZ (edgeTerm z i)) = _
  rw [boundary_edge, mul_sub, mul_one]
  simp [fluxPair, monomialZ, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single]

variable {σ : Seq A} [TopologicalSpace A] [DiscreteTopology A] {n l : ℕ → ℕ} {h : PRIC σ n l}

private def fluxValue (L : LimitSystem h) (r : ℕ) (e : Edge A) : Chain A →ₗ[ℝ] ℝ where
  toFun C := L.inflation.val r C e
  map_add' C D := L.inflation_add r C D e
  map_smul' c C := L.inflation_real_smul r c C e

private def translatedPath (s : A → ℤ) (w : List A) : Finset (Edge A) :=
  (edges w).image fun e => (s + e.1, e.2)

private theorem flux_atom_test (L : LimitSystem h) (r : ℕ) (z : A → ℤ) (i : A)
    (F : (A → ℤ) → ℝ) (S : Finset (Edge A))
    (hS : translatedPath (mat σ 0 (L.cut r) *ᵥ z) (block σ 0 (L.cut r) i) ⊆ S) :
    ∑ e ∈ S, L.inflation.val r (atom z i) e *
        (total (mat σ 0 (L.cut r)) * (F (e.1 + counts [e.2]) - F e.1)) =
      F (mat σ 0 (L.cut r) *ᵥ (z + counts [i])) - F (mat σ 0 (L.cut r) *ᵥ z) := by
  classical
  let M := mat σ 0 (L.cut r)
  let s := M *ᵥ z
  let w := block σ 0 (L.cut r) i
  have hm : M *ᵥ counts [i] = counts w := by
    simpa only [M, mat, w, List.flatMap_singleton] using
      (counts_flatMap (block σ 0 (L.cut r)) [i]).symm
  have htot : total M ≠ 0 := (h.total_pos _).ne'
  rw [← sum_subset hS]
  · unfold translatedPath
    rw [sum_image]
    · calc
        _ = ∑ e ∈ edges w, (F (s + (e.1 + counts [e.2])) - F (s + e.1)) := by
          apply sum_congr rfl
          intro e he
          rw [L.inflation_atom]
          change (if (s + e.1 - s, e.2) ∈ edges w then (total M)⁻¹ else 0) * _ = _
          change e ∈ edges w at he
          simp [he, inv_mul_cancel_left₀ htot, s, M, add_assoc]
        _ = F (s + counts w) - F (s + 0) := flux_path_sum w (fun x => F (s + x))
        _ = _ := by change _ = F (M *ᵥ _) - F s; rw [mulVec_add, hm, add_zero]
    · rintro ⟨x,a⟩ _ ⟨y,b⟩ _ he
      simpa using he
  · rintro ⟨x,a⟩ _ hoff
    have hout : (x - s,a) ∉ edges w := by
      intro he
      apply hoff
      exact mem_image.mpr ⟨(x - s,a),he,by simp [s,M]⟩
    rw [L.inflation_atom, ite_eq_right hout, zero_mul]

private theorem flux_test_bound (L : LimitSystem h) (r : ℕ) (C : Chain A)
    (F : (A → ℤ) → ℝ)
    (hF : ∀ e : Edge A, |total (mat σ 0 (L.cut r)) * (F (e.1 + counts [e.2]) - F e.1)| ≤ 1) :
    |fluxPair (fun z => F (mat σ 0 (L.cut r) *ᵥ z)) (boundaryZ C)| ≤ L.inflation.mass r C := by
  classical
  let M := mat σ 0 (L.cut r)
  let S := univ.biUnion fun i => (C i).coeff.support.biUnion fun z =>
    translatedPath (M *ᵥ z) (block σ 0 (L.cut r) i)
  let d (e : Edge A) := total M * (F (e.1 + counts [e.2]) - F e.1)
  let P := (fluxPair (fun z => F (M *ᵥ z))).comp (boundaryZ.restrictScalars ℝ)
  let Q : Chain A →ₗ[ℝ] ℝ := ∑ e ∈ S, d e • fluxValue L r e
  have hQ (x : Chain A) : Q x = ∑ e ∈ S, L.inflation.val r x e * d e := by
    simp [Q, LinearMap.sum_apply, fluxValue, mul_comm]
  have heq : P C = Q C := by
    rw [← flux_atom_expansion C]
    simp only [map_sum, map_smul]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    congr 1
    change fluxPair _ (boundaryZ (atom z i)) = _
    rw [fluxPair_boundary_atom, hQ]
    apply (flux_atom_test L r z i F S ?_).symm
    intro e he
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨z,hz,he⟩⟩
  change |P C| ≤ _
  rw [heq, hQ]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (L.inflation.partial_mass r C S)
  apply sum_le_sum
  intro e _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF e)

private def fluxHeight (M : Matrix A A ℤ) (z : A → ℤ) : ℝ := (∑ i, (z i : ℝ)) / total M

private theorem flux_height_mul (L : LimitSystem h) (r : ℕ) (z : A → ℤ) :
    fluxHeight (mat σ 0 (L.cut r)) (mat σ 0 (L.cut r) *ᵥ z) = L.inflation.g r z := by
  let M := mat σ 0 (L.cut r)
  change (∑ i, ((M *ᵥ z) i : ℝ)) / total M = ∑ i, ratio M i * (z i : ℝ)
  rw [← Int.cast_sum, sizes_height]
  simp only [Int.cast_sum, Int.cast_mul, sum_div, ratio, div_mul_eq_mul_div]

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem flux_height_step (M : Matrix A A ℤ) (z : A → ℤ) (a : A) :
    fluxHeight M (z + counts [a]) - fluxHeight M z = (total M)⁻¹ := by
  simp only [fluxHeight, Pi.add_apply, Int.cast_add, sum_add_distrib, add_div, add_sub_cancel_left]
  rw [← Int.cast_sum, sum_counts]
  simp

/-- Vanishing normalized inflated mass forces the Laurent boundary to vanish. -/
theorem LimitSystem.boundary_of_slow (L : LimitSystem h) (C : Chain A)
    (hs : Tendsto (fun n => L.inflation.mass n C) atTop (𝓝 0)) : boundaryZ C = 0 := by
  classical
  let B := boundaryZ C
  by_contra hB
  have hne : B.coeff.support.Nonempty := by
    by_contra hn
    have he := AddMonoidAlgebra.sum_coeff_single B
    rw [Finsupp.sum, not_nonempty_iff_eq_empty.mp hn, sum_empty] at he
    exact hB he.symm
  obtain ⟨q,hq,hmin⟩ := exists_min_image B.coeff.support L.inflation.lim hne
  obtain ⟨t,ht,hsep⟩ : ∃ t : ℝ, L.inflation.lim q < t ∧
      ∀ z ∈ B.coeff.support, z ≠ q → t ≤ L.inflation.lim z := by
    by_cases hn : (B.coeff.support.erase q).Nonempty
    · obtain ⟨v,hv,hvmin⟩ := exists_min_image _ L.inflation.lim hn
      obtain ⟨hvq,hvb⟩ := mem_erase.mp hv
      exact ⟨_,lt_of_le_of_ne (hmin v hvb) (L.inflation.faithful.ne hvq.symm),
        fun z hz hzq => hvmin z (mem_erase.mpr ⟨hzq,hz⟩)⟩
    · exact ⟨_,lt_add_one (L.inflation.lim q), fun z hz hzq =>
        (hn ⟨z,mem_erase.mpr ⟨hzq,hz⟩⟩).elim⟩
  let f (x : ℝ) := max (t - x) 0
  have hf : Continuous f := (continuous_const.sub continuous_id).max continuous_const
  have hbound (r : ℕ) :
      |fluxPair (fun z => f (L.inflation.g r z)) B| ≤ L.inflation.mass r C := by
    let M := mat σ 0 (L.cut r)
    simp_rw [← flux_height_mul]
    refine flux_test_bound L r C (fun x => f (fluxHeight M x)) ?_
    intro ⟨z,a⟩
    have hN : 0 < total M := h.total_pos _
    change |total M * (f (fluxHeight M (z + counts [a])) - f (fluxHeight M z))| ≤ 1
    rw [abs_mul, abs_of_pos hN]
    calc
      _ ≤ total M * |(t - fluxHeight M (z + counts [a])) - (t - fluxHeight M z)| :=
        mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ 0) hN.le
      _ = 1 := by
        rw [sub_sub_sub_cancel_left, abs_sub_comm, flux_height_step, abs_of_pos (inv_pos.mpr hN),
          mul_inv_cancel₀ hN.ne']
  have hlim : Tendsto (fun r => fluxPair (fun z => f (L.inflation.g r z)) B) atTop
      (𝓝 (fluxPair (fun z => f (L.inflation.lim z)) B)) :=
    tendsto_finsetSum B.coeff.support fun z _ =>
      (hf.continuousAt.tendsto.comp (L.inflation.conv z)).const_mul (B.coeff z)
  have hz := le_of_tendsto_of_tendsto' hlim.abs hs hbound
  change |∑ z ∈ B.coeff.support, B.coeff z * f (L.inflation.lim z)| ≤ 0 at hz
  rw [sum_eq_single q] at hz
  · have hprod := abs_nonpos_iff.mp hz
    exact (mul_ne_zero (Finsupp.mem_support_iff.mp hq)
      (lt_of_lt_of_le (sub_pos.mpr ht) (le_max_left _ _)).ne') hprod
  · intro z hz' hzq
    simp [f, max_eq_right (sub_nonpos.mpr (hsep z hz' hzq))]
  · exact fun hq' => (hq' hq).elim

end Price.Directive
