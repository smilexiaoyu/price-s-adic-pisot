import Price.Swap
import Price.Previous

/-! # Inflating finite Laurent chains at the cuts of a limit system -/

open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive

abbrev Laurent (A : Type*) := AddMonoidAlgebra ℝ (A → ℤ)
abbrev Chain (A : Type*) := A → Laurent A
abbrev Edge (A : Type*) := (A → ℤ) × A

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The oriented edge of type `i` starting at `z`, with coefficient one. -/
def atom (z : A → ℤ) (i : A) : Chain A :=
  fun j => if j = i then AddMonoidAlgebra.single z 1 else 0

private def weight (σ : Seq A) (m : ℕ) (i : A) (e : Edge A) (z : A → ℤ) : ℝ :=
  if (e.1 - mat σ 0 m *ᵥ z, e.2) ∈ edges (block σ 0 m i) then (total (mat σ 0 m))⁻¹ else 0

private def columnValue (σ : Seq A) (m : ℕ) (i : A) (e : Edge A) : Laurent A →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (weight σ m i e)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private theorem column_single (σ : Seq A) (m : ℕ) (i : A) (e : Edge A) (z : A → ℤ) (c : ℝ) :
    columnValue σ m i e (AddMonoidAlgebra.single z c) = c * weight σ m i e z := by
  change Finsupp.linearCombination ℝ _ (AddMonoidAlgebra.single z c).coeff = _
  simp [AddMonoidAlgebra.coeff_single]

private theorem column_sum (σ : Seq A) (m : ℕ) (i : A) (e : Edge A) (p : Laurent A) :
    columnValue σ m i e p = ∑ z ∈ p.coeff.support, p.coeff z * weight σ m i e z := by
  rfl

private def chainValue (σ : Seq A) (m : ℕ) (e : Edge A) : Chain A →ₗ[ℝ] ℝ :=
  ∑ i, (columnValue σ m i e).comp (LinearMap.proj i)

private theorem chain_sum (σ : Seq A) (m : ℕ) (x : Chain A) (e : Edge A) :
    chainValue σ m e x = ∑ i, columnValue σ m i e (x i) := by
  simp [chainValue, LinearMap.sum_apply]

private def pullEdge (M : Matrix A A ℤ) (u : A → ℤ) : Edge A ≃ Edge A :=
  (Equiv.subRight (M *ᵥ u)).prodCongr (Equiv.refl A)

private theorem chain_act (σ : Seq A) (m : ℕ) (p : Laurent A) (x : Chain A) (e : Edge A) :
    chainValue σ m e (p • x) = ∑ u ∈ p.coeff.support,
      p.coeff u * chainValue σ m (pullEdge (mat σ 0 m) u e) x := by
  simp only [chain_sum, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, map_sum, column_single, mul_assoc]
  simp only [column_sum, mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro z _
  change _ = p.coeff u * ((x i).coeff z * weight σ m i (e.1 - mat σ 0 m *ᵥ u, e.2) z)
  simp only [weight, mulVec_add, sub_sub]

private def chainSupport (σ : Seq A) (m : ℕ) (x : Chain A) : Finset (Edge A) :=
  univ.biUnion fun i => (x i).coeff.support.biUnion fun z =>
    (edges (block σ 0 m i)).image fun e => (mat σ 0 m *ᵥ z + e.1, e.2)

private theorem chain_off (σ : Seq A) (m : ℕ) (x : Chain A) (e : Edge A)
    (he : e ∉ chainSupport σ m x) : chainValue σ m e x = 0 := by
  rw [chain_sum]
  apply sum_eq_zero
  intro i hi
  rw [column_sum]
  apply sum_eq_zero
  intro z hz
  have hoff : (e.1 - mat σ 0 m *ᵥ z, e.2) ∉ edges (block σ 0 m i) := by
    intro hmem
    apply he
    exact mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨z, hz, mem_image.mpr
      ⟨_, hmem, by simp⟩⟩⟩
  simp [weight, hoff]

private def normalizedHeight (M : Matrix A A ℤ) (z : A → ℤ) : ℝ :=
  ((∑ i, z i : ℤ) : ℝ) / total M

omit [DecidableEq A] in
private theorem height_mulVec (M : Matrix A A ℤ) (z : A → ℤ) :
    normalizedHeight M (M *ᵥ z) = ∑ i, ratio M i * (z i : ℝ) := by
  simp only [normalizedHeight, sizes_height, Int.cast_sum, Int.cast_mul, sum_div,
    ratio, div_mul_eq_mul_div]

omit [DecidableEq A] in
private theorem height_drop (M : Matrix A A ℤ) (z u : A → ℤ) :
    normalizedHeight M (z - M *ᵥ u) = normalizedHeight M z - ∑ i, ratio M i * (u i : ℝ) := by
  rw [← height_mulVec]
  simp only [normalizedHeight, Pi.sub_apply, sum_sub_distrib, Int.cast_sub, sub_div]

variable {σ : Seq A} {n l : ℕ → ℕ} {h : PRIC σ n l}

private theorem length_le_total (m : ℕ) (i : A) :
    ((block σ 0 m i).length : ℝ) ≤ total (mat σ 0 m) := by
  rw [← Int.cast_natCast, ← sizes_mat]
  exact single_le_sum (f := fun j => (sizes (mat σ 0 m) j : ℝ))
    (fun j _ => by rw [sizes_mat]; positivity) (mem_univ i)

private theorem height_bound (h : PRIC σ n l) (m : ℕ) (z : A → ℤ) :
    |normalizedHeight (mat σ 0 m) (mat σ 0 m *ᵥ z)| ≤ ∑ j, |(z j : ℝ)| := by
  rw [height_mulVec]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [ratio, sizes_mat, Int.cast_natCast, abs_mul, abs_of_nonneg (div_nonneg
    (Nat.cast_nonneg _) (h.total_pos m).le)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (h.total_pos m)).mpr (length_le_total m j))

private theorem chain_bounded (h : PRIC σ n l) (x : Chain A) :
    ∃ D : ℝ, ∀ m (e : Edge A), e ∈ chainSupport σ m x →
      |normalizedHeight (mat σ 0 m) e.1| ≤ D := by
  let S := univ.biUnion fun i => (x i).coeff.support
  let size (z : A → ℤ) := ∑ j, |(z j : ℝ)|
  refine ⟨(∑ z ∈ S, size z) + 1, ?_⟩
  intro m e he
  obtain ⟨i, hi, hs⟩ := mem_biUnion.mp he
  obtain ⟨z, hz, he'⟩ := mem_biUnion.mp hs
  obtain ⟨⟨v,a⟩, hv, rfl⟩ := mem_image.mp he'
  obtain ⟨p,t,hw,rfl⟩ := (mem_edges ..).mp hv
  have hp : (p.length : ℝ) ≤ total (mat σ 0 m) := by
    apply le_trans _ (length_le_total m i)
    rw [hw, List.length_append]
    exact_mod_cast Nat.le_add_right _ _
  have hprefix : |normalizedHeight (mat σ 0 m) (counts p)| ≤ 1 := by
    rw [normalizedHeight, sum_counts, Int.cast_natCast, abs_of_nonneg
      (div_nonneg (Nat.cast_nonneg _) (h.total_pos m).le)]
    exact (div_le_one (h.total_pos m)).mpr hp
  have hsize : size z ≤ ∑ w ∈ S, size w :=
    single_le_sum (fun w _ => sum_nonneg fun j _ => abs_nonneg (w j : ℝ))
      (mem_biUnion.mpr ⟨i, hi, hz⟩ : z ∈ S)
  change |normalizedHeight _ (mat σ 0 m *ᵥ z + counts p)| ≤ _
  have hadd (M : Matrix A A ℤ) (u v : A → ℤ) :
      normalizedHeight M (u+v) = normalizedHeight M u + normalizedHeight M v := by
    simp only [normalizedHeight, Pi.add_apply, sum_add_distrib, Int.cast_add, add_div]
  rw [hadd]
  exact (abs_add_le ..).trans (add_le_add ((height_bound h m z).trans hsize) hprefix)

variable [TopologicalSpace A] [DiscreteTopology A]

/-- Each oriented edge inflates to its translated block path, divided by the
sum of all block lengths at this cut. -/
def LimitSystem.inflation (L : LimitSystem h) : Price.Inflation (A → ℤ) (Edge A) (Chain A) where
  val r x e := chainValue σ (L.cut r) e x
  supp r := chainSupport σ (L.cut r)
  off r := chain_off σ (L.cut r)
  shift r := pullEdge (mat σ 0 (L.cut r))
  height r e := normalizedHeight (mat σ 0 (L.cut r)) e.1
  g r z := ∑ i, ratio (mat σ 0 (L.cut r)) i * (z i : ℝ)
  lim z := ∑ i, L.g i * (z i : ℝ)
  faithful := L.faithful
  conv z := tendsto_finsetSum univ fun i _ => (tendsto_pi_nhds.mp L.height i).mul_const (z i : ℝ)
  drop r u e := height_drop _ e.1 u
  bounded x := by
    obtain ⟨D,hD⟩ := chain_bounded h x
    exact ⟨D,fun r => hD (L.cut r)⟩
  act r := chain_act σ (L.cut r)

theorem LimitSystem.inflation_atom (L : LimitSystem h) (r : ℕ) (z : A → ℤ) (i : A) (e : Edge A) :
    L.inflation.val r (atom z i) e =
      if (e.1 - mat σ 0 (L.cut r) *ᵥ z, e.2) ∈ edges (block σ 0 (L.cut r) i)
        then (total (mat σ 0 (L.cut r)))⁻¹ else 0 := by
  change chainValue σ (L.cut r) e (atom z i) = _
  rw [chain_sum, sum_eq_single i]
  · simp [atom, column_single, weight]
  · intro j _ hj
    simp [atom, hj]
  · simp

theorem LimitSystem.inflation_add (L : LimitSystem h) (r : ℕ) (x y : Chain A) (e : Edge A) :
    L.inflation.val r (x+y) e = L.inflation.val r x e + L.inflation.val r y e :=
  map_add (chainValue σ (L.cut r) e) x y

theorem LimitSystem.inflation_sub (L : LimitSystem h) (r : ℕ) (x y : Chain A) (e : Edge A) :
    L.inflation.val r (x-y) e = L.inflation.val r x e - L.inflation.val r y e :=
  map_sub (chainValue σ (L.cut r) e) x y

theorem LimitSystem.inflation_real_smul (L : LimitSystem h) (r : ℕ) (c : ℝ) (x : Chain A)
    (e : Edge A) : L.inflation.val r (c • x) e = c * L.inflation.val r x e :=
  (chainValue σ (L.cut r) e).map_smul c x

end Price.Directive
