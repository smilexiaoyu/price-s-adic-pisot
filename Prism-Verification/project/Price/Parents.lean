import Price.Frame
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

private theorem LimitSystem.general_pool (L : LimitSystem h) (B R : ℝ) :
    ∃ S : Finset (A → ℤ), ∀ᶠ r in atTop, ∀ z : A → ℤ,
      |ratio (mat σ 0 (L.cut r)) ⬝ᵥ (fun i => (z i : ℝ))| ≤ B →
      ‖piVec (h.freq (L.cut r)) z‖ ≤ R → z ∈ S := by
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
  obtain ⟨N, hN⟩ := exists_int_ge (R + (B + R) / c)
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
  have hgp : |g r ⬝ᵥ p| ≤ R := calc
    _ ≤ ∑ i, |g r i * p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, g r i * R := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (gn i)]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm p i).trans hp) (gn i)
    _ = R := by rw [← sum_mul,gs,one_mul]
  have he : t * (g r ⬝ᵥ f r) = g r ⬝ᵥ Z - g r ⬝ᵥ p := by
    change _ = g r ⬝ᵥ Z - g r ⬝ᵥ (Z - t • f r)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hsum : |t| ≤ (B + R) / c := by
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
    _ ≤ R + (B + R) / c := by
      rw [abs_mul]
      exact add_le_add ((norm_le_pi_norm p i).trans hp)
        ((mul_le_of_le_one_right (abs_nonneg _) ((norm_le_pi_norm (f r) i).trans
          (h.freq_norm _))).trans hsum)
    _ ≤ _ := hN
  exact abs_le.mp (by exact_mod_cast hzi : |z i| ≤ N)

def layerZ (z : A → ℤ) : ℤ := ∑ i, z i

omit [TopologicalSpace A] [DiscreteTopology A] [DecidableEq A] in
theorem layer_add (z u : A → ℤ) : layerZ (z+u) = layerZ z + layerZ u := by
  simp only [layerZ,Pi.add_apply,sum_add_distrib]

omit [TopologicalSpace A] [DiscreteTopology A] [DecidableEq A] in
theorem layer_sub (z u : A → ℤ) : layerZ (z-u) = layerZ z - layerZ u := by
  simp only [layerZ,Pi.sub_apply,sum_sub_distrib]

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem normalized_prefix (_h : PRIC σ a b) (m : ℕ) (i : A) (z : A → ℤ) (j : A)
    (hz : (z,j) ∈ edges (block σ 0 m i)) :
    |(layerZ z : ℝ)| ≤ total (mat σ 0 m) := by
  obtain ⟨p,t,hp,rfl⟩ := (mem_edges ..).mp hz
  rw [layerZ,sum_counts,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  have he : (p.length : ℝ) ≤ (block σ 0 m i).length := by
    rw [hp,List.length_append]
    exact_mod_cast Nat.le_add_right _ _
  apply he.trans
  rw [← Int.cast_natCast,← sizes_mat]
  exact single_le_sum (f := fun j => (sizes (mat σ 0 m) j : ℝ))
    (fun j _ => by rw [sizes_mat]; positivity) (mem_univ i)

theorem LimitSystem.parents_close (L : LimitSystem h) (R : ℝ) :
    ∃ W : ℤ, 0 ≤ W ∧ ∀ᶠ r in atTop, ∀ (x : Edge A) (d c : Edge A),
      ‖piVec (h.freq (L.cut r)) d.1‖ ≤ R →
      ‖piVec (h.freq (L.cut r)) c.1‖ ≤ R →
      (x.1 - mat σ 0 (L.cut r) *ᵥ d.1,x.2) ∈ edges (block σ 0 (L.cut r) d.2) →
      (x.1 - mat σ 0 (L.cut r) *ᵥ c.1,x.2) ∈ edges (block σ 0 (L.cut r) c.2) →
      |layerZ d.1 - layerZ c.1| ≤ W := by
  obtain ⟨S,hS⟩ := L.general_pool 2 (R+R)
  refine ⟨∑ z ∈ S, |layerZ z|,sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  filter_upwards [hS] with r hr
  intro x d c hd hc he hf
  let M := mat σ 0 (L.cut r)
  have hpos : 0 < total M := h.total_pos _
  have hp : ‖piVec (h.freq (L.cut r)) (d.1 - c.1)‖ ≤ R+R := by
    have ht := piVec_add (h.freq (L.cut r)) (d.1-c.1) c.1
    rw [sub_add_cancel] at ht
    rw [eq_sub_iff_add_eq.mpr ht.symm]
    exact (norm_sub_le ..).trans (add_le_add hd hc)
  have hq : |ratio M ⬝ᵥ (fun i => ((d.1 - c.1) i : ℝ))| ≤ 2 := by
    have hrow (z : A → ℤ) : ratio M ⬝ᵥ (fun i => (z i : ℝ)) = (layerZ (M *ᵥ z) : ℝ) / total M := by
      simp only [layerZ,dotProduct,ratio,sizes_height,Int.cast_sum,Int.cast_mul,sum_div,div_mul_eq_mul_div]
    rw [hrow,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    have hh : M *ᵥ (d.1-c.1) = (x.1-M *ᵥ c.1)-(x.1-M *ᵥ d.1) := by rw [mulVec_sub]; abel
    rw [hh,layer_sub,Int.cast_sub,two_mul]
    exact (abs_sub ..).trans (add_le_add (normalized_prefix h _ _ _ _ hf) (normalized_prefix h _ _ _ _ he))
  rw [← layer_sub]
  exact single_le_sum (fun z _ => abs_nonneg (layerZ z)) (hr _ hq hp)

end Price.Directive
