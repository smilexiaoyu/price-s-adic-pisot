import Price.Contraction
import Price.Heights

/-! # From legal words to arbitrary signed lattice vectors -/
open Filter Topology Matrix Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ}

/-- Integer lengths of all columns of a matrix. -/
def sizes (M : Matrix A A ℤ) (j : A) : ℤ := ∑ i, M i j

theorem sizes_mat (σ : Seq A) (s m : ℕ) (j : A) :
    sizes (mat σ s m) j = (block σ s m j).length := sum_counts _

omit [DecidableEq A] in
theorem sizes_mul (M N : Matrix A A ℤ) (j : A) :
    sizes (M*N) j = ∑ i, sizes M i * N i j := by
  unfold sizes
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [sum_comm]

omit [DecidableEq A] in
theorem sizes_height (M : Matrix A A ℤ) (v : A → ℤ) :
    ∑ i, (M *ᵥ v) i = ∑ j, sizes M j * v j := by
  simp only [sizes, mulVec, dotProduct, Finset.sum_mul]
  rw [sum_comm]

theorem PRIC.lattice_ne (h : PRIC σ n l) (s m : ℕ) {v : A → ℤ} (hv : v ≠ 0) :
    ∃ i, (mat σ s m *ᵥ v) i ≠ 0 := by
  by_contra! hh
  have he : mat σ s m *ᵥ v = 0 := funext hh
  apply hv
  calc
    v = (mat σ s m)⁻¹ *ᵥ mat σ s m *ᵥ v := by
      rw [mulVec_mulVec, nonsing_inv_mul _ (h.unit_det s m), one_mulVec]
    _ = 0 := by rw [he, mulVec_zero]

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.column_limit (h : PRIC σ n l) (s : ℕ) (i j : A) :
    Tendsto (fun m => (mat σ s m i j : ℝ) - h.freq s i * (sizes (mat σ s m) j : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.strong_contraction s he] with m hm
  have hs := hm [j] (letter_mem σ _ j)
  rw [List.flatMap_singleton] at hs
  rw [dist_zero_right, sizes_mat, Int.cast_natCast, mul_comm]
  exact (norm_le_pi_norm (project (h.freq s) (block σ s m j)) i).trans_lt hs

theorem PRIC.signed_limit (h : PRIC σ n l) (s : ℕ) (v : A → ℤ) (i : A) :
    Tendsto (fun m => ((mat σ s m *ᵥ v) i : ℝ) -
      h.freq s i * ((∑ j, (mat σ s m *ᵥ v) j : ℤ) : ℝ)) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum univ (fun j _ => (h.column_limit s i j).mul_const (v j : ℝ))
  simp only [zero_mul, sum_const_zero] at ht
  apply ht.congr
  intro m
  rw [sizes_height, mulVec, dotProduct, Int.cast_sum, Int.cast_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul, Int.cast_mul]
  ring

theorem PRIC.eventual_sign (h : PRIC σ n l) (s : ℕ) {v : A → ℤ} (hv : v ≠ 0) :
    ∀ᶠ m in atTop, ∃ a : ℝ, ∀ i, 1 ≤ a * ((mat σ s m *ᵥ v) i : ℝ) := by
  have hh : ∀ᶠ m in atTop, ∀ i, |((mat σ s m *ᵥ v) i : ℝ) -
      h.freq s i * ((∑ j, (mat σ s m *ᵥ v) j : ℤ) : ℝ)| < min 1 (h.freq s i) := by
    apply eventually_all.mpr
    intro i
    have ht := (h.signed_limit s v i).abs
    rw [abs_zero] at ht
    exact ht.eventually_lt_const (lt_min one_pos (h.freq_pos s i))
  filter_upwards [hh] with m hm
  exact signed_cut _ _ _ (h.freq_pos s) (h.lattice_ne s m hv) hm

end Price.Directive
