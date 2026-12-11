import Price.Columns

/-! # Nested cuts and normalized limiting heights from the actual incidence cocycle -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ}

/-- The index selection may accommodate any additional eventually satisfied
return test at the current cut. -/
theorem PRIC.nested_cuts (h : PRIC σ n l) (P : ℕ → ℕ → Prop)
    (hp : ∀ r, ∀ᶠ k in atTop, P r k) :
    ∃ b : ℕ → ℕ, b 0 = 0 ∧ StrictMono b ∧
      (∀ i, ∃ k, P (b i) k ∧ b i ≤ l k ∧ b (i+1) = n k + b i) ∧
      ∀ i j : ℕ, i ≤ j → ∃ N : Matrix A A ℤ,
        (∀ a c, 0 ≤ N a c) ∧ mat σ 0 (b j) = N * mat σ 0 (b i) := by
  have ex (r : ℕ) : ∃ k, P r k ∧ r ≤ l k ∧ 0 < n k :=
    ((hp r).and ((h.lengths.tendsto_atTop.eventually (eventually_ge_atTop r)).and
      (h.times.tendsto_atTop.eventually (eventually_gt_atTop 0)))).exists
  choose k hk using ex
  let b : ℕ → ℕ := Nat.rec 0 (fun _ r => n (k r) + r)
  have step (i : ℕ) : b (i+1) = n (k (b i)) + b i := rfl
  refine ⟨b,rfl,strictMono_nat_of_lt_succ fun i => ?_,fun i =>
    ⟨k (b i),(hk _).1,(hk _).2.1,step i⟩,?_⟩
  · rw [step]; exact Nat.lt_add_of_pos_left (hk _).2.2
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base =>
    refine ⟨1,fun a c => ?_, (one_mul _).symm⟩
    rw [Matrix.one_apply]
    split <;> simp
  | succ j _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    refine ⟨mat σ 0 (n (k (b j))) * M, fun a c => ?_, ?_⟩
    · rw [Matrix.mul_apply]
      exact sum_nonneg fun _ _ => mul_nonneg (mat_nonneg ..) (hm _ _)
    · rw [step, h.return_suffix _ _ (hk _).2.1, hM, Matrix.mul_assoc]

/-- A common normalization by the sum of lengths. This avoids dividing by
coordinates of a moving probability vector. -/
def total (M : Matrix A A ℤ) : ℝ := ∑ j, (sizes M j : ℝ)

def ratio (M : Matrix A A ℤ) (j : A) : ℝ := (sizes M j : ℝ) / total M

omit [DecidableEq A] in
theorem total_bound (M : Matrix A A ℤ) :
    ∃ D : ℝ, ∀ N : Matrix A A ℤ, (∀ i j, 0 ≤ N i j) →
      total (N * M) ≤ D * total N := by
  obtain ⟨D,hD⟩ := Finite.exists_le (fun i => ∑ j, (M i j : ℝ))
  refine ⟨D, fun N hn => ?_⟩
  unfold total
  simp only [sizes_mul, Int.cast_sum, Int.cast_mul]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sum, mul_comm D]
  apply mul_le_mul_of_nonneg_left (hD i)
  exact_mod_cast (show 0 ≤ sizes N i from sum_nonneg fun _ _ => hn _ _)

theorem PRIC.total_pos (h : PRIC σ n l) (m : ℕ) : 0 < total (mat σ 0 m) := by
  let _ := h.alphabet
  apply sum_pos _ univ_nonempty
  intro j _
  rw [sizes_mat]
  exact_mod_cast h.nonempty_block 0 m j

theorem PRIC.ratio_compact (h : PRIC σ n l) (b : ℕ → ℕ) :
    ∃ (f : A → ℝ) (φ : ℕ → ℕ), (∀ i, 0 ≤ f i) ∧ StrictMono φ ∧
      Tendsto (fun j => ratio (mat σ 0 (b (φ j)))) atTop (𝓝 f) := by
  have hm (m : ℕ) : ratio (mat σ 0 (b m)) ∈ Set.Icc (0 : A → ℝ) 1 := by
    have hn (i : A) : 0 ≤ (sizes (mat σ 0 (b m)) i : ℝ) := by rw [sizes_mat]; positivity
    have hp := h.total_pos (b m)
    refine ⟨fun i => div_nonneg (hn _) hp.le, fun i => ?_⟩
    change _ / _ ≤ (1 : ℝ)
    exact (div_le_one hp).mpr (single_le_sum (fun i _ => hn i) (mem_univ i))
  obtain ⟨f,hf,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨f,φ,hf.1,hφ,hl⟩

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.separate_limit (h : PRIC σ n l) {b : ℕ → ℕ} (hb : StrictMono b)
    (hn : ∀ i j : ℕ, i ≤ j → ∃ N : Matrix A A ℤ,
        (∀ a c, 0 ≤ N a c) ∧ mat σ 0 (b j) = N * mat σ 0 (b i))
    {g : A → ℝ} (hg : Tendsto (fun j => ratio (mat σ 0 (b j))) atTop (𝓝 g))
    (v : A → ℤ) (hv : v ≠ 0) : ∑ i, g i * (v i : ℝ) ≠ 0 := by
  let M (j : ℕ) := mat σ 0 (b j)
  let t (j : ℕ) := ∑ i, (M j *ᵥ v) i
  apply normalized_height_ne_zero (fun j => M j *ᵥ v) t (fun j => total (M j))
      (h.freq 0) _ (h.freq_pos 0) (fun j => h.lattice_ne 0 (b j) hv)
      (fun j => h.total_pos (b j)) (fun i => (h.signed_limit 0 v i).comp hb.tendsto_atTop)
  · have ht := tendsto_finsetSum univ (fun i _ => (tendsto_pi_nhds.mp hg i).mul_const (v i : ℝ))
    apply ht.congr
    intro j
    unfold t
    rw [sizes_height, Int.cast_sum, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul, mul_div_right_comm]
    rfl
  · intro i
    obtain ⟨D,hD⟩ := total_bound (M i)
    refine ⟨D, ?_⟩
    filter_upwards [eventually_ge_atTop i] with j hj
    obtain ⟨N,hN,he⟩ := hn i j hj
    change M j = N * M i at he
    refine ⟨fun a => (sizes N a : ℝ),fun a => by
      dsimp only
      exact_mod_cast (show 0 ≤ sizes N a from sum_nonneg fun c _ => hN c a),?_,?_⟩
    · unfold t
      rw [he, ← mulVec_mulVec, sizes_height, Int.cast_sum]
      simp only [Int.cast_mul]
    · rw [he]
      exact hD N hN

/-- The limiting height exists and is strictly positive and injective on
the *entire* lattice. The cuts can be chosen to meet auxiliary return tests. -/
theorem PRIC.faithful_height (h : PRIC σ n l) (P : ℕ → ℕ → Prop)
    (hp : ∀ r, ∀ᶠ k in atTop, P r k) :
    ∃ (b φ : ℕ → ℕ) (g : A → ℝ), b 0 = 0 ∧ StrictMono b ∧ StrictMono φ ∧
      (∀ i, ∃ k, P (b i) k ∧ b i ≤ l k ∧ b (i+1) = n k + b i) ∧
      Tendsto (fun j => ratio (mat σ 0 (b (φ j)))) atTop (𝓝 g) ∧
      (∀ i, 0 < g i) ∧ Function.Injective (fun v : A → ℤ => ∑ i, g i * (v i : ℝ)) := by
  obtain ⟨b,h0,hb,hs,hn⟩ := h.nested_cuts P hp
  obtain ⟨g,φ,hg,hφ,ht⟩ := h.ratio_compact b
  have he := h.separate_limit (hb.comp hφ)
    (fun i j hij => hn _ _ (hφ.monotone hij)) (g := g) ht
  refine ⟨b,φ,g,h0,hb,hφ,hs,ht,fun i => ?_,?_⟩
  · let e (j : A) : ℤ := if i = j then 1 else 0
    have he₀ : e ≠ 0 := fun H => by simpa [e] using congrFun H i
    have hi : g i ≠ 0 := by simpa [e] using he e he₀
    exact lt_of_le_of_ne (hg i) hi.symm
  · intro v w hvw
    by_contra hh
    apply he (v-w) (sub_ne_zero.mpr hh)
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr hvw

end Price.Directive
