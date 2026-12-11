import Price.Returns
import Price.Aligned

/-! # Uniform control of both terms in a returned tile equation -/

open Filter Topology Set Finset
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

theorem PRIC.tile_nonempty (h : PRIC σ n l) (x : space σ s) (i : A) :
    (tile (h.freq s) x i).Nonempty := by
  obtain ⟨m,hm⟩ := h.uniform_recurrence s (letter_mem σ s i)
  have hi : i ∈ window x.val 0 m := (hm _ (x.property 0 m) (by simp)).subset (by simp)
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hi
  change x.val (0 + (j.val : ℤ)) = i at hj
  rw [zero_add] at hj
  exact ⟨disp (h.freq s) x j.val, subset_closure ⟨j.val,hj,rfl⟩⟩

theorem PRIC.endpoint_bound (h : PRIC σ n l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, (∃ k, r = n k+l k) →
      ∀ (x : space σ r) (i : A) (v : A → ℝ), v ∈ tile (h.freq r) x i → ∀ a, |v a| ≤ C := by
  obtain ⟨C,hC⟩ := h.uniform_endpoints
  refine ⟨C,Nat.cast_nonneg _,?_⟩
  rintro r ⟨k,rfl⟩ x i v hv a
  have hc : IsClosed {w : A → ℝ | |w a| ≤ C} :=
    isClosed_le (continuous_apply a).abs continuous_const
  apply closure_minimal _ hc hv
  rintro _ ⟨m,_,rfl⟩
  exact hC k _ (x.property 0 m) a

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.tiny_start (h : PRIC σ n l) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ (x : space σ (s+m)) (j : A) (v : A → ℝ),
      v ∈ tile (h.freq (s+m)) x j →
      ‖transverse (h.freq s) (block σ s m) v‖ ≤ ε := by
  filter_upwards [h.strong_contraction s he] with m hm
  intro x j v hv
  have hc : IsClosed {w : A → ℝ | ‖transverse (h.freq s) (block σ s m) w‖ ≤ ε} :=
    isClosed_le (continuous_transverse _ _).norm continuous_const
  apply closure_minimal _ hc hv
  rintro _ ⟨p,_,rfl⟩
  change ‖transverse (h.freq s) (block σ s m) (project _ (window x.val 0 p))‖ ≤ ε
  rw [h.transverse_project]
  exact (hm _ (x.property 0 p)).le

theorem PRIC.tiny_return (h : PRIC σ n l) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (x : space σ (n k+s+(l k-s))) (j : A) (v : A → ℝ),
      v ∈ tile (h.freq (n k+s+(l k-s))) x j →
      ‖transverse (h.freq (n k+s)) (block σ s (l k-s)) v‖ ≤ ε := by
  obtain ⟨C,_,hC⟩ := h.endpoint_bound
  have hh : ∀ᶠ k in atTop, ∀ i,
      ∑ a, |project (h.freq (n k+s)) (block σ s (l k-s) a) i| * C < ε := by
    apply eventually_all.mpr
    intro i
    have ht := tendsto_finsetSum univ (fun a _ => (h.return_column s i a).abs.mul_const C)
    simp only [abs_zero,zero_mul,sum_const_zero] at ht
    exact ht.eventually_lt_const he
  filter_upwards [hh,h.lengths.tendsto_atTop.eventually (eventually_ge_atTop s)] with k hk hs
  intro x j v hv
  rw [pi_norm_le_iff_of_nonneg he.le]
  intro i
  have hb := hC _ ⟨k,by omega⟩ x j v hv
  rw [Real.norm_eq_abs]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum ?_) (hk i).le
  intro a _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb a) (abs_nonneg _)

end Price.Directive
