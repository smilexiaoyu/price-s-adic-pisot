import Price.Obstruction

/-! # Realizing signed differences and the lengths of the two end connectors -/
open Matrix Filter Topology List
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem prescribe (v : A → ℕ) : ∃ w : List A, ∀ i, counts w i = v i := by
  let φ (i : A) := List.replicate (v i) i
  refine ⟨Finset.univ.toList.flatMap φ,fun i => ?_⟩
  rw [counts_flatMap, mulVec,dotProduct]
  rw [Finset.sum_eq_single i]
  · have he : Finset.univ.toList.count i = 1 :=
      List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)
    simp [incidence,φ,counts,he]
  · intro a _ ha
    simp [incidence,φ,counts,List.count_replicate,ha]
  · simp

theorem signed_connectors (z : A → ℤ) : ∃ a b : List A, counts b = counts a + z := by
  obtain ⟨a,ha⟩ := prescribe (fun i => (-z i).toNat)
  obtain ⟨b,hb⟩ := prescribe (fun i => (z i).toNat)
  refine ⟨a,b,?_⟩
  funext i
  rw [Pi.add_apply,ha,hb]
  have hh := Int.toNat_sub_toNat_neg (z i)
  omega

variable [TopologicalSpace A] [DiscreteTopology A] {σ : Seq A} {n l : ℕ → ℕ}
  {h : PRIC σ n l}

theorem LimitSystem.length_ratio (L : LimitSystem h) (w : List A) :
    Tendsto (fun r => ((w.flatMap (block σ 0 (L.cut r))).length : ℝ) /
      total (mat σ 0 (L.cut r))) atTop (𝓝 (L.g ⬝ᵥ castVec (counts w))) := by
  have ht := tendsto_finsetSum Finset.univ
    (fun i _ => (tendsto_pi_nhds.mp L.height i).mul_const (castVec (counts w) i))
  apply ht.congr
  intro r
  rw [len_flat, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [ratio,sizes_mat,Int.cast_natCast,div_mul_eq_mul_div]
  rfl

theorem LimitSystem.height_step (L : LimitSystem h) (w : List A) (j : A) :
    L.g ⬝ᵥ castVec (counts (w ++ [j])) = L.g ⬝ᵥ castVec (counts w) + L.g j := by
  have hx : castVec (counts (w ++ [j])) = castVec (counts w) +
      (fun i => if j = i then (1:ℝ) else 0) := by
    ext i
    rw [counts_append]
    by_cases hj : j = i <;> simp [castVec,counts,hj]
  rw [hx,dotProduct_add]
  simp [dotProduct]

theorem LimitSystem.strict_interval (L : LimitSystem h) (j k : A) (z : A → ℤ)
    (ht : CommonTime L.g j k z) (a b : List A) (he : counts b = counts a + z) :
    max (L.g ⬝ᵥ castVec (counts a)) (L.g ⬝ᵥ castVec (counts b)) <
    min (L.g ⬝ᵥ castVec (counts (a ++ [j]))) (L.g ⬝ᵥ castVec (counts (b ++ [k]))) := by
  have hx : castVec (counts b) = castVec (counts a) + castVec z := by
    ext i; simp [he,castVec]
  rw [L.height_step,L.height_step,hx,dotProduct_add]
  rw [max_lt_iff, lt_min_iff, lt_min_iff]
  exact ⟨⟨by linarith [L.positive j],by linarith [ht.1]⟩,
    ⟨by linarith [ht.2],by linarith [L.positive k]⟩⟩

end Price.Directive
