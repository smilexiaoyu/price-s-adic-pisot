import Price.Square
import Price.Concrete

/-! # From a full-rank family of slow cycles to the spectral conclusion -/
open Matrix Filter Topology Finset List
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem edges_split (u v : List A) (z : A → ℤ) (a : A) :
    (z,a) ∈ edges (u ++ v) ↔ (z,a) ∈ edges u ∨ (z - counts u,a) ∈ edges v := by
  constructor
  · intro he
    have ht : levelOf (z,a) < u.length + v.length := by
      obtain ⟨p,t,hp,rfl⟩ := (mem_edges ..).mp he
      rw [levelOf_edge]
      have hh := congrArg List.length hp
      simp only [length_append,length_cons] at hh
      omega
    by_cases hh : levelOf (z,a) < u.length
    · obtain ⟨p,t,hp,hz⟩ := inside_edge [] u v (by simpa using he) (by simp) (by simpa)
      have h₀ : counts ([] : List A) = 0 := by ext; simp [counts]
      rw [h₀,zero_add] at hz
      exact Or.inl ((mem_edges ..).mpr ⟨p,t,hp,hz⟩)
    · obtain ⟨p,t,hp,hz⟩ := inside_edge u v [] (by simpa using he) (not_lt.mp hh) ht
      exact Or.inr ((mem_edges ..).mpr ⟨p,t,hp,by rw [← hz,add_sub_cancel_left]⟩)
  · rintro (h | h)
    · obtain ⟨p,t,rfl,rfl⟩ := (mem_edges ..).mp h
      exact (mem_edges ..).mpr ⟨p,t ++ v,by simp,rfl⟩
    · obtain ⟨p,t,rfl,hz⟩ := (mem_edges ..).mp h
      exact (mem_edges ..).mpr ⟨u ++ p,t,by simp,by rw [counts_append,hz,add_sub_cancel]⟩

variable {σ : Seq A} [TopologicalSpace A] [DiscreteTopology A] {n l : ℕ → ℕ} {h : PRIC σ n l}

theorem LimitSystem.swap_bound (L : LimitSystem h) (i j : A) (r : ℕ) :
    swapLoss σ (L.cut r) i j ≤ L.inflation.mass r (squareZ i j) := by
  let m := L.cut r
  let M := mat σ 0 m
  let a := block σ 0 m i
  let b := block σ 0 m j
  let S := edges (a ++ b) \ edges (b ++ a)
  have hu (c : A) : M *ᵥ counts [c] = counts (block σ 0 m c) := by
    simpa only [M,mat,flatMap_singleton] using (counts_flatMap (block σ 0 m) [c]).symm
  have ht : 0 ≤ (total M)⁻¹ := (inv_pos.mpr (h.total_pos _)).le
  have hs (e : Edge A) (he : e ∈ S) :
      (total M)⁻¹ ≤ |L.inflation.val r (squareZ i j) e| := by
    obtain ⟨z,c⟩ := e
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp he
    rw [edges_split] at h₁ h₂
    have h₃ := not_or.mp h₂
    change _ ≤ |L.inflation.val r
      ((atom 0 i + atom (counts [i]) j) - (atom 0 j + atom (counts [j]) i)) (z,c)|
    rw [L.inflation_sub,L.inflation_add,L.inflation_add,L.inflation_atom,L.inflation_atom,
      L.inflation_atom,L.inflation_atom]
    simp only [mulVec_zero,sub_zero, show mat σ 0 (L.cut r) = M from rfl,hu]
    change _ ≤ |((if (z,c) ∈ edges a then (total M)⁻¹ else 0) +
      (if (z - counts a,c) ∈ edges b then (total M)⁻¹ else 0)) -
      ((if (z,c) ∈ edges b then (total M)⁻¹ else 0) +
      (if (z - counts b,c) ∈ edges a then (total M)⁻¹ else 0))|
    rw [ite_eq_right h₃.1,ite_eq_right h₃.2,add_zero,sub_zero]
    apply le_trans _ (le_abs_self _)
    rcases h₁ with ha | hb
    · rw [ite_eq_left ha]; exact le_add_of_nonneg_right (ite_nonneg ht le_rfl)
    · rw [ite_eq_left hb]; exact le_add_of_nonneg_left (ite_nonneg ht le_rfl)
  apply le_trans _ (L.inflation.partial_mass r (squareZ i j) S)
  apply le_trans _ (Finset.sum_le_sum hs)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (div_eq_mul_inv _ _)

theorem LimitSystem.swaps_of_frame (L : LimitSystem h) (hf : HasFrame L.inflation)
    (i j : A) : SlowPair σ L.cut [i,j] [j,i] := by
  have ht := squares_of_frame L.inflation L.inflation_add hf i j
  have hs : Tendsto (fun r => swapLoss σ (L.cut r) i j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun r => div_nonneg (Nat.cast_nonneg _) (h.total_pos _).le) (L.swap_bound i j)
  simpa only [SlowPair,swapLoss,flatMap_cons,flatMap_nil,append_nil] using hs

theorem LimitSystem.degree_of_frame (L : LimitSystem h) (hf : HasFrame L.inflation) :
    h.degree = 1 :=
  L.degree_one (L.coalesces_of_swaps (L.swaps_of_frame hf))

variable [MeasurableSpace A] [BorelSpace A]

/-- The input here is an explicit matrix of Laurent-polynomial chains for
the genuine substitution action on oriented edges. -/
theorem reduction_to_frame (hs : ∀ (τ : Seq A) (a b : ℕ → ℕ) (H : PRIC τ a b),
    RecurrentLeft τ a → ∃ L : LimitSystem H, HasFrame L.inflation) : PRICEConjecture A := by
  apply reduction_to_degree
  intro τ a b H hE
  obtain ⟨L,hL⟩ := hs τ a b H hE
  exact (L.degree_of_frame hL).le

end Price.Directive
