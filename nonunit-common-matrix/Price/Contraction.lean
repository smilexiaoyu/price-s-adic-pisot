import Price.Uniform
import Price.Followers

/-! # Uniform contraction of all inflated words at every fixed starting level

The proof uses the connectedness of the common-predecessor graph on the
original language. No choice of a compatible directive tower is needed.
-/
open Filter Topology List Set
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

theorem PRIC.return_at (h : PRIC σ n l) {u : List A} (hu : u ∈ language σ s) :
    ∀ᶠ k in atTop, u ∈ language σ (s + n k) := by
  obtain ⟨r, i, hi⟩ := hu
  filter_upwards [h.lengths.tendsto_atTop.eventually (eventually_ge_atTop (s+r))] with k hk
  have hm : block σ (s+n k) r = block σ s r := by
    apply block_match
    intro j hj
    rw [Nat.add_comm s (n k), Nat.add_assoc, h.matchesAt k _ (by omega)]
  exact ⟨r, i, by rwa [hm]⟩

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.next_center (h : PRIC σ n l) (x : space σ s) (i j : A)
    (hij : [i,j] ∈ language σ s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, dist (h.center x (n k) j)
      (h.center x (n k) i + project (h.freq s) (block σ s (n k) i)) < ε := by
  filter_upwards [h.return_at hij, h.times.tendsto_atTop.eventually
    (h.close_center x (half_pos he))] with k hk hc
  have hu := inflate_mem hk
  simp only [flatMap_cons, flatMap_nil, append_nil] at hu
  obtain ⟨y,hy⟩ := h.starts s hu
  apply lt_of_le_of_lt (dist_triangle _ ((h.prefixModel x).lift
    (translate (block σ s (n k) i).length y)) _)
  have h₁ := hc j _ hy.after_left
  have h₂ := hc i _ hy.take_left
  rw [dist_comm] at h₁
  apply lt_of_lt_of_le (add_lt_add h₁ ?_) (add_halves ε).le
  rw [h.lift_cut x y hy.take_left, dist_add_right]
  exact h₂

theorem PRIC.centers_merge (h : PRIC σ n l) (x : space σ s) (a b : A) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, dist (h.center x (n k) a) (h.center x (n k) b) < ε := by
  classical
  let c (k : ℕ) := h.center x (n k)
  let R (i j : A) := ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, dist (c k i) (c k j) < ε
  have tr {i j t : A} (h₁ : R i j) (h₂ : R j t) : R i t := by
    intro ε he
    filter_upwards [h₁ _ (half_pos he), h₂ _ (half_pos he)] with k hk hj
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hk hj).trans_eq (add_halves ε))
  have pair (i j t : A) (hj : [i,j] ∈ language σ s) (ht : [i,t] ∈ language σ s) : R j t := by
    intro ε he
    filter_upwards [h.next_center x i j hj (half_pos he),
      h.next_center x i t ht (half_pos he)] with k h₁ h₂
    rw [dist_comm] at h₂
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  let r (i : A) : ℤ := if R a i then 1 else 0
  have hr (i j t : A) (hj : [i,j] ∈ language σ s) (ht : [i,t] ∈ language σ s) :
      r j = r t := by
    have e : R a j ↔ R a t := ⟨fun h' => tr h' (pair i j t hj ht),
      fun h' => tr h' (pair i t j ht hj)⟩
    simp only [r,e]
  have haa : R a a := fun _ he => Eventually.of_forall fun k => by rwa [dist_self]
  have ht := h.constant_color s r hr a b
  by_contra hn
  change ¬ R a b at hn
  simp [r,haa,hn] at ht

theorem PRIC.small_at_returns (h : PRIC σ n l) (x : space σ s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ u ∈ language σ (s+n k),
      ‖project (h.freq s) (u.flatMap (block σ s (n k)))‖ < ε := by
  have hh : 0 < ε / 3 := by positivity
  have hm : ∀ᶠ k in atTop, ∀ i j, dist (h.center x (n k) i) (h.center x (n k) j) < ε / 3 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => h.centers_merge x i j _ hh
  filter_upwards [hm, h.times.tendsto_atTop.eventually (h.close_center x hh)] with k hk hc
  intro u hu
  obtain ⟨j,hj⟩ := h.extend hu
  have hv := inflate_mem hj
  rw [flatMap_append, flatMap_singleton] at hv
  obtain ⟨y,hy⟩ := h.starts s hv
  cases u with
  | nil =>
    have h0 : project (h.freq s) [] = 0 := by ext i; simp [project,num,counts]
    simpa [h0] using he
  | cons i u =>
    let z := translate ((i :: u).flatMap (block σ s (n k))).length y
    have hz : dist ((h.prefixModel x).lift z) (h.center x (n k) j) < ε/3 := hc j _ hy.after_left
    have h₁ := hy.take_left
    rw [flatMap_cons] at h₁
    have h₂ := hc i y h₁.take_left
    have h₃ := (dist_triangle _ _ _).trans_lt (add_lt_add hz (hk j i))
    rw [dist_comm] at h₂
    have h₄ := (dist_triangle _ _ _).trans_lt (add_lt_add h₃ h₂)
    dsimp only [z] at h₄
    rw [h.lift_cut x y hy.take_left, dist_eq_norm, add_sub_cancel_left] at h₄
    linarith

/-- Uniform over every legal word, with neither a length nor a level bound on the word. -/
theorem PRIC.strong_contraction (h : PRIC σ n l) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ u ∈ language σ (s+m),
      ‖project (h.freq s) (u.flatMap (block σ s m))‖ < ε := by
  obtain ⟨x,hx⟩ := h.nonempty s
  obtain ⟨k,hk⟩ := (h.small_at_returns ⟨x,hx⟩ he).exists
  filter_upwards [eventually_ge_atTop (n k)] with m hm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  intro u hu
  rw [← Nat.add_assoc] at hu
  have ht := hk _ (inflate_mem hu)
  rw [flatMap_assoc] at ht
  simpa only [funext (block_append σ s (n k) r)] using ht

end Price.Directive
