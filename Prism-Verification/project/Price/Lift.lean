/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.Basic

/-! # The compact lift of the projected-prefix coding relation

The data below are stated in terms of prefix sums and subtiles. Neither a lift nor
single-valuedness of the closed relation is part of the data.
-/

open Function Set Topology

namespace Price

/-- Prefix data for the compact orbit closure of a uniformly recurrent word. -/
structure PrefixModel (X E A : Type*) [TopologicalSpace X] [NormedAddCommGroup E] where
  shift : X → X
  continuous_shift : Continuous shift
  base : X
  minimal : ∀ x, DenseRange fun n : ℕ => shift^[n] x
  word : X → ℕ → A
  open_cylinder : ∀ t a, IsOpen {x | word x t = a}
  shift_word : ∀ x t, word (shift x) t = word x (t + 1)
  disp : X → ℕ → E
  continuous_disp : ∀ t, Continuous fun x => disp x t
  empty_prefix : ∀ x, disp x 0 = 0
  split_prefix : ∀ x t, disp x 1 + disp (shift x) t = disp x (t + 1)
  K : Set E
  compact_K : IsCompact K
  prefix_dense : K ⊆ closure (range (disp base))
  tile : A → Set E
  closed_tile : ∀ a, IsClosed (tile a)
  tile_subset : ∀ a, tile a ⊆ K
  base_prefix : ∀ t, disp base t ∈ tile (word base t)

namespace PrefixModel

variable {X E A : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
variable (D : PrefixModel X E A)

/-- The entire relation of admissible lifts, before proving existence or uniqueness. -/
def graph : Set (X × E) := {p | ∀ t, p.2 + D.disp p.1 t ∈ D.tile (D.word p.1 t)}

theorem closed_graph : IsClosed D.graph := by
  have eqn : D.graph = ⋂ t : ℕ, ⋂ a : A,
      (Prod.fst ⁻¹' {x | D.word x t = a})ᶜ ∪
        (fun p : X × E => p.2 + D.disp p.1 t) ⁻¹' D.tile a := by
    ext p
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, graph]
    constructor
    · intro h t a
      by_cases ha : D.word p.1 t = a
      · exact Or.inr (ha ▸ h t)
      · exact Or.inl ha
    · intro h t
      exact (h t (D.word p.1 t)).resolve_left (not_not_intro rfl)
  rw [eqn]
  exact isClosed_iInter fun t => isClosed_iInter fun a =>
    ((D.open_cylinder t a).preimage continuous_fst).isClosed_compl.union
      ((D.closed_tile a).preimage (continuous_snd.add ((D.continuous_disp t).comp continuous_fst)))

theorem mem_K {x : X} {u : E} (h : (x, u) ∈ D.graph) : u ∈ D.K := by
  have h₀ := D.tile_subset _ (h 0)
  simpa only [D.empty_prefix, add_zero] using h₀

theorem base_zero : (D.base, (0 : E)) ∈ D.graph := by
  intro t
  simpa only [zero_add] using D.base_prefix t

theorem transport {x : X} {u : E} (h : (x, u) ∈ D.graph) :
    (D.shift x, u + D.disp x 1) ∈ D.graph := by
  intro t
  change (u + D.disp x 1) + D.disp (D.shift x) t ∈ D.tile (D.word (D.shift x) t)
  rw [add_assoc, D.split_prefix, D.shift_word]
  exact h (t + 1)

theorem base_add_mem {u : E} (h : (D.base, u) ∈ D.graph) :
    ∀ v ∈ D.K, u + v ∈ D.K := by
  have hclosed : IsClosed ((fun v : E => u + v) ⁻¹' D.K) :=
    D.compact_K.isClosed.preimage (continuous_const.add continuous_id)
  have hprefix : range (D.disp D.base) ⊆ (fun v : E => u + v) ⁻¹' D.K := by
    rintro _ ⟨t, rfl⟩
    exact D.tile_subset _ (h t)
  exact fun v hv => closure_minimal hprefix hclosed (D.prefix_dense hv)

variable [NormedSpace ℝ E]

/-- A compact prefix set in a real normed space admits no nonzero inward translation. -/
theorem base_unique {u : E} (h : (D.base, u) ∈ D.graph) : u = 0 := by
  have hn (n : ℕ) : n • u ∈ D.K := by
    induction n with
    | zero => simpa using D.mem_K D.base_zero
    | succ n ih => simpa only [succ_nsmul, add_comm] using D.base_add_mem h _ ih
  obtain ⟨B, hB⟩ := D.compact_K.isBounded.exists_norm_le
  by_contra hu
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨n, hnB⟩ := exists_nat_gt (B / ‖u‖)
  have hbound := hB _ (hn n)
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hbound
  exact (not_lt_of_ge hbound) ((div_lt_iff₀ hpos).mp hnB)

variable [CompactSpace X] [T2Space X]

omit [NormedSpace ℝ E] [T2Space X] in
theorem compact_graph : IsCompact D.graph := by
  apply (isCompact_univ.prod D.compact_K).of_isClosed_subset D.closed_graph
  exact fun _ hp => ⟨mem_univ _, D.mem_K hp⟩

omit [NormedSpace ℝ E] [CompactSpace X] [T2Space X] in
/-- A closed forward-invariant set containing one point contains its dense orbit closure. -/
private theorem orbit_closed {s : Set X} (hs : IsClosed s) (hstep : ∀ x ∈ s, D.shift x ∈ s)
    {x : X} (hx : x ∈ s) (y : X) : y ∈ s := by
  apply closure_minimal (s := range fun n : ℕ => D.shift^[n] x) _ hs ((D.minimal x) y)
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hx
  | succ n ih =>
    change D.shift^[n.succ] x ∈ s
    rw [iterate_succ_apply']
    exact hstep _ ih

omit [NormedSpace ℝ E] in
theorem exists_lift (x : X) : ∃ u, (x, u) ∈ D.graph := by
  let s := Prod.fst '' D.graph
  have hstep (z : X) (hz : z ∈ s) : D.shift z ∈ s := by
    obtain ⟨⟨z, u⟩, hu, rfl⟩ := hz
    exact ⟨(_, _), D.transport hu, rfl⟩
  have hb : D.base ∈ s := ⟨(_, _), D.base_zero, rfl⟩
  obtain ⟨⟨_, u⟩, hu, rfl⟩ :=
    D.orbit_closed (D.compact_graph.image continuous_fst).isClosed hstep hb x
  exact ⟨u, hu⟩

/-- Closed projection of pairs of lifts at a prescribed displacement. -/
private def doubleGraph (c : E) : Set (X × E) :=
  D.graph ∩ (fun p : X × E => (p.1, p.2 + c)) ⁻¹' D.graph

omit [NormedSpace ℝ E] [T2Space X] in
private theorem compact_doubleGraph (c : E) : IsCompact (D.doubleGraph c) :=
  D.compact_graph.of_isClosed_subset
    (D.closed_graph.inter (D.closed_graph.preimage
      (continuous_fst.prodMk (continuous_snd.add continuous_const)))) inter_subset_left

theorem unique_lift {x : X} {u v : E} (hu : (x, u) ∈ D.graph) (hv : (x, v) ∈ D.graph) :
    u = v := by
  let c := v - u
  let s := Prod.fst '' D.doubleGraph c
  have hx : x ∈ s := ⟨(x, u), ⟨hu, by change (x, u + c) ∈ D.graph; simpa [c, add_comm] using hv⟩, rfl⟩
  have hs : IsClosed s := ((D.compact_doubleGraph c).image continuous_fst).isClosed
  have hstep (z : X) (hz : z ∈ s) : D.shift z ∈ s := by
    obtain ⟨⟨z, w⟩, ⟨hw, hwc⟩, rfl⟩ := hz
    refine ⟨(D.shift z, w + D.disp z 1), ⟨D.transport hw, ?_⟩, rfl⟩
    change (D.shift z, w + D.disp z 1 + c) ∈ D.graph
    rw [add_right_comm]
    exact D.transport hwc
  obtain ⟨⟨b, w⟩, ⟨hw, hwc⟩, hb⟩ := D.orbit_closed hs hstep hx D.base
  change b = D.base at hb
  subst b
  have h₁ : w = 0 := D.base_unique hw
  have h₂ : w + c = 0 := D.base_unique hwc
  rw [h₁, zero_add] at h₂
  exact (sub_eq_zero.mp h₂).symm

theorem existsUnique_lift (x : X) : ∃! u, (x, u) ∈ D.graph := by
  obtain ⟨u, hu⟩ := D.exists_lift x
  exact ⟨u, hu, fun _ hv => D.unique_lift hv hu⟩

noncomputable def lift (x : X) : E := (D.exists_lift x).choose

omit [NormedSpace ℝ E] in
theorem lift_spec (x : X) : (x, D.lift x) ∈ D.graph := (D.exists_lift x).choose_spec

theorem lift_shift (x : X) : D.lift (D.shift x) = D.lift x + D.disp x 1 :=
  D.unique_lift (D.lift_spec _) (D.transport (D.lift_spec x))

theorem continuous_lift : Continuous D.lift := by
  apply continuous_iff_isClosed.mpr
  intro F hF
  have eqn : D.lift ⁻¹' F = Prod.fst '' (D.graph ∩ Prod.snd ⁻¹' F) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, D.lift x), ⟨D.lift_spec x, hx⟩, rfl⟩
    · rintro ⟨⟨x,u⟩, ⟨hu, hF'⟩, rfl⟩
      change D.lift x ∈ F
      rwa [D.unique_lift (D.lift_spec x) hu]
  rw [eqn]
  exact ((D.compact_graph.of_isClosed_subset (D.closed_graph.inter (hF.preimage continuous_snd))
    inter_subset_left).image continuous_fst).isClosed

end PrefixModel
end Price
