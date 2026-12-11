import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Maps.Basic

/-! # Upper semicontinuity of measures of compact fibers

A compact graph suffices. In particular, neither continuity of chosen origins
nor a zero-measure boundary assertion is needed for this step.
-/

open Set Filter Topology MeasureTheory

namespace CommonMatrix

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace E] {K : X → Set E}

/-- Fibers of a compact graph eventually lie in every open neighborhood of
the fiber at the limiting point. -/
theorem eventually_subset_of_compact_graph
    (hgraph : IsCompact {p : X × E | p.2 ∈ K p.1})
    (x : X) {U : Set E} (hU : IsOpen U) (hKU : K x ⊆ U) :
    ∀ᶠ y in 𝓝 x, K y ⊆ U := by
  let B : Set (X × E) := {p | p.2 ∈ K p.1} ∩ Prod.snd ⁻¹' Uᶜ
  have hB : IsCompact B := hgraph.inter_right (hU.isClosed_compl.preimage continuous_snd)
  have hclosed : IsClosed (Prod.fst '' B) := (hB.image continuous_fst).isClosed
  have hx : x ∉ Prod.fst '' B := by
    rintro ⟨⟨y, z⟩, ⟨hz, hn⟩, he⟩
    change y = x at he
    subst y
    exact hn (hKU hz)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
  intro z hz
  by_contra hn
  exact hy ⟨(y, z), ⟨hz, hn⟩, rfl⟩

omit [T2Space X] in
/-- A closed graph inside a common compact bound is compact over a compact
parameter space. -/
theorem compact_graph_of_closed [CompactSpace X]
    (hgraph : IsClosed {p : X × E | p.2 ∈ K p.1})
    {C : Set E} (hC : IsCompact C) (hKC : ∀ x, K x ⊆ C) :
    IsCompact {p : X × E | p.2 ∈ K p.1} := by
  apply (isCompact_univ.prod hC).of_isClosed_subset hgraph
  intro p hp
  exact ⟨mem_univ _, hKC p.1 hp⟩

variable [MeasurableSpace E]

/-- Measures of the fibers of a compact graph are upper semicontinuous for
every outer regular measure. -/
theorem upperSemicontinuous_measure_of_compact_graph
    (μ : Measure E) [μ.OuterRegular]
    (hgraph : IsCompact {p : X × E | p.2 ∈ K p.1}) :
    UpperSemicontinuous (fun x => μ (K x)) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U, hKU, hU, hμU⟩ := (K x).exists_isOpen_lt_of_lt r hx
  filter_upwards [eventually_subset_of_compact_graph hgraph x hU hKU] with y hy
  exact (measure_mono hy).trans_lt hμU

/-- The real-valued volume version. Finiteness follows from the compact
projection of the graph, so no boundary or measurability hypothesis on a
chosen representative is being suppressed. -/
theorem upperSemicontinuous_measureReal_of_compact_graph
    (μ : Measure E) [μ.OuterRegular] [IsFiniteMeasureOnCompacts μ]
    (hgraph : IsCompact {p : X × E | p.2 ∈ K p.1}) :
    UpperSemicontinuous (fun x => μ.real (K x)) := by
  have hfin (x : X) : μ (K x) ≠ ⊤ := by
    apply measure_ne_top_of_subset (s := Prod.snd '' {p : X × E | p.2 ∈ K p.1})
    · intro z hz
      exact ⟨(x, z), hz, rfl⟩
    · exact (hgraph.image continuous_snd).measure_lt_top.ne
  have hμ := upperSemicontinuous_measure_of_compact_graph μ hgraph
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change (μ (K x)).toReal < r at hx
  have hr : 0 ≤ r := (ENNReal.toReal_nonneg.trans_lt hx).le
  have hx' : μ (K x) < ENNReal.ofReal r := by
    apply (ENNReal.toReal_lt_toReal (hfin x) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hr] using hx
  filter_upwards [(hμ.isOpen_preimage (ENNReal.ofReal r)).mem_nhds hx'] with y hy
  exact ENNReal.toReal_lt_of_lt_ofReal hy

end CommonMatrix

namespace CommonMatrix

variable {X : Type*} [TopologicalSpace X]

/-- Positive constant normalization preserves upper semicontinuity. -/
theorem upperSemicontinuous_div_pos_const {v : X → ℝ}
    (hv : UpperSemicontinuous v) {c : ℝ} (hc : 0 < c) :
    UpperSemicontinuous (fun x => v x / c) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  have he : {x | v x / c < r} = {x | v x < r * c} := by
    ext x
    exact div_lt_iff₀ hc
  change IsOpen {x | v x / c < r}
  rw [he]
  exact hv.isOpen_preimage (r * c)

end CommonMatrix
