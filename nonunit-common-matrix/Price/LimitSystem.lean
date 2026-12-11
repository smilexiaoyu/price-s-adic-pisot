import Price.Bound
import Price.Limits

/-! # A bounded limit of the actual PRIC prisms, with transfer of positive overlaps -/
open Matrix Filter Topology Set MeasureTheory
open scoped symmDiff
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ}

structure LimitSystem (h : PRIC σ n l) where
  cut : ℕ → ℕ
  f : A → ℝ
  g : A → ℝ
  K : A → Set (A → ℝ)
  increasing : StrictMono cut
  generic : GenericFreq f
  frequency : Tendsto (fun i => h.freq (cut i)) atTop (𝓝 f)
  height : Tendsto (fun j => ratio (mat σ 0 (cut j))) atTop (𝓝 g)
  positive : ∀ i, 0 < g i
  faithful : Function.Injective (fun v : A → ℤ => ∑ i, g i * (v i : ℝ))
  measurable : ∀ i, MeasurableSet (K i)
  finite : ∀ i, volume (K i) ≠ ⊤
  bounded : ∃ R : ℝ, (∀ j i, ∀ u ∈ h.band (cut j) i, ‖u‖ ≤ R) ∧ (∀ i, ∀ u ∈ K i, ‖u‖ ≤ R)
  mass : ∀ i, volume.real (K i) = h.degree * f i
  convergence : ∀ i, Tendsto (fun j => volume.real (h.band (cut j) i ∆ K i)) atTop (𝓝 0)

theorem PRIC.limit_exists (h : PRIC σ n l) : Nonempty (LimitSystem h) := by
  obtain ⟨b,φ,f,g,h0,hb,hφ,hf,hf',hg,hg',hinj,hs⟩ := h.synchronized
  obtain ⟨R,hR⟩ := h.uniform_band b h0 (fun j i => (hs j i).2)
  choose K hm hfin hinc ht hv using fun i => limit_of_bands (fun j => h.band (b j) i)
    (fun j => h.band_compact (b j) i) (fun j => (hs j i).1)
  refine ⟨⟨b ∘ φ,f,g,K,hb.comp hφ,hf,hf'.comp hφ.tendsto_atTop,hg,hg',hinj,hm,hfin,
    ⟨R,fun j => hR (φ j),?_⟩,?_,fun i => (ht i).comp hφ.tendsto_atTop⟩⟩
  · intro i u hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hinc i hu)
    exact hR j i u hj
  · intro i
    exact tendsto_nhds_unique_of_eventuallyEq (hv i)
      ((tendsto_pi_nhds.mp hf' i).const_mul h.degree)
      (Eventually.of_forall fun j => h.band_volume (b j) i)

namespace LimitSystem
variable {h : PRIC σ n l} (L : LimitSystem h)

theorem mark_limit (z : A → ℤ) (i : A) :
    Tendsto (fun j => volume (markSet (h.freq (L.cut j)) (h.band (L.cut j) i) z ∆
      markSet L.f (L.K i) z)) atTop (𝓝 0) := by
  have hv : Tendsto (fun j => piVec (h.freq (L.cut j)) z) atTop (𝓝 (piVec L.f z)) := by
    rw [tendsto_pi_nhds]
    intro a
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_pi_nhds.mp L.frequency a))
  have ht := ENNReal.tendsto_ofReal (translated_limit (L.measurable i) (L.finite i)
    (fun j => h.band_compact (L.cut j) i) (L.convergence i) hv)
  rw [ENNReal.ofReal_zero] at ht
  apply ht.congr
  intro j
  rw [measureReal_def]
  apply ENNReal.ofReal_toReal
  apply measure_ne_top_of_subset (symmDiff_subset_union ..)
  apply measure_union_ne_top
  · rw [measure_preimage_add]; exact (h.band_compact _ _).measure_lt_top.ne
  · rw [measure_preimage_add]; exact L.finite i

theorem exclude_shared_edge (z w : A → ℤ) (j k : A) (hne : z ≠ w ∨ j ≠ k)
    (hp : 0 < volume (markSet L.f (L.K j) z ∩ markSet L.f (L.K k) w)) :
    ∀ᶠ r in atTop, ∀ (i : A) (p q t u : List A),
      block σ 0 (L.cut r) j = p ++ i :: t → block σ 0 (L.cut r) k = q ++ i :: u →
      mat σ 0 (L.cut r) *ᵥ z + counts p ≠ mat σ 0 (L.cut r) *ᵥ w + counts q := by
  filter_upwards [positive_joint_eventually hp (L.mark_limit z j) (L.mark_limit w k)] with r hr
  intro i p q t u hj hk
  apply h.no_coincident_child 0 _ z w i j k p q t u hj hk hne
  rw [zero_add]
  exact hr

end LimitSystem
end Price.Directive
