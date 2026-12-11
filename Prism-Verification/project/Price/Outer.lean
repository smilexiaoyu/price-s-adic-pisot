import Price.TileReturn
import Price.Prism
import Price.Rigidity

/-! # Upper semicontinuity from compact return of the concrete prisms -/
open Filter Topology Set MeasureTheory Metric
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ}

def PRIC.origin (h : PRIC σ n l) (s : ℕ) : space σ s := (h.aligned s).choose

theorem PRIC.origin_spec (h : PRIC σ n l) (s : ℕ) : Aligned (h.origin s) :=
  (h.aligned s).choose_spec

def PRIC.band (h : PRIC σ n l) (s : ℕ) (i : A) : Set (A → ℝ) :=
  prism (h.freq s) (tile (h.freq s) (h.origin s) i)

theorem PRIC.band_compact (h : PRIC σ n l) (s : ℕ) (i : A) : IsCompact (h.band s i) :=
  h.prism_compact (h.origin s) i

theorem PRIC.band_in_open (h : PRIC σ n l) (s : ℕ) (i : A) (U : Set (A → ℝ))
    (ho : IsOpen U) (hu : h.band s i ⊆ U) :
    ∀ᶠ k in atTop, h.band (n k+s) i ⊆ U := by
  obtain ⟨δ,hδ,hb⟩ := (h.band_compact s i).exists_thickening_subset_open ho hu
  filter_upwards [h.tile_return s (half_pos hδ),
    Metric.tendsto_nhds.mp (h.frequency_return s) _ (half_pos hδ)] with k hk hf
  rintro _ ⟨v,hv,t,ht,rfl⟩
  obtain ⟨w,hw,hd⟩ := (hk _ _ (h.origin_spec s) (h.origin_spec _) i).1 v hv
  apply hb
  refine mem_thickening_iff.mpr ⟨w + t • h.freq s, ⟨w,hw,t,ht,rfl⟩, ?_⟩
  rw [dist_eq_norm] at hd hf ⊢
  rw [add_sub_add_comm, ← smul_sub]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have hh := mul_le_of_le_one_left (norm_nonneg (h.freq (n k+s)-h.freq s)) ht.2
  linarith

theorem PRIC.band_upper (h : PRIC σ n l) (s : ℕ) (i : A) {d : ℝ}
    (hd : volume.real (h.band s i) < d) :
    ∀ᶠ k in atTop, volume.real (h.band (n k+s) i) < d := by
  have hh : volume (h.band s i) < ENNReal.ofReal d :=
    (ENNReal.lt_ofReal_iff_toReal_lt (h.band_compact s i).measure_lt_top.ne).mpr hd
  obtain ⟨U,hu,ho,hm⟩ := Set.exists_isOpen_lt_of_lt _ _ hh
  filter_upwards [h.band_in_open s i U ho hu] with k hk
  exact ENNReal.toReal_lt_of_lt_ofReal ((measure_mono hk).trans_lt hm)

theorem PRIC.band_control (h : PRIC σ n l) (i : A) (c : ℝ)
    (hi : volume.real (h.band 0 i) < c * h.freq 0 i) :
    ∀ᶠ k in atTop, volume.real (h.band (n k) i) < c * h.freq (n k) i := by
  obtain ⟨d,hd,hc⟩ := exists_between hi
  have ht := (tendsto_pi_nhds.mp (h.frequency_return 0) i).const_mul c
  filter_upwards [h.band_upper 0 i hd,ht.eventually_const_lt hc] with k hk hh
  simpa using hk.trans hh

end Price.Directive
