import Price.Continuity

/-! # Unconditional proportionality across all levels and convergence in measure -/
open Filter Topology Set MeasureTheory
open scoped symmDiff
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ}

/-- A common constant, without a degree-one assumption. -/
theorem PRIC.all_volumes (h : PRIC σ n l) :
    ∃ r : ℝ, ∀ s i, volume.real (h.band s i) = r * h.freq s i :=
  h.volume_rigidity (V := fun s i => volume.real (h.band s i))
    (fun s m i => h.volume_step m _ _ (h.origin_spec s) (h.origin_spec _) i) h.band_control

/-- The actual total ambient volume of the unit-height prisms. -/
def PRIC.degree (h : PRIC σ n l) := ∑ i, volume.real (h.band 0 i)

theorem PRIC.band_volume (h : PRIC σ n l) (s : ℕ) (i : A) :
    volume.real (h.band s i) = h.degree * h.freq s i := by
  obtain ⟨r,hr⟩ := h.all_volumes
  have hh : h.degree = r := by
    unfold degree
    simp only [hr, ← Finset.mul_sum, h.freq_sum (h.freq_spec 0), mul_one]
  rw [hh,hr]

theorem PRIC.aligned_volume (h : PRIC σ n l) (s : ℕ) (x : space σ s) (hx : Aligned x) (i : A) :
    tileVol (h.freq s) x i = h.degree * h.freq s i := by
  rw [tileVol, h.tile_aligned_eq hx (h.origin_spec s)]
  exact h.band_volume s i

theorem PRIC.exact_volume_step (h : PRIC σ n l) (s m : ℕ) (x : space σ s)
    (y : space σ (s+m)) (hx : Aligned x) (hy : Aligned y) (i : A) :
    tileVol (h.freq s) x i * scale (block σ s m) (h.freq (s+m)) =
      ∑ j, num i (block σ s m j) * tileVol (h.freq (s+m)) y j := by
  simp only [h.aligned_volume _ x hx, h.aligned_volume _ y hy, h.transfer_identity]

theorem PRIC.band_return (h : PRIC σ n l) (s : ℕ) (i : A) :
    Tendsto (fun k => volume.real (h.band (n k+s) i ∆ h.band s i)) atTop (𝓝 0) := by
  apply compact_symmDiff volume (h.band_compact s i) (fun k => h.band_compact _ _)
    (h.band_in_open s i)
  simp only [h.band_volume]
  exact (tendsto_pi_nhds.mp (h.frequency_return s) i).const_mul _

end Price.Directive
