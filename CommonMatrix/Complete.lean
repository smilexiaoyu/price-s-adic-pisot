import CommonMatrix.Target
import CommonMatrix.ActualPrisms
import CommonMatrix.PrismVolume
import CommonMatrix.MassTransfer

/-! The common-incidence-matrix S-adic Pisot theorem for arbitrary directives. -/

open Matrix Set MeasureTheory
open Price Price.Directive
namespace CommonMatrix

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
  [TopologicalSpace A] [DiscreteTopology A] {F : Family A I}

/-- Every aligned prism has volume at most its normalized letter frequency. -/
theorem FrequencyData.prism_bounds (d : FrequencyData F) (w : ℕ → I)
    {x : space (F.directive w) 0} (hx : Aligned x) (i : A) :
    volume.real (prism d.freq (tile d.freq x i)) ≤ d.freq i := by
  classical
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let _ := d.family.alphabet
  have hr (v : ℕ → I) (hv : RecurrentPoint leftShift v) (j : A) :
      volume.real (d.fiber v j) ≤ d.freq j := by
    obtain ⟨n,l,H⟩ := d.family.recurrent_pric v hv.prefixRecurrent
    rw [d.fiber_eq_price H j, H.band_volume, H.degree_eq_one, one_mul, d.freq_eq H 0]
  have hall := mass_le_of_recurrent leftShift continuous_leftShift
    (fun i j => (F.matrix i j : ℝ)) (fun i j => by exact_mod_cast F.matrix_nonneg i j)
    d.freq d.positive d.β (zero_lt_one.trans d.expanding) (fun i => congrFun d.eigen i)
    (fun v i => volume.real (d.fiber v i)) d.usc_mass d.mass_step hr
  exact (measureReal_mono (d.aligned_prism_subset w hx i)
    (d.fiber_compact w i).measure_lt_top.ne).trans (hall w i)

variable [MeasurableSpace A] [BorelSpace A]

/-- A single normalized frequency supplies both measurable conjugacies for
every directive. In the PRICE quotient convention the translation vector has
coordinates `-d.freq i` modulo one, with the pivot coordinate omitted. -/
theorem PisotFamily.torus_realizations (h : PisotFamily F) :
    ∃ d : FrequencyData F, ∀ (w : ℕ → I) (p : A),
      Nonempty ((d.coding (d.origin w 0) p (d.dense_rotation p)).MeasuredRealization
        (haar (Coord p))) ∧
      Nonempty ((d.oneCoding (w := w) p).MeasuredRealization (haar (Coord p))) ∧
      PureSystem (shift (F.directive w) 0) ∧ PureSystem (oneShift (F.directive w)) := by
  obtain ⟨d⟩ := h.frequencyData
  refine ⟨d, fun w p => ?_⟩
  have hm := d.cellMass_le_of_prism_bounds w p (d.prism_bounds w (d.origin_spec w 0))
  have hs := (d.mass_iff (d.origin w 0) p).mp hm
  have two := (d.coding (d.origin w 0) p (d.dense_rotation p)).torus_realization
    (vector p d.freq) rfl (d.dense_rotation p) hs
  have one := (d.oneCoding (w := w) p).torus_realization
    (vector p d.freq) rfl (d.dense_rotation p) hs
  exact ⟨two.1,one.1,two.2,one.2⟩

/-- The unweakened one- and two-sided spectral statement. -/
theorem pureDiscreteConjecture (A I : Type*) [Fintype A] [DecidableEq A]
    [Fintype I] [Nonempty I] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] : PureDiscreteConjecture A I := by
  intro F h w
  obtain ⟨p⟩ := h.alphabet
  obtain ⟨d,hd⟩ := h.torus_realizations
  exact (hd w p).2.2

end CommonMatrix
