import Price.Phase
import Price.Coding

/-! # Two-sided torus realization and Koopman spectrum from a null-overlap theorem -/

open Filter Topology Set Function MeasureTheory
noncomputable section
namespace Price

instance torusHaar (d : Type*) [Fintype d] : (haar d).IsAddHaarMeasure := by
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let _ : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
  unfold haar
  infer_instance

theorem PhaseCoding.torus_realization {d A I X : Type*} [Fintype d] [Countable A]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (C : PhaseCoding X (UnitAddTorus d) A I) (a : UnitAddTorus d)
    (hr : C.rotation = Homeomorph.addRight a)
    (hd : DenseRange fun m : ℕ => m • a)
    (ho : C.NullOverlaps (haar d)) :
    Nonempty (C.MeasuredRealization (haar d)) ∧ PureSystem C.shift := by
  let x := (C.onto 0).choose
  have hR : MeasurePreserving C.rotation (haar d) (haar d) := by
    rw [hr]
    exact measurePreserving_add_right (haar d) a
  have hu (μ : Measure (UnitAddTorus d)) (hμ : IsProbabilityMeasure μ)
      (hm : MeasurePreserving C.rotation μ μ) : μ = haar d := by
    rw [hr] at hm
    exact invariantProbability_eq_haar (haar d) μ a hd hm
  let M := C.realize (haar d) x hR ho hu
  refine ⟨⟨M⟩, M.source, M.probability, ?_, M.unique⟩
  let _ := M.probability
  have hs : MeasurePreserving (C.decode x) (haar d) M.source := ⟨C.measurable_decode x, rfl⟩
  refine spectrum_of_inverse inferInstance M.invariant M.projects hs ?_ ?_ (torus_spectrum a)
  · exact M.source_conull.mono fun y hy => C.decode_phase x y hy
  · intro y
    rw [C.intertwines, hr, add_comm]
    rfl

namespace Directive

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

/-- The geometric input is stated solely in terms of concrete projected prefix sets.
Only intersections for *different* symbols are needed. -/
def Separated (f : A → ℝ) (x : space σ s) (p : A) : Prop :=
  ∀ i j : A, i ≠ j → haar (Coord p) (cell p f x i ∩ cell p f x j) = 0

variable [TopologicalSpace A] [DiscreteTopology A]
variable [MeasurableSpace A] [BorelSpace A]

theorem PRIC.realize_of_separated (h : PRIC σ n l) (x : space σ s) (p : A)
    (hd : DenseRange fun m : ℕ => m • vector p (h.freq s))
    (ho : Separated (h.freq s) x p) :
    Nonempty ((h.coding x p hd).MeasuredRealization (haar (Coord p))) ∧
    PureSystem (shift σ s) :=
  (h.coding x p hd).torus_realization (vector p (h.freq s)) rfl hd ho

/-- The target, using the concrete two-sided language and the full complex L² space. -/
def PisotConclusion (σ : Seq A) : Prop := PureSystem (shift σ 0)

theorem PRICE_of_geometric_input (h : PRICE σ)
    (cover : ∀ (u v : ℕ → ℕ) (H : PRIC σ u v),
      ∃ (x : space σ 0) (p : A), (DenseRange fun m : ℕ => m • vector p (H.freq 0)) ∧
        Separated (H.freq 0) x p) : PisotConclusion σ := by
  obtain ⟨u, v, H, _⟩ := h
  obtain ⟨x, p, hd, ho⟩ := cover u v H
  exact (H.realize_of_separated x p hd ho).2

end Directive
end Price
