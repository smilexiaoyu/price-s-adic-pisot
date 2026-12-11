import Price.Statement
import Price.Tiling
import Price.OneSide

/-! # The full geometric and spectral statement for unimodular PRICE sequences -/

namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {σ : Seq A} {n l : ℕ → ℕ}

/-- All conclusions use the same directive, base frequency and omitted coordinate.
The two conjugacies are to the same translation with Haar probability. -/
def GeometricSpectrum (H : PRIC σ n l) (p : A) : Prop :=
  H.degree = 1 ∧ LatticeTiling (H.flat p) ∧
  Nonempty ((H.coding (H.origin 0) p (H.dense_rotation 0 p)).MeasuredRealization
    (haar (Coord p))) ∧
  Nonempty ((H.oneCoding p).MeasuredRealization (haar (Coord p))) ∧
  PureSystem (shift σ 0) ∧ PureSystem (oneShift σ)

theorem PRIC.complete (H : PRIC σ n l) (p : A) : GeometricSpectrum H p :=
  ⟨H.degree_eq_one, H.rauzy_tiling p, (H.realization p).1,
    (H.one_sided p).1, H.pure_discrete, (H.one_sided p).2⟩

/-- The PRICE specialization. The left-vector hypothesis need not be supplied
for the stronger PRIC theorem above. -/
theorem price_s_adic_pisot (hs : PRICE σ) :
    ∃ (n l : ℕ → ℕ) (H : PRIC σ n l), RecurrentLeft σ n ∧ ∀ p : A, GeometricSpectrum H p := by
  obtain ⟨n,l,H,hE⟩ := hs
  exact ⟨n,l,H,hE,H.complete⟩

end Price.Directive
