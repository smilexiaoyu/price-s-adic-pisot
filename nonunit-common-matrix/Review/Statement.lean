import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Infix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! A standalone statement in Mathlib only. The proof is in Review/Proof.lean. -/
open MeasureTheory
namespace Review
variable {d : ℕ}

/-- The product of the first m list substitutions, applied from right to left. -/
def product (σ : ℕ → Fin d → List (Fin d)) : ℕ → Fin d → List (Fin d)
  | 0 => fun i => [i]
  | m+1 => fun i => (σ m i).flatMap (product σ m)

variable (B : ℕ → Fin d → List (Fin d))

def Two := {x : ℤ → Fin d | ∀ (b : ℤ) (r : ℕ), ∃ m i,
  (List.ofFn fun j : Fin r => x (b + (j.val : ℤ))) <:+: B m i}

def One := {x : ℕ → Fin d | ∀ (b r : ℕ), ∃ m i,
  (List.ofFn fun j : Fin r => x (b + j.val)) <:+: B m i}

def left (x : Two B) : Two B :=
  ⟨fun t => x.val (t+1), fun b r => by
    simpa only [add_right_comm b (1 : ℤ)] using x.property (b+1) r⟩

def rightInfiniteLeft (x : One B) : One B :=
  ⟨fun t => x.val (t+1), fun b r => by
    simpa only [Nat.add_right_comm b 1] using x.property (b+1) r⟩

/-- Existence and uniqueness are quantified over all invariant probabilities.
Only nonzero eigenfunctions with unit-modulus eigenvalues enter the span. -/
def Spectral {X : Type} [MeasurableSpace X] (T : X → X) : Prop :=
  (∃! μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ) ∧
  ∀ μ : Measure X, IsProbabilityMeasure μ → ∀ h : MeasurePreserving T μ μ,
    (Submodule.span ℂ {g : Lp ℂ 2 μ | g ≠ 0 ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      Lp.compMeasurePreservingₗᵢ ℂ T h g = c • g}).topologicalClosure = ⊤

def Claim : Prop :=
  ∀ d : ℕ, 0 < d → ∀ (σ : ℕ → Fin d → List (Fin d)) (M : Matrix (Fin d) (Fin d) ℤ),
    (∀ t i j, ((σ t j).count i : ℤ) = M i j) →
    (∃ r : ℕ, 0 < r ∧ ∀ i j, 0 < (M ^ r) i j) →
    Irreducible (M.map (Int.castRingHom ℚ)).charpoly →
    (∃ β : ℝ, 1 < β ∧
      (M.map (Int.castRingHom ℂ)).charpoly.IsRoot (β : ℂ) ∧
      ∀ z : ℂ, (M.map (Int.castRingHom ℂ)).charpoly.IsRoot z → z = (β : ℂ) ∨ ‖z‖ < 1) →
    Spectral (left (product σ)) ∧ Spectral (rightInfiniteLeft (product σ))

end Review
