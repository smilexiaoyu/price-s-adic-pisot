import Commute.Main
open Matrix
noncomputable section
namespace Drift
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Seq := Price.Directive.Seq (Fin 2)
abbrev Vec := Fin 2 → ℝ
def normed (f : Vec) := (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1
def between (M : Mat) (f g : Vec) := ∃ r : ℝ, 0 < r ∧ M.map (Int.castRingHom ℝ) *ᵥ g = r • f
def tight (M : Mat) (q : ℝ) := ∀ j, |(M.det : ℝ)| ≤ q * ∑ i, (M i j : ℝ)
end Drift
