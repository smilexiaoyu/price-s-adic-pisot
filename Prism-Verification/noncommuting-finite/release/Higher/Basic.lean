import Moving.Main
open Matrix
noncomputable section
namespace Sadic
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Seq (n : ℕ) := Price.Directive.Seq (Fin n)
abbrev Vec (n : ℕ) := Fin n → ℝ
def normed {n : ℕ} (f : Vec n) := (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1
def between {n : ℕ} (M : Mat n) (f g : Vec n) :=
  ∃ r : ℝ, 0 < r ∧ M.map (Int.castRingHom ℝ) *ᵥ g = r • f
end Sadic
