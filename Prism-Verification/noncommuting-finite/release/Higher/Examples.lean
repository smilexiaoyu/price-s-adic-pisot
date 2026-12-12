import Higher.Main
import Higher.Regression

/-! The exact three-letter acceptance example and the binary specialization. -/
open Matrix Price Price.Directive
noncomputable section
namespace Sadic

open PaperLib.Pisot.Native hiding block incidence

/-- At block size one the arbitrary-dimensional norm criterion is exactly the binary one. -/
theorem binary_finite_family {J : Type*} [Finite J] (F : J → Mat 2)
    (hpos : ∀ b i j, 0 < F b i j) (hnz : ∀ b, (F b).det ≠ 0)
    (hsmall : ∀ b j, |(F b).det| < ∑ i, F b i j)
    (σ : Seq 2) (choice : ∀ k, ∃ b, incidence (σ k) = F b) :
    PureSystem (shift σ 0) := by
  let _ : AlphabetSize 2 := ⟨by decide⟩
  let _ : Nat.AtLeastTwo 2 := ⟨by decide⟩
  apply finite_family F hnz 1 (by decide) _ _ σ choice
  · intro w i j
    simpa [orderedProduct] using hpos (w 0) i j
  · intro w j
    simpa [orderedProduct,c2norm_two] using hsmall (w 0) j

namespace Example

def family : Bool → Mat 3 := fun b => if b then N else M

/-- This theorem quantifies over all image words having these column counts,
including every noncommuting switching sequence. -/
theorem all_orders (σ : Seq 3)
    (choice : ∀ k, incidence (σ k) = M ∨ incidence (σ k) = N) :
    PureSystem (shift σ 0) := by
  let _ : AlphabetSize 3 := ⟨by decide⟩
  let _ : Nat.AtLeastTwo 3 := ⟨by decide⟩
  have hgood (w : Fin 2 → Bool) :
      (∀ i j, 0 < orderedProduct family 2 w i j) ∧
      (∀ j, c2norm (orderedProduct family 2 w) < ∑ i, orderedProduct family 2 w i j) := by
    have he : orderedProduct family 2 w = family (w 0) * family (w 1) := by
      simp [orderedProduct]
    rw [he]
    cases h0 : w 0 <;> cases h1 : w 1
    · exact ⟨block_positive.1,block_small.1⟩
    · exact ⟨block_positive.2.1,block_small.2.1⟩
    · exact ⟨block_positive.2.2.1,block_small.2.2.1⟩
    · exact ⟨block_positive.2.2.2,block_small.2.2.2⟩
  apply finite_family family (by decide) 2 (by decide)
    (fun w => (hgood w).1) (fun w => (hgood w).2) σ
  intro k
  rcases choice k with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

end Example
end Sadic
