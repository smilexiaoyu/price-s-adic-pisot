import Higher.Positive
import Higher.Products
import Higher.Rename

/-!
The arbitrary finite alphabet theorem, using the original zero-level legal shift.
All products retain the order of their actual substitution layers.
-/
open Matrix Price Price.Directive
noncomputable section
namespace Sadic

open PaperLib.Pisot.Native hiding block incidence

/-- Fixed-length positive contracting blocks suffice for every directive and every word order. -/
theorem finite_family {n : ℕ} [AlphabetSize n] [Nat.AtLeastTwo n]
    {J : Type*} [Finite J] (F : J → Mat n)
    (hnz : ∀ j, (F j).det ≠ 0) (L : ℕ) (hL : 0 < L)
    (hpos : ∀ w : Fin L → J, ∀ i j, 0 < orderedProduct F L w i j)
    (hsmall : ∀ w : Fin L → J, ∀ j,
      c2norm (orderedProduct F L w) < ∑ i, orderedProduct F L w i j)
    (σ : Seq n) (choice : ∀ k, ∃ j, incidence (σ k) = F j) :
    PureSystem (shift σ 0) := by
  let _ := Fintype.ofFinite J
  have hd (s : ℕ) : (incidence (σ s)).det ≠ 0 := by
    obtain ⟨j,hj⟩ := choice s
    rw [hj]
    exact hnz j
  apply pure_of_group hd hL
  apply positive_finite_family (orderedProduct F L)
    (fun w => ⟨hpos w,orderedProduct_nz F hnz L w,hsmall w⟩) (group σ L)
  exact group_matrix_choice σ F choice L

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The second-compound column norm in the fixed numbering of a finite alphabet.
The entries are the actual integer two-by-two minors; the numbering supplies only their order. -/
def compoundNorm (M : Matrix A A ℤ) : ℤ :=
  c2norm (reindex (Fintype.equivFin A) (Fintype.equivFin A) M)

variable [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

/-- Arbitrary finite alphabets, arbitrary noncommuting switches, and arbitrary image-word orders.
The incidence condition itself gives nonnegativity at each actual layer. -/
theorem finite_alphabet (hcard : 2 ≤ Fintype.card A)
    {J : Type*} [Finite J] (F : J → Matrix A A ℤ)
    (hnz : ∀ j, (F j).det ≠ 0) (L : ℕ) (hL : 0 < L)
    (hpos : ∀ w : Fin L → J, ∀ i j, 0 < orderedProduct F L w i j)
    (hsmall : ∀ w : Fin L → J, ∀ j,
      compoundNorm (orderedProduct F L w) < ∑ i, orderedProduct F L w i j)
    (σ : Price.Directive.Seq A) (choice : ∀ k, ∃ j, incidence (σ k) = F j) :
    PureSystem (shift σ 0) := by
  let _ : AlphabetSize (Fintype.card A) := ⟨by omega⟩
  let _ : Nat.AtLeastTwo (Fintype.card A) := ⟨hcard⟩
  let e := Fintype.equivFin A
  let F' : J → Mat (Fintype.card A) := fun j => reindex e e (F j)
  apply pure_of_rename e σ 0
  apply finite_family F' _ L hL _ _ (Powers.rename e σ)
  · intro k
    obtain ⟨j,hj⟩ := choice k
    refine ⟨j,?_⟩
    rw [Powers.rename_matrix,hj]
  · intro j
    simpa only [F',det_reindex_self] using hnz j
  · intro w i j
    change 0 < orderedProduct (fun b => reindex e e (F b)) L w i j
    rw [orderedProduct_reindex]
    exact hpos w (e.symm i) (e.symm j)
  · intro w j
    change c2norm (orderedProduct (fun b => reindex e e (F b)) L w) <
      ∑ i, orderedProduct (fun b => reindex e e (F b)) L w i j
    simp only [orderedProduct_reindex,column_reindex]
    exact hsmall w (e.symm j)

end Sadic
