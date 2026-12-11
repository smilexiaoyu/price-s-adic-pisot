import Price.Conclusion

/-! # Explicit hypotheses and the Koopman conclusion, without the named conjecture -/
open Filter Topology MeasureTheory
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]

/-- An expanded form of the result. No spectral or geometric assumption occurs
among the hypotheses, and recurrence of the left direction is not needed. -/
theorem pric_explicit (σ : ℕ → A → List A) (n l : ℕ → ℕ)
    (hd : 2 ≤ Fintype.card A)
    (hne : ∀ s i, σ s i ≠ [])
    (hu : ∀ s, IsUnit (incidence (σ s)).det)
    (hn : StrictMono n) (hl : StrictMono l)
    (hp : ∃ b : ℕ, 0 < b ∧ ∃ B : Matrix A A ℤ,
      (∀ i j, 0 < B i j) ∧ ∀ k, b ≤ l k ∧ mat σ (l k - b) b = B)
    (hr : ∀ k j, j < l k → σ (n k + j) = σ j)
    (hi : ∀ s, ∀ᶠ m in atTop,
      Irreducible (((mat σ s m).map (Int.castRingHom ℚ)).charpoly))
    (hc : ∃ C : ℕ, ∀ k, ∀ u ∈ language σ (n k + l k), ∀ v ∈ language σ (n k + l k),
      u.length = v.length → ∀ i, |(u.count i : ℤ) - (v.count i : ℤ)| ≤ (C : ℤ)) :
    ∃ μ : Measure (space σ 0), IsProbabilityMeasure μ ∧
      (∃ hT : MeasurePreserving (shift σ 0) μ μ,
        (Submodule.span ℂ
          {f : Lp ℂ 2 μ | ∃ c : ℂ,
            Lp.compMeasurePreservingₗᵢ ℂ (shift σ 0) hT f = c • f}).topologicalClosure = ⊤) ∧
      ∀ ν : Measure (space σ 0), IsProbabilityMeasure ν →
        MeasurePreserving (shift σ 0) ν ν → ν = μ := by
  have H : PRIC σ n l := ⟨hd,hne,hu,hn,hl,hp,hr,hi,hc⟩
  obtain ⟨μ,hμ,⟨_,hs⟩,he⟩ := H.pure_discrete
  exact ⟨μ,hμ,hs,he⟩

end Price.Directive
