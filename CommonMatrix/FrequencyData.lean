import CommonMatrix.UniformBalance

open Matrix Filter Topology
open Price Price.Directive
namespace CommonMatrix
variable {A I : Type*} [Fintype A] [DecidableEq A]

/-- Shared frequency and contraction data for all the directives. -/
structure FrequencyData (F : Family A I) where
  family : PisotFamily F
  β : ℝ
  expanding : 1 < β
  freq : A → ℝ
  normalized : (∑ i, freq i) = 1
  eigen : (F.matrix.map (Int.castRingHom ℝ)) *ᵥ freq = β • freq
  decay : ∀ i j, Summable (fun n => |columnError F.matrix freq n i j|)
  bound : ℝ
  discrepancy : ∀ w s, Discrepancy (F.directive w) s freq bound
  positive : ∀ i, 0 < freq i
  dense_rotation : ∀ p, DenseRange (fun k : ℕ => k • vector p freq)

theorem PisotFamily.frequencyData [Fintype I] [Nonempty I] {F : Family A I}
    (h : PisotFamily F) : Nonempty (FrequencyData F) := by
  obtain ⟨β, f, hβ, hnorm, he, hs⟩ := h.summable_columns
  let _ := h.alphabet
  obtain ⟨D, hD⟩ := F.uniform_discrepancy_of_summable hs
  obtain ⟨a⟩ := ‹Nonempty I›
  let w : ℕ → I := fun _ => a
  obtain ⟨n, l, H⟩ := h.recurrent_pric w (fun _ N => ⟨N, le_rfl, fun _ _ => rfl⟩)
  have hf : f = H.freq 0 := H.freq_unique ⟨D, hD w 0⟩ (H.freq_spec 0)
  exact ⟨⟨h, β, hβ, f, hnorm, he, hs, D, hD, hf ▸ H.freq_pos 0, hf ▸ H.dense_rotation 0⟩⟩

theorem FrequencyData.freq_eq {F : Family A I} (d : FrequencyData F)
    {w : ℕ → I} {n l : ℕ → ℕ} (H : PRIC (F.directive w) n l) (s : ℕ) :
    d.freq = H.freq s := H.freq_unique ⟨_, d.discrepancy w s⟩ (H.freq_spec s)

end CommonMatrix
