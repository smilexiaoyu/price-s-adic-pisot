import Adic.Coordinates
import Adic.Volume
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

open MeasureTheory
namespace Frame
variable (c : Frame F) [Nat.AtLeastTwo AlphabetSize.card]

/-- Direct realization on the compact union of Rauzy pieces, measured with
the restriction of the ambient Haar measure normalized on this union. -/
structure TileExchange : Prop extends c.Explicit where
  domain : IsAddFundamentalDomain c.q.ker c.region c.ambient
  projection_law : MeasurePreserving c.q c.tileLaw c.Haar
  drawing_law : MeasurePreserving c.draw c.realization.source c.tileLaw
  decoding_law : MeasurePreserving c.readout c.tileLaw c.realization.source
  left_inverse : ∀ᵐ x ∂c.realization.source, c.readout (c.draw x) = x
  right_inverse : ∀ᵐ e ∂c.tileLaw, c.draw (c.readout e) = e
  translation_ae : ∀ᵐ x ∂c.realization.source,
    c.draw (c.T x) = c.rearrange (c.draw x)
  exchange_law : MeasurePreserving c.rearrange c.tileLaw c.tileLaw
  reads : ∀ i, ∀ᵐ e ∂c.tileLaw, e ∈ c.piece i ↔ (c.readout e).val 0 = i
  volume : ∀ i, c.ambient.real (c.piece i) = c.d.f i

theorem tileExchange : c.TileExchange where
  toExplicit := c.explicit c.result
  domain := c.fundamental _
  projection_law := c.projection_measure
  drawing_law := c.drawing_law
  decoding_law := c.readout_law
  left_inverse := c.back_ae
  right_inverse := c.forth_ae
  translation_ae := c.exchange_ae
  exchange_law := c.exchange_law
  reads := c.symbol
  volume := c.mass_formula
end Frame
end Prism

namespace Prism
variable {d : ℕ}

theorem full (hd : 2 ≤ d) (σ : Price.Directive.Seq (Fin d))
    (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ k, Price.Directive.incidence (σ k) = M)
    (hp : Primitive M) (hi : IrreduciblePisot M) :
    let _ : AlphabetSize d := ⟨by omega⟩
    let _ : Nat.AtLeastTwo AlphabetSize.card := ⟨hd⟩
    ∃ c : Frame (familyOf σ M hM), (familyOf σ M hM).directive c.w = σ ∧ c.TileExchange := by
  let _ : AlphabetSize d := ⟨by omega⟩
  let _ : Nat.AtLeastTwo AlphabetSize.card := ⟨hd⟩
  obtain ⟨c,hw,_⟩ := explicit_real_padic hd σ M hM hp hi
  exact ⟨c,hw,c.tileExchange⟩
end Prism
