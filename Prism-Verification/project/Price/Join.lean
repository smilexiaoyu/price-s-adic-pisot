import Price.Book
import Price.Paint
import Price.Rich

/-! # Arbitrarily large windows, with uniformly many possible endpoint records -/
open Filter Topology MeasureTheory Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

theorem LimitSystem.recorded (L : LimitSystem h) :
    ∃ (K : ℕ) (R : ℝ), ∀ v : Fin (K+1) → A → ℤ,
      v 0 = 0 → (∀ i, ‖piVec L.f (v i)‖ ≤ 1) →
      ∀ n : ℕ, ∃ (y : A → ℝ) (m : ℤ) (S : Fin (K+1) → Finset (Edge A))
        (color : Fin (K+1) → Fin K), n ≤ (S 0).card ∧
        (∀ i, MarksLimit L y (v i) m (S i)) ∧
        (∀ i, ∀ e ∈ S i, ‖piVec L.f e.1‖ ≤ R ∧ |layerZ e.1| ≤ m) ∧
        ∀ i j, color i = color j → SlowChain L (traceChain (S i) - traceChain (S j)) := by
  classical
  obtain ⟨p⟩ := h.alphabet
  obtain ⟨B,hB⟩ := L.rich p
  obtain ⟨R,hR,hR'⟩ := L.bounded
  let bnd := |B|
  have hb : Bounds L R bnd := ⟨hR',hR,abs_nonneg B⟩
  obtain ⟨W,_,hW⟩ := L.parents_close (R+bnd+2)
  obtain ⟨K,hK⟩ := uniform_colors L.f L.fnorm (R+bnd+2) W
  refine ⟨K,R+bnd+2,?_⟩
  intro v hv hv' n
  obtain ⟨m,D,T,_,hD,hp,hf,hT,hDb,hTm⟩ := hB n
  obtain ⟨y,hy,S,hs,H⟩ := hb.samples v hv' m D hD hp hf
    (fun x hx => (hDb _ hx).trans (le_abs_self B))
  have hS (i) (e) (he : e ∈ S i) :
      ‖piVec L.f e.1‖ ≤ R+bnd+2 ∧ |layerZ e.1| ≤ m := by
    obtain ⟨hl,hh⟩ := (hs i e).mp he
    exact ⟨hb.limit_bound ((hDb y hy).trans (le_abs_self B))
      ((hv' i).trans one_le_two) e hh,hl⟩
  obtain ⟨c,hc⟩ := hK m S hS
  have hsub : T ⊆ S 0 := by
    intro e he
    refine (hs 0 e).mpr ⟨(hTm e he).1,?_⟩
    rw [hv,add_zero]
    exact (hTm e he).2 y hy
  refine ⟨y,m,S,c,hT.trans (card_le_card hsub),hs,hS,?_⟩
  intro i j hij
  apply Detected.slow (u := v i) (v := v j)
  intro δ hδ
  obtain ⟨β,hβ,hh⟩ := H δ hδ
  refine ⟨β,hβ,?_⟩
  filter_upwards [hh,hW] with r hr hw
  obtain ⟨E,hE,hvol,hdiam,hx⟩ := hr
  refine ⟨E,hE,hvol,hdiam,?_⟩
  intro e _ he
  have step (x) (heX : x ∈ E) : |L.inflation.val r (traceChain (S i) - traceChain (S j)) e| ≤ (total (mat σ 0 (L.cut r)))⁻¹ ∧
      probePoint h (L.cut r) e.1 x ∈ baseError h (L.cut r) (v i) (v j) e.2 := by
    obtain ⟨hxb,hg,ha⟩ := hx x heX
    have hn : Nearby σ (L.cut r) h x (v i) (v j) W := by
      intro z d c hd hc
      exact hw z d c (hb.cut_bound hxb (ha i).1 _ hd) (hb.cut_bound hxb (ha j).1 _ hc)
    exact L.match_error r x hg (ha i).2 (ha j).2 (hc i j hij) hn e he
  have hne : E.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.mp h0] at hvol
    exact (not_le.mpr hβ) (by simpa using hvol)
  obtain ⟨x,hxe⟩ := hne
  exact ⟨(step x hxe).1,fun z hz => (step z hz).2⟩

end Price.Directive
