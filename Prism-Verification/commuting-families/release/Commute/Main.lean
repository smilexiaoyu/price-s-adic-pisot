import Commute.Gaps
import Powers.Alphabet

/-! No prescribed order on the words and no nonunit hypothesis. -/
open Matrix CommonMatrix Price Price.Directive
open Powers (rename rename_language rename_matrix rename_power rename_pisot realize)
noncomputable section
namespace Twin

variable {A J : Type*} [Fintype A] [DecidableEq A]

def allRules (hn : 2 ≤ Fintype.card A) (M : J → Matrix A A ℤ)
    (h : ∀ t i j, 0 ≤ M t i j) (hp : ∀ t, Primitive (M t))
    (hi : ∀ t, IrreduciblePisot (M t)) (hc : ∀ a b, Commute (M a) (M b))
    (first : J) : Bank A J where
  core t := ⟨fun _ => (realize (M t) (h t)).choose, M t,
    fun _ => (realize (M t) (h t)).choose_spec⟩
  ok t := ⟨hn,hp t,Nonunit.det_ne_zero (M t) (hi t),hi t⟩
  comm := hc
  first := first

variable {n : ℕ}

theorem uniform_all [PaperLib.Pisot.Native.AlphabetSize n]
    [Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card] [Fintype J]
    (hn : 2 ≤ Fintype.card (Fin n)) (M : J → Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ t i j, 0 ≤ M t i j) (hp : ∀ t, Primitive (M t))
    (hi : ∀ t, IrreduciblePisot (M t)) (hc : ∀ a b, Commute (M a) (M b)) (first : J) :
    let F := allRules hn M h hp hi hc first
    ∃ (d : Frame F) (N : ℕ), ∀ (w : F.Path) (s : ℕ),
      ∃ p ≤ N, ∀ i j, ∀ z ∈ d.data.Pool,
        PaperLib.Pisot.Native.PositiveParentOverlap d.data.ℓ i j z →
          Nonunit.Hit (B F w s p) i j z := by
  obtain ⟨d⟩ := (allRules hn M h hp hi hc first).frame
  exact ⟨d,d.uniform⟩

theorem family_gaps [PaperLib.Pisot.Native.AlphabetSize n] [Fintype J] (hn : 2 ≤ n) (M : J → Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ t i j, 0 ≤ M t i j) (hp : ∀ t, Primitive (M t))
    (hi : ∀ t, IrreduciblePisot (M t)) (hc : ∀ a b, Commute (M a) (M b))
    (σ : Price.Directive.Seq (Fin n)) (he : ∀ k, ∃ j, incidence (σ k) = M j) :
    Nonunit.Gaps σ := by
  let _ : Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card := ⟨hn⟩
  choose j hj using he
  let F := allRules (by simpa using hn) M h hp hi hc (j 0)
  let w : F.Path := fun k => ⟨j k,σ k,hj k⟩
  obtain ⟨d⟩ := F.frame
  exact d.gaps w

section
variable [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

/-- Finite commuting families on an arbitrary finite discrete alphabet. -/
theorem finite_family [Fintype J] (hn : 2 ≤ Fintype.card A) (M : J → Matrix A A ℤ)
    (h : ∀ t i j, 0 ≤ M t i j) (hp : ∀ t, Primitive (M t))
    (hi : ∀ t, IrreduciblePisot (M t)) (hc : ∀ a b, Commute (M a) (M b))
    (σ : Price.Directive.Seq A) (he : ∀ k, ∃ j, incidence (σ k) = M j) :
    Price.PureSystem (Price.Directive.shift σ 0) := by
  let _ : PaperLib.Pisot.Native.AlphabetSize (Fintype.card A) := ⟨by omega⟩
  let e := Fintype.equivFin A
  let P := fun t => reindex e e (M t)
  have hP (t i j) : 0 ≤ P t i j := h t (e.symm i) (e.symm j)
  have hp' (t) : Primitive (P t) := by
    obtain ⟨m,hm,hh⟩ := hp t
    refine ⟨m,hm,fun i j => ?_⟩
    unfold P
    rw [← rename_power]
    exact hh (e.symm i) (e.symm j)
  have hc' (a b) : Commute (P a) (P b) :=
    (hc a b).map (Matrix.reindexRingEquiv ℤ e)
  choose j hj using he
  let F := allRules hn M h hp hi hc (j 0)
  let w : F.Path := fun k => ⟨j k,σ k,hj k⟩
  have hgaps := family_gaps hn P hP hp' (fun t => rename_pisot e (M t) (hi t)) hc'
    (rename e σ) (fun k => ⟨j k,by rw [rename_matrix,hj]⟩)
  have hchunks : Nonunit.Chunks (shift σ 0) (fun x => x.val) := by
    obtain ⟨C,hC,hgaps⟩ := hgaps
    refine ⟨C,hC,fun R hR => (hgaps R hR).mono fun k hk x z => ?_⟩
    obtain ⟨j,hj,heq⟩ := hk _ (rename_language e σ 0 (x.property z (k+C*R))) (by simp)
    refine ⟨j,hj,fun t ht => ?_⟩
    have hl : j*R+t < C*R := by
      have := Nat.mul_le_mul_right R (show j+1 ≤ C from hj)
      rw [Nat.succ_mul] at this
      omega
    have hh := heq t ht
    rw [List.getElem?_map,List.getElem?_map,window_at _ _ _ _ (by omega),
      window_at _ _ _ _ (by omega)] at hh
    rw [shift_iterate,shift_iterate]
    exact e.injective (Option.some.inj hh)
  have hmean := hchunks.sparse.mean (fun i => (continuous_apply i).comp continuous_subtype_val)
    Subtype.val_injective
  let _ : Nonempty (space σ 0) := (F.nonempty w 0).to_subtype
  exact hmean.pure (Price.Directive.shift σ 0).continuous (F.minimal w 0)

/-- The requested two-generator statement, also for unit or mixed determinant. -/
theorem commuting_pair (hn : 2 ≤ Fintype.card A) (M N : Matrix A A ℤ)
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j)
    (hp : Primitive M) (hp' : Primitive N)
    (hi : IrreduciblePisot M) (hi' : IrreduciblePisot N) (hc : Commute M N)
    (σ : Price.Directive.Seq A)
    (he : ∀ k, incidence (σ k) = M ∨ incidence (σ k) = N) :
    Price.PureSystem (Price.Directive.shift σ 0) := by
  let D : Bool → Matrix A A ℤ := fun b => if b then N else M
  apply finite_family hn D _ _ _ _ σ
  · intro k
    rcases he k with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro (_|_)
    · exact hM
    · exact hN
  · rintro (_|_)
    · exact hp
    · exact hp'
  · rintro (_|_)
    · exact hi
    · exact hi'
  · rintro (_|_) (_|_)
    · exact Commute.refl M
    · exact hc
    · exact hc.symm
    · exact Commute.refl N
end

theorem pair (hn : 2 ≤ n) (M N : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j)
    (hp : Primitive M) (hp' : Primitive N)
    (hi : IrreduciblePisot M) (hi' : IrreduciblePisot N) (hc : Commute M N)
    (σ : Price.Directive.Seq (Fin n))
    (he : ∀ k, incidence (σ k) = M ∨ incidence (σ k) = N) :
    Price.PureSystem (Price.Directive.shift σ 0) :=
  commuting_pair (by simpa using hn) M N hM hN hp hp' hi hi' hc σ he

end Twin
