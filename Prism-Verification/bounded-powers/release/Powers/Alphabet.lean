import Powers.Main
import Mathlib.Data.List.Count
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The two-sided spectrum statement with an arbitrary finite type as alphabet. -/
open Matrix CommonMatrix Price Price.Directive
noncomputable section
namespace Powers

variable {A B' : Type*}

def rename (e : A ≃ B') (σ : Price.Directive.Seq A) : Price.Directive.Seq B' :=
  fun k a => (σ k (e.symm a)).map e

theorem rename_block (e : A ≃ B') (σ : Price.Directive.Seq A) (s n : ℕ) (a : A) :
    block (rename e σ) s n (e a) = (block σ s n a).map e := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [block,rename,Equiv.symm_apply_apply,List.flatMap_map,List.map_flatMap]
    apply congrArg (List.flatMap · (σ (s+n) a))
    funext b
    exact ih b

theorem rename_language (e : A ≃ B') (σ : Price.Directive.Seq A) (s : ℕ)
    {u : List A} (hu : u ∈ language σ s) :
    u.map e ∈ language (rename e σ) s := by
  obtain ⟨n,a,h⟩ := hu
  refine ⟨n,e a,?_⟩
  rw [rename_block]
  obtain ⟨x,y,he⟩ := h
  exact ⟨x.map e,y.map e,by rw [← he,List.map_append,List.map_append]⟩

variable [Fintype A] [DecidableEq A] [Fintype B'] [DecidableEq B']

omit [Fintype A] [Fintype B'] in
theorem rename_matrix (e : A ≃ B') (σ : Price.Directive.Seq A) (k : ℕ) :
    incidence (rename e σ k) = reindex e e (incidence (σ k)) := by
  ext i j
  obtain ⟨a,rfl⟩ := e.surjective i
  change (((σ k (e.symm j)).map e).count (e a) : ℤ) =
    ((σ k (e.symm j)).count (e.symm (e a)) : ℤ)
  rw [List.count_map_of_injective _ _ e.injective,Equiv.symm_apply_apply]

theorem rename_power (e : A ≃ B') (M : Matrix A A ℤ) (p : ℕ) :
    reindex e e (M ^ p) = (reindex e e M) ^ p :=
  map_pow (Matrix.reindexRingEquiv ℤ e) M p

theorem rename_pisot (e : A ≃ B') (M : Matrix A A ℤ) (h : IrreduciblePisot M) :
    IrreduciblePisot (reindex e e M) := by
  have hr (R : Type) [CommRing R] :
      ((reindex e e M).map (Int.castRingHom R)).charpoly =
        (M.map (Int.castRingHom R)).charpoly :=
    Matrix.charpoly_reindex e (M.map (Int.castRingHom R))
  unfold IrreduciblePisot
  rw [hr ℚ, hr ℂ]
  exact h

variable [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

/-- Any finite discrete alphabet. The hypotheses imply non-erasure, and no
determinant restriction is needed. -/
theorem finite_alphabet (hn : 2 ≤ Fintype.card A) (M : Matrix A A ℤ)
    (h : ∀ i j, 0 ≤ M i j) (hp : Primitive M) (hi : IrreduciblePisot M)
    (Q : ℕ) (σ : Price.Directive.Seq A)
    (hs : ∀ k, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ incidence (σ k) = M ^ q) :
    PureSystem (shift σ 0) := by
  let _ : PaperLib.Pisot.Native.AlphabetSize (Fintype.card A) := ⟨by omega⟩
  let e := Fintype.equivFin A
  let P := reindex e e M
  have hP (i j) : 0 ≤ P i j := h (e.symm i) (e.symm j)
  have hp' : Primitive P := by
    obtain ⟨m,hm,hh⟩ := hp
    refine ⟨m,hm,fun i j => ?_⟩
    unfold P
    rw [← rename_power]
    exact hh (e.symm i) (e.symm j)
  have hi' := rename_pisot e M hi
  have hg : Good (allRules M Q h) := ⟨hn,hp,Nonunit.det_ne_zero M hi,hi⟩
  have hg' : Good (allRules P Q hP) := ⟨by simpa using hn,hp',Nonunit.det_ne_zero P hi',hi'⟩
  choose q hq hQ he using hs
  let w : ℕ → Step M Q := fun k => ⟨σ k,q k,hq k,hQ k,he k⟩
  have he' (k) : incidence (rename e σ k) = P ^ q k := by
    rw [rename_matrix,he,rename_power]
  let v : ℕ → Step P Q := fun k => ⟨rename e σ k,q k,hq k,hQ k,he' k⟩
  obtain ⟨d⟩ := hg'.frame
  have hgaps : Nonunit.Gaps (rename e σ) :=
    @Frame.gaps (Fintype.card A) _ _ _ d ⟨hn⟩ v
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
  let _ : Nonempty (space σ 0) := (hg.nonempty w 0).to_subtype
  exact hmean.pure (Price.Directive.shift σ 0).continuous (hg.minimal w 0)

end Powers
