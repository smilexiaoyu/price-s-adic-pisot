import Powers.Gaps
import Nonunit.Directive

/-! Direct statements for an arbitrary numbered finite alphabet.
The auxiliary substitution witnessing nonnegativity does not occur in the
directive. All permutations of all columns are included simultaneously. -/

open Matrix CommonMatrix Price Price.Directive
noncomputable section
namespace Powers

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem realize (M : Matrix A A ℤ) (h : ∀ i j, 0 ≤ M i j) :
    ∃ τ : Rule A, incidence τ = M := by
  have col (j : A) (T : Finset A) :
      ∃ u : List A, ∀ i, counts u i = if i ∈ T then M i j else 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],by simp [counts]⟩
    | @insert a S ha ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨List.replicate (M a j).toNat a ++ u, fun i => ?_⟩
      rw [counts_append,Pi.add_apply,hu]
      by_cases he : i = a
      · subst i
        simp [counts,ha,Int.toNat_of_nonneg (h a j)]
      · simp [counts,List.count_replicate,he,Ne.symm he]
  choose τ hτ using fun j => col j Finset.univ
  refine ⟨τ,?_⟩
  ext i j
  change counts (τ j) i = _
  simpa using hτ j i

structure Step (M : Matrix A A ℤ) (Q : ℕ) where
  rule : Rule A
  q : ℕ
  pos : 0 < q
  cap : q ≤ Q
  eqn : incidence rule = M ^ q

def allRules (M : Matrix A A ℤ) (Q : ℕ) (h : ∀ i j, 0 ≤ M i j) :
    Bank A (Step M Q) where
  core := ⟨fun _ => (realize M h).choose, M, fun _ => (realize M h).choose_spec⟩
  rule := Step.rule
  q := Step.q
  Q := Q
  pos := Step.pos
  cap := Step.cap
  eqn := Step.eqn

variable {n : ℕ}

/-- Uniformity before the choice of directive. -/
theorem uniform_all [PaperLib.Pisot.Native.AlphabetSize n]
    [Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card]
    (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ) (Q : ℕ)
    (h : ∀ i j, 0 ≤ M i j) (hp : Primitive M) (hi : IrreduciblePisot M) :
    ∃ (d : Frame (allRules M Q h)) (N : ℕ), ∀ (w : ℕ → Step M Q) (s : ℕ),
      ∃ p, (allRules M Q h).E w s p ≤ N ∧ ∀ i j, ∀ z ∈ d.data.Pool,
        PaperLib.Pisot.Native.PositiveParentOverlap d.data.ℓ i j z →
          Nonunit.Hit (B (allRules M Q h) w s p) i j z := by
  have hg : Good (allRules M Q h) := ⟨by simpa using hn,hp,Nonunit.det_ne_zero M hi,hi⟩
  obtain ⟨d⟩ := hg.frame
  exact ⟨d,d.uniform⟩

/-- Non-erasure is automatic from nonsingularity. The determinant may be a unit. -/
theorem spectrum (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, 0 ≤ M i j) (hp : Primitive M) (hi : IrreduciblePisot M)
    (Q : ℕ) (σ : Price.Directive.Seq (Fin n))
    (hs : ∀ k, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ incidence (σ k) = M ^ q) :
    PureSystem (shift σ 0) := by
  let _ : PaperLib.Pisot.Native.AlphabetSize n := ⟨by omega⟩
  let _ : Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card := ⟨hn⟩
  have hg : Good (allRules M Q h) := ⟨by simpa using hn,hp,Nonunit.det_ne_zero M hi,hi⟩
  choose q hq hQ he using hs
  let w : ℕ → Step M Q := fun k => ⟨σ k,q k,hq k,hQ k,he k⟩
  exact hg.pure w

/-- Direct nonunit bounded-power theorem, in the original two-sided system. -/
theorem nonunit_bounded_powers (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, 0 ≤ M i j) (hp : Primitive M) (hi : IrreduciblePisot M)
    (hd : 1 < |M.det|) (Q : ℕ) (_hQ : 1 ≤ Q)
    (σ : Price.Directive.Seq (Fin n)) (_hne : ∀ k a, σ k a ≠ [])
    (q : ℕ → ℕ) (hq : ∀ k, 1 ≤ q k ∧ q k ≤ Q)
    (he : ∀ k, incidence (σ k) = M ^ q k) :
    PureSystem (shift σ 0) := by
  let _ : PaperLib.Pisot.Native.AlphabetSize n := ⟨by omega⟩
  let _ : Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card := ⟨hn⟩
  have hg : Good (allRules M Q h) :=
    ⟨by simpa using hn,hp,by change M.det ≠ 0; intro hz; simp [hz] at hd,hi⟩
  exact hg.pure (fun k => ⟨σ k,q k,(hq k).1,(hq k).2,he k⟩)

theorem two (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, 0 ≤ M i j) (hp : Primitive M) (hi : IrreduciblePisot M)
    (σ : Price.Directive.Seq (Fin n))
    (he : ∀ k, incidence (σ k) = M ∨ incidence (σ k) = M ^ 2) :
    PureSystem (shift σ 0) := by
  apply spectrum hn M h hp hi 2 σ
  intro k
  rcases he k with he|he
  · exact ⟨1,by decide,by decide,by rw [pow_one,he]⟩
  · exact ⟨2,by decide,by decide,he⟩

theorem one (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hp : Primitive M) (hi : IrreduciblePisot M) (σ : Price.Directive.Seq (Fin n))
    (he : ∀ k, incidence (σ k) = M) : PureSystem (shift σ 0) := by
  have h (i j : Fin n) : 0 ≤ M i j := by rw [← he 0]; exact Int.natCast_nonneg _
  exact spectrum hn M h hp hi 1 σ fun k => ⟨1,le_rfl,le_rfl,by rw [pow_one,he]⟩

end Powers
