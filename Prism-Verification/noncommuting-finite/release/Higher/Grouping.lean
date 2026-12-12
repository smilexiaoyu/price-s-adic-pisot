import Moving.Main

/-! Grouping at regularly spaced actual levels preserves the original legal language. -/
open Matrix Price Price.Directive List
noncomputable section
namespace Sadic

variable {A : Type*}

def group (σ : Price.Directive.Seq A) (L : ℕ) : Price.Directive.Seq A :=
  fun s => block σ (s*L) L

theorem group_block (σ : Price.Directive.Seq A) (L s n : ℕ) :
    block (group σ L) s n = block σ (s*L) (n*L) := by
  induction n with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ n ih =>
    funext a
    simp only [block,group,ih,Nat.succ_mul,block_append,Nat.add_mul]

variable [Fintype A] [DecidableEq A]

theorem nonsingular_block {σ : Price.Directive.Seq A}
    (h : ∀ s, (incidence (σ s)).det ≠ 0) (s n : ℕ) :
    (mat σ s n).det ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mat_append,det_mul]
    apply mul_ne_zero ih
    simpa [mat,block] using h (s+n)

theorem letter_in_block {σ : Price.Directive.Seq A}
    (h : ∀ s, (incidence (σ s)).det ≠ 0) (s n : ℕ) (a : A) :
    ∃ b, a ∈ block σ s n b := by
  by_contra! hh
  apply nonsingular_block h s n
  apply det_eq_zero_of_row_eq_zero a
  intro b
  rw [mat_entry]
  simp only [List.count_eq_zero.mpr (hh b),Nat.cast_zero]

theorem block_in_deeper {σ : Price.Directive.Seq A}
    (h : ∀ s, (incidence (σ s)).det ≠ 0) (s n k : ℕ) (hn : n ≤ k) (a : A) :
    ∃ b, block σ s n a <:+: block σ s k b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨b,hb⟩ := letter_in_block h (s+n) m a
  refine ⟨b,?_⟩
  rw [block_append]
  have hh : [a] <:+: block σ (s+n) m b := (List.singleton_infix_iff ..).mpr hb
  simpa only [List.flatMap_singleton] using hh.flatMap (block σ s n)

/-- Equality includes words ending at intermediate, ungrouped levels. -/
theorem language_group {σ : Price.Directive.Seq A}
    (h : ∀ s, (incidence (σ s)).det ≠ 0) {L : ℕ} (hL : 0 < L) (s : ℕ) :
    language (group σ L) s = language σ (s*L) := by
  ext u
  constructor
  · rintro ⟨n,a,hu⟩
    exact ⟨n*L,a,by simpa only [group_block] using hu⟩
  · rintro ⟨n,a,hu⟩
    obtain ⟨b,hb⟩ := block_in_deeper h (s*L) n (n*L) (Nat.le_mul_of_pos_right n hL) a
    exact ⟨n,b,by simpa only [group_block] using hu.trans hb⟩

theorem space_group {σ : Price.Directive.Seq A}
    (h : ∀ s, (incidence (σ s)).det ≠ 0) {L : ℕ} (hL : 0 < L) (s : ℕ) :
    space (group σ L) s = space σ (s*L) := by
  simp only [space,language_group h hL]

variable [TopologicalSpace A] [MeasurableSpace A]

omit [Fintype A] [DecidableEq A] [TopologicalSpace A] in
private theorem pure_subtype_eq {S T : Set (ℤ → A)} (h : S = T)
    (f : S → S) (g : T → T)
    (hf : ∀ x, (f x).val = fun i => x.val (i+1))
    (hg : ∀ x, (g x).val = fun i => x.val (i+1))
    (hp : PureSystem f) : PureSystem g := by
  subst T
  have he : f = g := by
    funext x
    exact Subtype.ext ((hf x).trans (hg x).symm)
  rwa [← he]

/-- The same zero-level two-sided shift, with only its legality proof rewritten. -/
theorem pure_of_group {σ : Price.Directive.Seq A}
    (h : ∀ s, (incidence (σ s)).det ≠ 0) {L : ℕ} (hL : 0 < L)
    (hp : PureSystem (shift (group σ L) 0)) : PureSystem (shift σ 0) := by
  have he : space (group σ L) 0 = space σ 0 := by
    simpa only [Nat.zero_mul] using space_group h hL 0
  exact pure_subtype_eq he (shift (group σ L) 0) (shift σ 0)
    (fun _ => rfl) (fun _ => rfl) hp

end Sadic
