import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Infix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! # Directive sequences over a fixed finite alphabet

Products are indexed by a starting point and a length. Matrices act on columns.
The hypothesis names refer to Berthé, Steiner and Thuswaldner, Definition 5.8.
-/
open Filter Topology Finset Matrix

namespace Price
namespace Directive

variable {A : Type*}

abbrev Rule (A : Type*) := A → List A
abbrev Seq (A : Type*) := ℕ → Rule A

/-- The first substitution acts last. -/
def block (σ : Seq A) (s : ℕ) : ℕ → Rule A
  | 0 => fun i => [i]
  | n + 1 => fun i => (σ (s + n) i).flatMap (block σ s n)

@[simp] theorem block_zero (σ : Seq A) (s : ℕ) (i : A) : block σ s 0 i = [i] := rfl

theorem block_append (σ : Seq A) (s m n : ℕ) (i : A) :
    block σ s (m + n) i = (block σ (s + m) n i).flatMap (block σ s m) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simp only [block, List.flatMap_assoc]
    rw [show s + Nat.add m n = s + m + n from (Nat.add_assoc _ _ _).symm]
    exact congrArg (fun f => (σ (s + m + n) i).flatMap f) (funext ih)

theorem block_match (σ : Seq A) (s t m : ℕ) (hr : ∀ l < m, σ (s+l) = σ (t+l)) :
    block σ s m = block σ t m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [block, hr n (Nat.lt_succ_self n), ih (fun j hj => hr j (by omega))]

/-- The finite language at a given level. -/
def language (σ : Seq A) (s : ℕ) : Set (List A) :=
  {u | ∃ (n : ℕ) (i : A), u <:+: block σ s n i}

theorem inflate_mem {σ : Seq A} {s n : ℕ} {u : List A}
    (hu : u ∈ language σ (s + n)) : u.flatMap (block σ s n) ∈ language σ s := by
  obtain ⟨m, i, h⟩ := hu
  exact ⟨n+m, i, by rw [block_append]; exact h.flatMap _⟩

variable [DecidableEq A]

def counts (w : List A) : A → ℤ := fun i => (w.count i : ℤ)

def incidence (φ : Rule A) : Matrix A A ℤ := Matrix.of fun i j => counts (φ j) i

def mat (σ : Seq A) (s n : ℕ) := incidence (block σ s n)

theorem mat_entry (σ : Seq A) (s n : ℕ) (i j : A) :
    mat σ s n i j = ((block σ s n j).count i : ℤ) := rfl

theorem mat_nonneg (σ : Seq A) (s n : ℕ) (i j : A) : 0 ≤ mat σ s n i j := by
  rw [mat_entry]; exact Int.natCast_nonneg _

theorem counts_append (u v : List A) : counts (u ++ v) = counts u + counts v := by
  ext i
  simp [counts]

theorem counts_cons (a : A) (w : List A) (i : A) :
    counts (a :: w) i = counts w i + if a = i then 1 else 0 := by
  simp [counts, List.count_cons, apply_ite]

variable [Fintype A]

theorem sum_counts (w : List A) : ∑ i, counts w i = (w.length : ℤ) := by
  induction w with
  | nil => simp [counts]
  | cons a w ih => simp [counts_cons, sum_add_distrib, ih]

theorem counts_flatMap (φ : Rule A) (w : List A) :
    counts (w.flatMap φ) = incidence φ *ᵥ counts w := by
  induction w with
  | nil => ext; simp [counts, mulVec, dotProduct]
  | cons a w ih =>
    rw [List.flatMap_cons, counts_append, ih]
    ext i
    simp only [Pi.add_apply, mulVec, dotProduct, counts_cons, mul_add, sum_add_distrib]
    simp [mul_ite, incidence, add_comm]

theorem length_flatMap (φ : Rule A) (w : List A) :
    ((w.flatMap φ).length : ℤ) = ∑ i, counts w i * (φ i).length := by
  induction w with
  | nil => simp [counts]
  | cons a w ih =>
    rw [List.flatMap_cons, List.length_append, Nat.cast_add, ih]
    simp [counts_cons, add_mul, sum_add_distrib, ite_mul, add_comm]

omit [Fintype A] in
@[simp] theorem mat_zero (σ : Seq A) (s : ℕ) : mat σ s 0 = 1 := by
  ext i j
  change counts [j] i = _
  rw [counts_cons, Matrix.one_apply]
  by_cases hij : i = j
  · subst j; simp [counts]
  · simp [hij, Ne.symm hij, counts]

theorem mat_append (σ : Seq A) (s m n : ℕ) :
    mat σ s (m+n) = mat σ s m * mat σ (s+m) n := by
  ext i j
  change counts (block σ s (m+n) j) i = _
  rw [block_append, counts_flatMap]
  rfl

omit [Fintype A] in
theorem mat_succ (σ : Seq A) (s n : ℕ) (i j : A) :
    mat σ s (n+1) i j = counts ((σ (s+n) j).flatMap (block σ s n)) i := rfl

/-- Equal-length factors have uniformly close counts, component by component. -/
def Balanced (L : Set (List A)) (C : ℕ) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, u.length = v.length → ∀ i, |counts u i - counts v i| ≤ (C : ℤ)

/-- All four conditions share the same two sequences of times. -/
structure PRIC (σ : Seq A) (n l : ℕ → ℕ) : Prop where
  letters : 2 ≤ Fintype.card A
  nonerasing : ∀ s i, σ s i ≠ []
  unimodular : ∀ s, IsUnit (incidence (σ s)).det
  times : StrictMono n
  lengths : StrictMono l
  positive : ∃ b : ℕ, 0 < b ∧ ∃ B : Matrix A A ℤ,
    (∀ i j, 0 < B i j) ∧ ∀ k, b ≤ l k ∧ mat σ (l k - b) b = B
  matchesAt : ∀ k j, j < l k → σ (n k + j) = σ j
  irreducible : ∀ s, ∀ᶠ m in atTop,
    Irreducible (((mat σ s m).map (Int.castRingHom ℚ)).charpoly)
  balanced : ∃ C, ∀ k, Balanced (language σ (n k + l k)) C

/-- E is expressed by convergence to the same nonzero vector after positive
rescaling. Normalizing both sides to norm one gives the unit-vector convention. -/
def RecurrentLeft (σ : Seq A) (n : ℕ → ℕ) : Prop :=
  ∃ v : A → ℝ, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧ ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧
    ∀ j, Tendsto (fun k => a k * ∑ i, v i * (mat σ 0 (n k) i j : ℝ)) atTop (𝓝 (v j))

def PRICE (σ : Seq A) : Prop := ∃ n l, PRIC σ n l ∧ RecurrentLeft σ n

variable {σ : Seq A} {n l : ℕ → ℕ}

theorem PRIC.return_block (h : PRIC σ n l) (k r : ℕ) (hr : r ≤ l k) :
    block σ (n k) r = block σ 0 r := by
  apply block_match
  intro j hj
  rw [zero_add, h.matchesAt k j (by omega)]

theorem PRIC.return_suffix (h : PRIC σ n l) (k r : ℕ) (hr : r ≤ l k) :
    mat σ 0 (n k+r) = mat σ 0 (n k) * mat σ 0 r := by
  rw [mat_append, zero_add]
  exact congrArg (mat σ 0 (n k) * ·) (congrArg incidence (h.return_block k r hr))

theorem PRIC.unit_det (h : PRIC σ n l) (s m : ℕ) : IsUnit (mat σ s m).det := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : mat σ (s+m) 1 = incidence (σ (s+m)) := by
      unfold mat
      congr 1
      funext i
      simp [block]
    rw [mat_append, e, det_mul]
    exact ih.mul (h.unimodular _)

/-- Row convention of PaperLib SymbolicDynamics.Substitution.incidenceMatrix. -/
def rowCounts (φ : Rule A) : Matrix A A ℕ := Matrix.of fun i j => (φ i).count j

omit [Fintype A] in
theorem incidence_eq_transpose (φ : Rule A) :
    incidence φ = ((rowCounts φ).map (Nat.castRingHom ℤ))ᵀ := rfl

theorem row_product (σ : Seq A) (s m p : ℕ) :
    ((rowCounts (block σ s (m+p))).map (Nat.castRingHom ℤ)) =
    ((rowCounts (block σ (s+m) p)).map (Nat.castRingHom ℤ)) *
    ((rowCounts (block σ s m)).map (Nat.castRingHom ℤ)) := by
  simpa only [mat, incidence_eq_transpose, transpose_mul, transpose_transpose] using
    congrArg Matrix.transpose (mat_append σ s m p)

end Directive
end Price
