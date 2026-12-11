import Price.Independent
import Price.Kronecker
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Density of the rotation by the projected frequency vector -/

open Finset
namespace Price.Directive
variable {A : Type*} [DecidableEq A] [Fintype A] {σ : Seq A} {n l : ℕ → ℕ}

theorem PRIC.dense_rotation (h : PRIC σ n l) (s : ℕ) (p : A) :
    DenseRange (fun t : ℕ => t • (fun i : {a : A // a ≠ p} =>
      ((- h.freq s i.val : ℝ) : UnitAddCircle))) := by
  apply denseRange_nsmul_of_no_integer_relation
  intro k m hm
  let a (i : A) : ℤ := if hi : i ≠ p then k ⟨i, hi⟩ else 0
  have ha : ∑ i, (a i : ℝ) * (-h.freq s i) = m := by
    rw [← sum_erase (univ : Finset A) (a := p) (by simp [a]),
      sum_subtype (univ.erase p) (p := fun i => i ≠ p) (fun i => by simp)]
    calc
      _ = ∑ i : {i : A // i ≠ p}, (k i : ℝ) * (-h.freq s i.val) := by
        exact sum_congr rfl fun i _ => by simp [a, i.property]
      _ = m := hm
  have hz : (fun i => a i + m) = 0 := by
    apply h.independent s
    simp only [Int.cast_add, add_mul, sum_add_distrib, ← mul_sum, h.freq_sum (h.freq_spec s),
      mul_one]
    simp only [mul_neg, sum_neg_distrib] at ha
    linarith
  have hm0 : m = 0 := by simpa [a] using congrFun hz p
  funext i
  simpa [a, i.property, hm0] using congrFun hz i.val

end Price.Directive
