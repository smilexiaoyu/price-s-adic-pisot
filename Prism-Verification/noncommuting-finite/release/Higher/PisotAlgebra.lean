import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
The arithmetic final step of the stationary block argument.  A monic integer
polynomial with nonzero constant coefficient and exactly one root outside the
open unit disk, counted with multiplicity, is irreducible over the rationals.
-/

open Polynomial

namespace Sadic

private theorem norm_prod_small (s : Multiset ℂ)
    (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ ≤ 1 ∧ (s ≠ 0 → ‖s.prod‖ < 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    have ht : ‖(a ::ₘ s).prod‖ < 1 := by
      rw [Multiset.prod_cons, norm_mul]
      calc
        ‖a‖ * ‖s.prod‖ ≤ ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left hs.1 (norm_nonneg a)
        _ < 1 := by simpa using ha
    exact ⟨ht.le, fun _ => ht⟩

theorem monic_int_eq_one_of_roots_small (p : ℤ[X]) (hm : p.Monic)
    (hz : p.coeff 0 ≠ 0)
    (hs : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1) : p = 1 := by
  let q := p.map (Int.castRingHom ℂ)
  have hqm : q.Monic := hm.map _
  have hqsplit : q.Splits := IsAlgClosed.splits q
  have hnorm := norm_prod_small (q.roots.map fun z => -z) (by
    intro z hz'
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz'
    simpa using hs w ((Polynomial.mem_roots hqm.ne_zero).mp hw))
  have hcoeff : q.eval 0 = (q.roots.map fun z => -z).prod := by
    simpa using hqsplit.eval_eq_prod_roots_of_monic hqm 0
  have hge : (1 : ℝ) ≤ ‖q.eval 0‖ := by
    have hi : (1 : ℤ) ≤ |p.coeff 0| := Int.one_le_abs hz
    have hr : (1 : ℝ) ≤ |(p.coeff 0 : ℝ)| := by exact_mod_cast hi
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa [q] using hr
  have he : q.roots = 0 := by
    by_contra he
    have hn : q.roots.map (fun z => -z) ≠ 0 := by simpa
    have ht := hnorm.2 hn
    rw [← hcoeff] at ht
    linarith
  have hd : p.natDegree = 0 := by
    have hdq := hqsplit.natDegree_eq_card_roots
    simpa [he, q, Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)] using hdq
  have hc := Polynomial.eq_C_of_natDegree_eq_zero hd
  rw [hc] at hm ⊢
  have he : p.coeff 0 = 1 := by simpa only [Polynomial.Monic, Polynomial.leadingCoeff_C] using hm
  rw [he, Polynomial.C_1]

theorem int_pisot_polynomial_irreducible (p : ℤ[X]) (hm : p.Monic)
    (hz : p.coeff 0 ≠ 0) (β : ℂ) (_hb : 1 < ‖β‖)
    (hr : (p.map (Int.castRingHom ℂ)).IsRoot β)
    (hmult : (p.map (Int.castRingHom ℂ)).rootMultiplicity β = 1)
    (hs : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z →
      z = β ∨ ‖z‖ < 1) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  have hp1 : p ≠ 1 := by
    intro he
    simp [he] at hr
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  apply (Polynomial.irreducible_of_monic hm hp1).mpr
  intro f g hf hg hfg
  have hf0 : f.coeff 0 ≠ 0 := by
    intro he
    apply hz
    rw [← hfg, Polynomial.mul_coeff_zero, he, zero_mul]
  have hg0 : g.coeff 0 ≠ 0 := by
    intro he
    apply hz
    rw [← hfg, Polynomial.mul_coeff_zero, he, mul_zero]
  have hfgC : f.map (Int.castRingHom ℂ) * g.map (Int.castRingHom ℂ) =
      p.map (Int.castRingHom ℂ) := by rw [← Polynomial.map_mul, hfg]
  have hnot : ¬(f.map (Int.castRingHom ℂ)).IsRoot β ∨
      ¬(g.map (Int.castRingHom ℂ)).IsRoot β := by
    by_contra h
    push Not at h
    have hfm := (Polynomial.rootMultiplicity_pos (hf.map _).ne_zero).mpr h.1
    have hgm := (Polynomial.rootMultiplicity_pos (hg.map _).ne_zero).mpr h.2
    have hsum := Polynomial.rootMultiplicity_mul
      (x := β) (show f.map (Int.castRingHom ℂ) * g.map (Int.castRingHom ℂ) ≠ 0 by
        rw [hfgC]
        exact (hm.map _).ne_zero)
    rw [hfgC, hmult] at hsum
    omega
  rcases hnot with hnf | hng
  · left
    apply monic_int_eq_one_of_roots_small f hf hf0
    intro z hz'
    have hpz : (p.map (Int.castRingHom ℂ)).IsRoot z := by
      rw [← hfgC]
      rw [Polynomial.IsRoot, Polynomial.eval_mul]
      exact mul_eq_zero.mpr (Or.inl hz')
    rcases hs z hpz with rfl | hlt
    · exact (hnf hz').elim
    · exact hlt
  · right
    apply monic_int_eq_one_of_roots_small g hg hg0
    intro z hz'
    have hpz : (p.map (Int.castRingHom ℂ)).IsRoot z := by
      rw [← hfgC]
      rw [Polynomial.IsRoot, Polynomial.eval_mul]
      exact mul_eq_zero.mpr (Or.inr hz')
    rcases hs z hpz with rfl | hlt
    · exact (hng hz').elim
    · exact hlt

/-- A positive left Perron vector rules out a Jordan chain over the Perron line.
The statement is separated from positivity because only this linear algebra is
needed after the left and right vectors have been constructed. -/
theorem simple_root_of_eigenline {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (β : ℂ) (v : V) (hv : v ≠ 0)
    (he : T v = β • v)
    (hline : ∀ w, T w = β • w → ∃ c : ℂ, w = c • v)
    (l : V →ₗ[ℂ] ℂ) (hlv : l v ≠ 0)
    (hl : ∀ w, l (T w) = β * l w) :
    T.charpoly.rootMultiplicity β = 1 := by
  let S : Module.End ℂ V := T - β • 1
  have hS : ∀ w, l (S w) = 0 := by
    intro w
    simp [S, hl]
  have hpow : ∀ k : ℕ, ∀ w : V, (S ^ k) w = 0 → ∃ c : ℂ, w = c • v := by
    intro k
    induction k with
    | zero =>
      intro w hw
      exact ⟨0, by simpa using hw⟩
    | succ k ih =>
      intro w hw
      have hw' : (S ^ k) (S w) = 0 := by simpa [pow_succ] using hw
      obtain ⟨c, hc⟩ := ih (S w) hw'
      have hc0 : c = 0 := by
        have hx := hS w
        rw [hc, map_smul] at hx
        exact (mul_eq_zero.mp hx).resolve_right hlv
      have hSw : S w = 0 := by simpa [hc0] using hc
      apply hline w
      simpa [S, sub_eq_zero] using hSw
  have hspace : T.maxGenEigenspace β = Submodule.span ℂ {v} := by
    ext w
    constructor
    · intro hw
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace T β w).mp hw
      obtain ⟨c, rfl⟩ := hpow k w hk
      exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
    · intro hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      apply (Module.End.mem_maxGenEigenspace T β _).mpr
      refine ⟨1, ?_⟩
      simp [he]
  rw [← LinearMap.finrank_maxGenEigenspace_eq, hspace]
  exact finrank_span_singleton hv

end Sadic
