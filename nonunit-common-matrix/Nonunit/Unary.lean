import Nonunit.Pure
import Nonunit.Target

open CommonMatrix Price Price.Directive Function MeasureTheory Set
namespace Nonunit

private theorem trivial_pure {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] [Subsingleton X] (T : X → X) (ht : Continuous T) : PureSystem T := by
  have h : Mean T := by
    intro g hg ε hε
    have he (x y : X) : g (x,y) = 0 := by rw [Subsingleton.elim y x]; exact hg x
    exact ⟨1,one_pos,∅,1,one_pos,fun k _ x => by simp [he,hε.le]⟩
  exact h.pure ht (fun x y => subset_closure ⟨0,Subsingleton.elim _ _⟩)

theorem unary {I : Type*} [Nonempty I] (F : Family (Fin 1) I) (hd : 1 < |F.matrix.det|)
    (w : ℕ → I) : PureSystem (shift (F.directive w) 0) ∧ PureSystem (oneShift (F.directive w)) := by
  have h : 2 ≤ F.matrix.det := by
    rw [Matrix.det_fin_one] at hd ⊢
    rw [abs_of_nonneg (F.matrix_nonneg _ _)] at hd
    omega
  have hall (u : List (Fin 1)) : u ∈ language (F.directive w) 0 := by
    let m := u.length
    let v := block (F.directive w) 0 m 0
    have hlen : m ≤ v.length := by
      have he : (v.count 0 : ℤ) = F.matrix.det ^ m := by
        rw [← Matrix.det_pow,← F.mat_eq_pow w 0 m,Matrix.det_fin_one,mat_entry]
      have hl : (2:ℤ)^m ≤ (v.count 0 : ℤ) := he.symm ▸ pow_le_pow_left₀ (by norm_num) h m
      have h2 : 2^m ≤ v.count 0 := by exact_mod_cast hl
      exact Nat.lt_two_pow_self.le.trans (h2.trans List.count_le_length)
    have eq : u = v.take m := List.ext_getElem (by rw [List.length_take,min_eq_left hlen])
      (fun _ _ _ => Subsingleton.elim _ _)
    exact ⟨m,0,eq.symm ▸ (List.take_prefix m v).isInfix⟩
  let _ : Nonempty (space (F.directive w) 0) := ⟨⟨fun _ => 0,fun _ _ => hall _⟩⟩
  let _ : Nonempty (oneSpace (F.directive w)) := ⟨⟨fun _ => 0,fun _ _ => hall _⟩⟩
  exact ⟨trivial_pure _ (shift _ _).continuous,trivial_pure _ (continuous_oneShift _)⟩

end Nonunit
