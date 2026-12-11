import Price.Shift
import Price.Factors

/-! # Minimality for two-sided sequences, including the forward orbit -/
open Filter Topology List Set
namespace Price.Directive

variable {A : Type*} {σ : Seq A} {s : ℕ} {n l : ℕ → ℕ}

theorem window_at (x : ℤ → A) (z : ℤ) (m i : ℕ) (hi : i < m) :
    (window x z m)[i]? = some (x (z+i)) := by
  simp [window, hi]

theorem centered_window {x y : ℤ → A} {r m : ℕ}
    (h : window y (-(r : ℤ)) (2*r+1) <:+: window x 0 m) :
    ∃ t : ℕ, ∀ i : ℤ, i.natAbs ≤ r → x (i+t) = y i := by
  obtain ⟨k, hk, he⟩ := List.infix_iff_getElem?.mp h
  rw [length_window, length_window] at hk
  refine ⟨k+r, fun i hi => ?_⟩
  let a := (i + r).toNat
  have ha : a < 2*r+1 := by dsimp [a]; omega
  have he' := he a (by simpa using ha)
  have hy := window_at y (-(r : ℤ)) (2*r+1) a ha
  rw [getElem?_eq_getElem (by simpa using ha)] at hy
  rw [window_at x 0 m (a+k) (by omega), hy] at he'
  rw [show i + ((k+r : ℕ) : ℤ) = 0 + ((a+k : ℕ) : ℤ) by dsimp [a]; omega,
    Option.some.inj he', show -(r : ℤ) + (a : ℤ) = i by dsimp [a]; omega]

variable [TopologicalSpace A]

theorem shift_iterate (σ : Seq A) (s t : ℕ) (x : space σ s) :
    ((shift σ s)^[t]) x = translate t x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, Nat.cast_succ, translate_add]
    rfl

variable [DecidableEq A] [Fintype A]

theorem PRIC.minimal (h : PRIC σ n l) (s : ℕ) (x : space σ s) :
    DenseRange (fun t : ℕ => ((shift σ s)^[t]) x) := by
  intro y
  have hev (r : ℕ) : ∃ t : ℕ, ∀ i : ℤ, i.natAbs ≤ r → x.val (i+t) = y.val i := by
    obtain ⟨K, hK⟩ := h.uniform_recurrence s (y.property (-(r : ℤ)) (2*r+1))
    exact centered_window (m := K) (hK _ (x.property 0 K) (by simp))
  choose f hf using hev
  have ht : Tendsto (fun r => ((shift σ s)^[f r]) x) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop i.natAbs] with r hr
    rw [shift_iterate]
    exact hf r i hr
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun r => ⟨f r, rfl⟩)

end Price.Directive
