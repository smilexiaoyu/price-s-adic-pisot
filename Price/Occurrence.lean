import Price.Tiles

/-! # Legal words at a chosen origin and recurrent cuts -/
open List Filter Topology Set
namespace Price.Directive

variable {A : Type*} {σ : Seq A} {s : ℕ} {n l : ℕ → ℕ}
variable {x : space σ s} {u v : List A}

def Starts (x : space σ s) (u : List A) : Prop :=
  ∀ i : ℕ, i < u.length → u[i]? = some (x.val i)

theorem Starts.window_eq (hu : Starts x u) : window x.val 0 u.length = u := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have he := window_at x.val 0 u.length i hj
  rw [zero_add, ← hu i hj, getElem?_eq_getElem hi, getElem?_eq_getElem hj] at he
  exact Option.some.inj he

theorem Starts.take_left (hu : Starts x (u ++ v)) : Starts x u := by
  intro i hi
  rw [← getElem?_append_left (l₂ := v) hi]
  exact hu i (by simp; omega)

theorem Starts.after_left (hu : Starts x (u ++ v)) : Starts (translate u.length x) v := by
  intro i hi
  have he := hu (i+u.length) (by simp; omega)
  rw [getElem?_append_right (by omega), Nat.add_sub_cancel, Nat.cast_add] at he
  exact he

theorem window_snoc (x : space σ s) (m : ℕ) :
    window x.val 0 (m+1) = window x.val 0 m ++ [x.val m] := by
  unfold window
  rw [ofFn_succ']
  simp

theorem letter_mem (σ : Seq A) (s : ℕ) (a : A) : [a] ∈ language σ s :=
  ⟨0, a, List.infix_rfl⟩

variable [Fintype A] [DecidableEq A]

theorem PRIC.return_language (h : PRIC σ n l) (hu : u ∈ language σ 0) :
    ∀ᶠ k in atTop, u ∈ language σ (n k) := by
  obtain ⟨r, i, hi⟩ := hu
  filter_upwards [h.lengths.tendsto_atTop.eventually (eventually_ge_atTop r)] with k hk
  exact ⟨r, i, by rwa [h.return_block k r hk]⟩

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.starts (h : PRIC σ n l) (s : ℕ) (hu : u ∈ language σ s) :
    ∃ y : space σ s, Starts y u := by
  obtain ⟨x, hx⟩ := h.nonempty s
  obtain ⟨m, hm⟩ := h.uniform_recurrence s hu
  obtain ⟨k, hk, he⟩ := List.infix_iff_getElem?.mp (hm _ (hx 0 m) (by simp))
  refine ⟨translate k ⟨x,hx⟩, fun i hi => ?_⟩
  have hh := he i hi
  rw [length_window] at hk
  rw [window_at x 0 m (i+k) (by omega), zero_add, Nat.cast_add] at hh
  rw [getElem?_eq_getElem hi]
  exact hh.symm

theorem PRIC.extend (h : PRIC σ n l) (hu : u ∈ language σ s) :
    ∃ j, u ++ [j] ∈ language σ s := by
  obtain ⟨y,hy⟩ := h.starts s hu
  exact ⟨y.val u.length, by simpa only [window_snoc, hy.window_eq] using y.property 0 (u.length + 1)⟩

end Price.Directive
