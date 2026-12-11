import Price.Minimal
import Price.Frequency
import Price.Lift
import Mathlib.Topology.Order.Compact

/-! # The actual compact prefix lift on the two-sided shift -/
open Filter Topology List Set
noncomputable section
namespace Price.Directive

variable {A : Type*} [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

/-- Projected displacement of a prefix to the zero-sum hyperplane. -/
def project (f : A → ℝ) (u : List A) : A → ℝ :=
  fun i => num i u - u.length * f i

def disp (f : A → ℝ) (x : space σ s) (m : ℕ) : A → ℝ :=
  project f (window x.val 0 m)

theorem project_append (f : A → ℝ) (u v : List A) :
    project f (u ++ v) = project f u + project f v := by
  ext i
  simp only [project, num_append, length_append, Pi.add_apply, Nat.cast_add]
  ring

theorem empty_disp (f : A → ℝ) (x : space σ s) : disp f x 0 = 0 := by
  ext i; simp [disp, project, num, counts, window]

omit [DecidableEq A] in
theorem window_succ (x : space σ s) (m : ℕ) :
    window x.val 0 (m+1) = window x.val 0 1 ++ window (translate 1 x).val 0 m := by
  unfold window
  rw [ofFn_succ, ofFn_succ]
  simp

theorem split_disp (f : A → ℝ) (x : space σ s) (m : ℕ) :
    disp f x 1 + disp f (translate 1 x) m = disp f x (m+1) := by
  unfold disp
  rw [window_succ x m, project_append]

def tile (f : A → ℝ) (x : space σ s) (i : A) : Set (A → ℝ) :=
  closure (disp f x '' {m : ℕ | x.val m = i})

theorem prefix_mem (f : A → ℝ) (x : space σ s) (m : ℕ) :
    disp f x m ∈ tile f x (x.val m) := subset_closure ⟨m, rfl, rfl⟩

theorem tile_subset (f : A → ℝ) (x : space σ s) (i : A) :
    tile f x i ⊆ closure (range (disp f x)) :=
  closure_mono (image_subset_range _ _)

variable [Fintype A]

theorem PRIC.compact_trace (h : PRIC σ n l) (x : space σ s) :
    IsCompact (closure (range (disp (h.freq s) x))) := by
  obtain ⟨D, hd⟩ := h.freq_spec s
  apply (isCompact_Icc (a := fun _ : A => -D) (b := fun _ => D)).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ isClosed_Icc
  apply range_subset_iff.mpr
  intro t
  exact ⟨fun i => (abs_le.mp (hd _ (x.property 0 t) i)).1,
    fun i => (abs_le.mp (hd _ (x.property 0 t) i)).2⟩

theorem PRIC.compact_tile (h : PRIC σ n l) (x : space σ s) (i : A) :
    IsCompact (tile (h.freq s) x i) :=
  (h.compact_trace x).of_isClosed_subset isClosed_closure (tile_subset _ _ i)

theorem PRIC.zero_sum (h : PRIC σ n l) (s : ℕ) (u : List A) :
    ∑ i, project (h.freq s) u i = 0 := by
  have hc : ∑ i, num i u = (u.length : ℝ) := by
    unfold num; exact_mod_cast sum_counts u
  simp only [project, Finset.sum_sub_distrib, hc, ← Finset.mul_sum,
    h.freq_sum (h.freq_spec s), mul_one, sub_self]

variable [TopologicalSpace A] [DiscreteTopology A]

omit [Fintype A] in
theorem continuous_disp (f : A → ℝ) (m : ℕ) :
    Continuous (fun x : space σ s => disp f x m) := by
  let cut := fun x : space σ s => fun i : Fin m => x.val (0 + (i : ℤ))
  have hc : Continuous cut := continuous_pi fun i =>
    (continuous_apply _).comp (continuous_subtype_val :
      Continuous (fun x : space σ s => x.val))
  exact (continuous_of_discreteTopology (f := fun t : Fin m → A =>
    project f (List.ofFn t))).comp hc

/-- All lift data are constructed from PRIC and any chosen base word. -/
def PRIC.prefixModel (h : PRIC σ n l) (x : space σ s) :
    PrefixModel (space σ s) (A → ℝ) A where
  shift := shift σ s
  continuous_shift := (shift σ s).continuous
  base := x
  minimal := h.minimal s
  word y t := y.val (t : ℤ)
  open_cylinder t a := (isOpen_discrete {a}).preimage
    ((continuous_apply (t : ℤ)).comp (continuous_subtype_val :
      Continuous (fun y : space σ s => y.val)))
  shift_word y t := by change y.val ((t : ℤ) + 1) = _; simp
  disp := disp (h.freq s)
  continuous_disp := continuous_disp _
  empty_prefix := empty_disp _
  split_prefix := split_disp _
  K := closure (range (disp (h.freq s) x))
  compact_K := h.compact_trace x
  prefix_dense := Set.Subset.rfl
  tile := tile (h.freq s) x
  closed_tile _ := isClosed_closure
  tile_subset := tile_subset _ _
  base_prefix := prefix_mem _ _

end Price.Directive
