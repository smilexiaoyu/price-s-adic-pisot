import Nonunit.Directive
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

variable {s : ℕ}
private theorem closed_starts {σ : Seq Letter} (w : List Letter) : IsClosed {x : space σ s | Starts x w} := by
  change IsClosed {x : space σ s | ∀ k, ∀ _ : k < w.length, w[k]? = some (x.val (k : ℤ))}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro _
  exact (isClosed_discrete {a : Letter | w[k]? = some a}).preimage
    ((continuous_apply (k : ℤ)).comp (continuous_subtype_val : Continuous (fun x : space σ s => x.val)))

private theorem initial_at_le (w : ℕ → I) (h : DataOK F) {r k : ℕ} (hr : r ≤ k)
    {x : space (F.directive w) s} {a : Letter} (hx : Starts x (block (F.directive w) s k a)) :
    ∃ b, Starts x (block (F.directive w) s r b) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [block_append] at hx
  have hn := h.nonempty_block w (s+r) t a
  cases he : block (F.directive w) (s+r) t a with
  | nil => simp [he] at hn
  | cons b bs =>
    rw [he, List.flatMap_cons] at hx
    exact ⟨b, hx.take_left⟩

theorem aligned (w : ℕ → I) (h : DataOK F) (s : ℕ) : ∃ x : space (F.directive w) s, Aligned x := by
  let C (k : ℕ) : Set (space (F.directive w) s) := {x | ∃ a, Starts x (block (F.directive w) s k a)}
  have hc (k : ℕ) : IsClosed (C k) := by
    change IsClosed {x : space (F.directive w) s | ∃ a, Starts x (block (F.directive w) s k a)}
    rw [show {x : space (F.directive w) s | ∃ a, Starts x (block (F.directive w) s k a)} =
        ⋃ a, {x : space (F.directive w) s | Starts x (block (F.directive w) s k a)} by ext; simp]
    exact isClosed_iUnion_of_finite fun _ => closed_starts _
  obtain ⟨a⟩ := h.alphabet
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun _ _ ⟨_,hw⟩ => initial_at_le w h (Nat.le_succ _) hw)
    (fun k => by
      obtain ⟨z,hz⟩ := h.starts w s (u := block (F.directive w) s k a) ⟨k,a,List.infix_rfl⟩
      exact ⟨z,a,hz⟩) (hc 0).isCompact hc
  exact ⟨x, mem_iInter.mp hx⟩

structure Frame (F : Family Letter I) where
  d : Nonunit.Model F
  w : ℕ → I
  o : space (F.directive w) 0
  align : Aligned o

namespace Frame
variable (c : Frame F)
abbrev X := space (F.directive c.w) 0
abbrev T := shift (F.directive c.w) 0
abbrev orb (t : ℕ) : c.X := c.T^[t] c.o
theorem dense : DenseRange c.orb := c.d.ok.minimal c.w 0 c.o

theorem traceCompact : IsCompact (closure (range (disp c.d.f c.o))) := by
  let D := c.d.D
  apply (isCompact_Icc (a := fun _ : Letter => -D) (b := fun _ => D)).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ isClosed_Icc
  apply range_subset_iff.mpr
  intro t
  have hd := c.d.disc c.w 0 _ (c.o.property 0 t)
  exact ⟨fun i => (abs_le.mp (hd i)).1, fun i => (abs_le.mp (hd i)).2⟩

def realModel (c : Frame F) :
    PrefixModel (X c) (Letter → ℝ) Letter where
  shift := shift (F.directive c.w) 0
  continuous_shift := (shift (F.directive c.w) 0).continuous
  base := c.o
  minimal := c.d.ok.minimal c.w 0
  word y t := y.val (t : ℤ)
  open_cylinder t a := (isOpen_discrete {a}).preimage
    ((continuous_apply (t : ℤ)).comp (continuous_subtype_val :
      Continuous (fun y : X c => y.val)))
  shift_word y t := by change y.val ((t : ℤ) + 1) = _; simp
  disp := disp (c.d.f)
  continuous_disp := continuous_disp _
  empty_prefix := empty_disp _
  split_prefix := split_disp _
  K := closure (range (disp (c.d.f) c.o))
  compact_K := c.traceCompact
  prefix_dense := Set.Subset.rfl
  tile := tile (c.d.f) c.o
  closed_tile _ := isClosed_closure
  tile_subset := tile_subset _ _
  base_prefix := prefix_mem _ _

abbrev g := c.realModel.lift
theorem gcont : Continuous c.g := c.realModel.continuous_lift
theorem g_orb (t : ℕ) : c.g (c.orb t) = disp c.d.f c.o t := by
  change c.realModel.lift (c.realModel.shift^[t] c.realModel.base) = _
  rw [PrefixModel.lift_iterate,PrefixModel.lift_base, zero_add]; rfl

theorem g_sum (x : c.X) : ∑ i, c.g x i = 0 := by
  have he : (fun y : c.X => ∑ i, c.g y i) = fun _ => (0:ℝ) := by
    apply c.dense.equalizer (continuous_finsetSum _ fun i _ => (continuous_apply i).comp c.gcont)
      continuous_const
    funext t
    simp only [Function.comp_apply,g_orb,disp]
    have hc (u : List Letter) : ∑ i, num i u = (u.length : ℝ) := by
      unfold num; exact_mod_cast sum_counts u
    simp only [project, sum_sub_distrib,hc,← mul_sum,c.d.norm,mul_one,sub_self]
  exact congrFun he x

end Frame
end Prism
