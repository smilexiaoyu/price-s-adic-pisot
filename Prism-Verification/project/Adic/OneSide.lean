import Adic.Coding
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

abbrev XPlus := oneSpace (F.directive c.w)

theorem future_surj : Surjective (future (σ := F.directive c.w)) := by
  intro x
  choose y hy using fun m : ℕ => c.d.ok.starts c.w 0 (x.property 0 m)
  have ht : Tendsto (fun m => future (y m)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with m hm
    have hi : i < (oneWindow x.val 0 m).length := by simpa [oneWindow] using hm
    simpa [future, oneWindow, hm] using (hy m i hi).symm
  exact (isCompact_range (continuous_future _)).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun m => mem_range_self (y m))

theorem same {x z : c.X} (h : future x = future z) : c.phase x = c.phase z := by
  let Y (m : ℕ) : Set (c.X × c.X) := {p |
    c.phase p.1 - c.phase p.2 = c.phase x - c.phase z ∧
      ∀ i : ℤ, i.natAbs ≤ m → p.1.val i = p.2.val i}
  have hc (m : ℕ) : IsClosed (Y m) := by
    unfold Y
    rw [Set.ofPred_and]
    refine (isClosed_eq ((c.con.comp continuous_fst).sub (c.con.comp continuous_snd))
      continuous_const).inter ?_
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    have he : Continuous (fun p : c.X => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact isClosed_eq (he.comp continuous_fst) (he.comp continuous_snd)
  have he (m : ℕ) : (Y m).Nonempty := by
    refine ⟨(c.T^[m] x,c.T^[m] z),?_,fun i hi => ?_⟩
    · change c.phase (c.T^[m] x) - c.phase (c.T^[m] z) = _
      rw [rotate,rotate]; abel
    · change (c.T^[m] x).val i = (c.T^[m] z).val i
      unfold T
      rw [shift_iterate,shift_iterate]
      have hu := congrArg (fun w : c.XPlus => w.val (i+m).toNat) h
      simpa [future,Directive.translate,Int.toNat_of_nonneg (show 0 ≤ i+(m:ℤ) by omega)] using hu
  obtain ⟨⟨u,v⟩,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Y
    (fun m p hp => ⟨hp.1,fun i hi => hp.2 i (by omega)⟩) he (hc 0).isCompact hc
  have hv : u = v := Subtype.ext (funext fun i => (mem_iInter.mp h i.natAbs).2 i le_rfl)
  subst v
  exact sub_eq_zero.mp ((mem_iInter.mp h 0).1.symm.trans (sub_self _))

def phasePlus (x : c.XPlus) := c.phase (c.future_surj x).choose
theorem commute (x : c.X) : c.phasePlus (future x) = c.phase x :=
  c.same (c.future_surj _).choose_spec

def codingPlus : PhaseCoding c.XPlus c.K Letter ℕ where
  phase := c.phasePlus
  continuous_phase := by
    have hq := (continuous_future _).isClosedMap.isQuotientMap (continuous_future _) c.future_surj
    apply hq.continuous_iff.mpr
    rw [show c.phasePlus ∘ future = c.phase from funext c.commute]
    exact c.con
  onto z := by
    obtain ⟨x,hx⟩ := c.onto z
    exact ⟨future x,(c.commute x).trans hx⟩
  shift := oneShift _
  continuous_shift := continuous_oneShift _
  rotation := c.rotation
  intertwines x := by
    obtain ⟨y,rfl⟩ := c.future_surj x
    rw [← future_shift,c.commute,c.commute]
    exact c.one _
  cell := c.cellK
  closed_cell := c.coding.closed_cell
  word x := x.val
  separates := Subtype.val_injective
  time i := (i : ℤ)
  visits x i := by
    obtain ⟨y,rfl⟩ := c.future_surj x
    rw [c.commute]
    exact c.coding.visits y i

open MeasureTheory
def realizationPlus [Nat.AtLeastTwo AlphabetSize.card] :
    c.codingPlus.MeasuredRealization c.Haar :=
  c.codingPlus.realize c.Haar (future c.o) (measurePreserving_add_right c.Haar c.stepK) c.null
    (fun η _ h => invariantProbability_eq_haar c.Haar η c.stepK c.rot_dense h)

end Frame
end Prism
