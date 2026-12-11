import Adic.Sparse
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

open MeasureTheory
abbrev rotation := Homeomorph.addRight c.stepK

theorem one (x : c.X) : c.phase (c.T x) = c.phase x + c.stepK := by
  simpa using c.rotate x 1

theorem phase_orbit (y : c.X) (i : ℤ) :
    (c.rotation ^ i) (c.phase y) = c.phase (Directive.translate i y) := by
  have step (v : c.X) : c.phase (Directive.translate 1 v) = c.rotation (c.phase v) := c.one v
  induction i using Int.induction_on generalizing y with
  | zero => simp
  | succ i ih =>
    rw [_root_.zpow_add_one, Homeomorph.mul_apply, ← step, ih, Directive.translate_add]
  | pred i ih =>
    have rev : c.rotation⁻¹ (c.phase y) = c.phase (Directive.translate (-1) y) := by
      apply c.rotation.injective
      rw [← step, ← Directive.translate_add, add_neg_cancel, Directive.translate_zero]
      exact c.rotation.apply_symm_apply _
    rw [_root_.zpow_sub_one, Homeomorph.mul_apply, rev, ih, sub_eq_add_neg, Directive.translate_add]

def cyl (i : Letter) := {x : c.X | x.val 0 = i}
def cellK (i : Letter) := c.phase '' c.cyl i
theorem cl_cyl (i : Letter) : IsClosed (c.cyl i) :=
  (isClosed_discrete {i}).preimage ((continuous_apply (0:ℤ)).comp
    (continuous_subtype_val : Continuous fun x : c.X => x.val))
theorem op_cyl (i : Letter) : IsOpen (c.cyl i) :=
  (isOpen_discrete {i}).preimage ((continuous_apply (0:ℤ)).comp
    (continuous_subtype_val : Continuous fun x : c.X => x.val))

def coding : PhaseCoding c.X c.K Letter ℤ where
  phase := c.phase
  continuous_phase := c.con
  onto := c.onto
  shift := c.T
  continuous_shift := c.T.continuous
  rotation := c.rotation
  intertwines := c.one
  cell := c.cellK
  closed_cell i := ((c.cl_cyl i).isCompact.image c.con).isClosed
  word y := y.val
  separates := Subtype.val_injective
  time := id
  visits x i := by
    rw [c.phase_orbit]
    exact ⟨_,by change x.val (0+i) = _; simp,rfl⟩

theorem rewind (y : c.K) (i : Letter) (t : ℕ) (h : y+t • c.stepK ∈ c.cellK i) :
    ∃ z, c.phase z = y ∧ c.sym z t = i := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨z,rfl⟩ := c.T.surjective.iterate t x
  rw [rotate] at he
  refine ⟨z,add_right_cancel he,?_⟩
  change (c.T^[t] z).val 0 = i at hx
  unfold T at hx
  rw [shift_iterate] at hx
  simpa [sym,Directive.translate] using hx

theorem counts [Nat.AtLeastTwo AlphabetSize.card] (i j : Letter) (hij : i ≠ j)
    (ε : ℝ) (hε : 0 < ε) : ∃ R : ℕ, 0 < R ∧ ∀ y : c.K,
      (∑ t ∈ Finset.range R, (c.cellK i ∩ c.cellK j).indicator (1 : c.K → ℝ)
        (y+t • c.stepK)) ≤ R*ε := by
  classical
  let _ := Fintype.ofFinite c.Index
  let N : ℝ := Fintype.card c.Index
  have hn : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨R,hR,h⟩ := c.sparse (ε/(N+1)) (by positivity)
  refine ⟨R,hR,fun y => ?_⟩
  obtain ⟨x,hx⟩ := c.onto y
  obtain ⟨f,hf,hw⟩ := c.representatives R y
  refine le_trans (b := ∑ t ∈ Finset.range R, ∑ b, c.mismatch x (f b) t) ?_ ?_
  · apply Finset.sum_le_sum
    intro t ht
    have hp (b : c.Index) : 0 ≤ c.mismatch x (f b) t := by unfold mismatch; split <;> norm_num
    by_cases hb : y+t • c.stepK ∈ c.cellK i ∩ c.cellK j
    · rw [Set.indicator_of_mem hb,Pi.one_apply]
      obtain ⟨u,hu,eu⟩ := c.rewind y i t hb.1
      obtain ⟨v,hv,ev⟩ := c.rewind y j t hb.2
      have hex : ∃ z, c.phase z = y ∧ c.sym x t ≠ c.sym z t := by
        by_cases hi : c.sym x t = i
        · exact ⟨v,hv,by rwa [hi,ev]⟩
        exact ⟨u,hu,by rwa [eu]⟩
      obtain ⟨z,hz,he⟩ := hex
      obtain ⟨b,he'⟩ := hw z hz
      have hsym : c.sym (f b) t = c.sym z t := congrFun he' ⟨t,Finset.mem_range.mp ht⟩
      apply le_trans _ (single_le_sum (fun b _ => hp b) (mem_univ b))
      simp [mismatch,hsym,he]
    · rw [Set.indicator_of_notMem hb]
      exact sum_nonneg fun b _ => hp b
  · rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ (fun b _ => h x (f b) (hx.trans (hf b).symm))).trans ?_
    rw [card_univ,nsmul_eq_mul]
    change N * (R * (ε / (N + 1))) ≤ _
    have hn1 : 0 < N+1 := by positivity
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hn1]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hε.le]

instance tor_sc (A : Type) [Fintype A] : SecondCountableTopology (Tor A) :=
  inferInstanceAs (SecondCountableTopology (A → UnitAddCircle))
instance tor_borel (A : Type) [Fintype A] : BorelSpace (Tor A) :=
  inferInstanceAs (BorelSpace (A → UnitAddCircle))
instance tower_sc (A : Type) [Fintype A] : SecondCountableTopology (Tower A) :=
  inferInstanceAs (SecondCountableTopology (ℕ → Tor A))
instance tower_borel (A : Type) [Fintype A] : BorelSpace (Tower A) :=
  inferInstanceAs (BorelSpace (ℕ → Tor A))
instance k_sc : SecondCountableTopology c.K := (IsInducing.subtypeVal (t := (c.K : Set (Tower Letter)))).secondCountableTopology
instance k_fc : FirstCountableTopology c.K := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
def full : TopologicalSpace.PositiveCompacts c.K :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
abbrev Haar : Measure c.K := Measure.addHaarMeasure c.full
instance : IsProbabilityMeasure c.Haar := ⟨Measure.addHaarMeasure_self (K₀ := c.full)⟩


private theorem zero_of_averages {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    (δ : G) (U : Set G) (hu : MeasurableSet U)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 0 < R ∧ ∀ y : G,
      (∑ t ∈ Finset.range R, U.indicator (1 : G → ℝ) (y+t • δ)) ≤ R*ε) :
    ν U = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top ν U)).mp
  apply eq_of_le_of_ge _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R,hR,h⟩ := hc ε hε
  let f (t : ℕ) (y : G) := U.indicator (1 : G → ℝ) (y+t • δ)
  have hi (t : ℕ) (_ : t ∈ Finset.range R) : Integrable (f t) ν :=
    (measurePreserving_add_right ν (t • δ)).integrable_comp_of_integrable
      ((integrable_const (μ := ν) (1:ℝ)).indicator hu)
  have he (t : ℕ) : (∫ y, f t y ∂ν) = ν.real U := by
    exact ((measurePreserving_add_right ν (t • δ)).integral_comp
      (Homeomorph.addRight (t • δ)).toMeasurableEquiv.measurableEmbedding (U.indicator 1)).trans
      (integral_indicator_one hu)
  have hb := integral_mono (integrable_finsetSum _ hi) (integrable_const (R*ε)) h
  rw [integral_finsetSum _ hi] at hb
  simp only [he,sum_const,card_range,nsmul_eq_mul,integral_const,probReal_univ,one_smul] at hb
  rw [zero_add]
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hR : (0:ℝ) < R)).mp hb


theorem null [Nat.AtLeastTwo AlphabetSize.card] : c.coding.NullOverlaps c.Haar := by
  intro i j hij
  exact zero_of_averages c.Haar c.stepK (c.cellK i ∩ c.cellK j)
    ((c.coding.closed_cell i).inter (c.coding.closed_cell j)).measurableSet (c.counts i j hij)

def realization [Nat.AtLeastTwo AlphabetSize.card] : c.coding.MeasuredRealization c.Haar :=
  c.coding.realize c.Haar c.o (measurePreserving_add_right c.Haar c.stepK) c.null
    (fun η _ h => invariantProbability_eq_haar c.Haar η c.stepK c.rot_dense h)

end Frame
end Prism
