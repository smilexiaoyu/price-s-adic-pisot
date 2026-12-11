import Adic.Space
import Adic.Coding
import Mathlib.MeasureTheory.Measure.Prod
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

open MeasureTheory

theorem pull_null {G L : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
    (q : G →+ L) (hc : Continuous q) (ho : Surjective q)
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (ν : Measure L) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    {A : Set L} (hA : MeasurableSet A) (ha : ∀ᵐ y ∂ν, y ∈ A) :
    ∀ᵐ x ∂μ, q x ∈ A := by
  have hh : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, y + q x ∈ A := Eventually.of_forall fun x =>
    (measurePreserving_add_right ν (q x)).quasiMeasurePreserving.ae ha
  have hm : MeasurableSet {p : G × L | p.2 + q p.1 ∈ A} :=
    hA.preimage (continuous_snd.add (hc.comp continuous_fst)).measurable
  obtain ⟨y,hy⟩ := ((Measure.ae_ae_comm (p := fun x y => y + q x ∈ A) hm).mp hh).exists
  obtain ⟨z,rfl⟩ := ho y
  filter_upwards [(measurePreserving_add_right μ (-z)).quasiMeasurePreserving.ae hy] with x hx
  change q z + q (x + -z) ∈ A at hx
  rwa [map_add,map_neg,show q z + (q x + -q z) = q x by abel] at hx

namespace Frame
variable (c : Frame F)
def piece (i : Letter) : Set c.E := c.draw '' c.cyl i

theorem piece_compact (i : Letter) : IsCompact (c.piece i) :=
  (c.cl_cyl i).isCompact.image c.draw_con

theorem prefix_closure (i : Letter) :
    c.piece i = closure ((fun t => c.draw (c.orb t)) '' {t : ℕ | c.o.val (t:ℤ) = i}) := by
  have he (t : ℕ) : c.orb t ∈ c.cyl i ↔ c.o.val (t:ℤ) = i := by
    unfold orb T cyl
    rw [shift_iterate]
    simp [Directive.translate]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply mem_closure_iff.mpr
    intro V ho hv
    obtain ⟨_,⟨hg,hw⟩,t,rfl⟩ := (mem_closure_iff.mp (c.dense x)) _
      ((ho.preimage c.draw_con).inter (c.op_cyl i)) ⟨hv,hx⟩
    exact ⟨_,hg,t,(he t).mp hw,rfl⟩
  · apply closure_minimal _ (c.piece_compact i).isClosed
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,(he t).mpr ht,rfl⟩

abbrev Labels := Letter × c.q.ker
def patch (p : c.Labels) : Set c.E := {e | e - p.2.val ∈ c.piece p.1}

theorem cover (e : c.E) : ∃ p, e ∈ c.patch p := by
  obtain ⟨x,hx⟩ := c.onto (c.q e)
  let v : c.q.ker := ⟨e - c.draw x, by rw [AddMonoidHom.mem_ker,map_sub,q_draw,hx,sub_self]⟩
  exact ⟨(x.val 0,v),x,rfl,(sub_sub_cancel _ _).symm⟩

theorem unique (e : c.E) (he : c.q e ∈ c.coding.core) : ∃! p, e ∈ c.patch p := by
  obtain ⟨p,hp⟩ := c.cover e
  refine ⟨p,hp,fun r hr => ?_⟩
  obtain ⟨x,hx,ex⟩ := hp
  obtain ⟨z,hz,ez⟩ := hr
  have hu : c.phase x = c.q e := by rw [← c.q_draw,ex,map_sub,p.2.property,sub_zero]
  have hv : c.phase z = c.q e := by rw [← c.q_draw,ez,map_sub,r.2.property,sub_zero]
  have ht : x = z := c.coding.fiber_unique (show c.phase x ∈ c.coding.core from hu.symm ▸ he)
    (hu.trans hv.symm)
  subst z
  exact Prod.ext ((show x.val 0 = _ from hz).symm.trans hx)
    (Subtype.ext (sub_right_injective (ez.symm.trans ex)))

instance h_lc (n : ℕ) [AlphabetSize n] : LocallyCompactSpace (H n) :=
  (isClosed_eq (continuous_finsetSum univ fun i _ => (continuous_apply i :
    Continuous (fun v : V Letter => v i))) (continuous_const (y := (0:ℝ)))).locallyCompactSpace

instance d_sc : SecondCountableTopology c.D :=
  (IsInducing.subtypeVal (t := (c.D : Set c.K))).secondCountableTopology
instance h_sc (n : ℕ) [AlphabetSize n] : SecondCountableTopology (H n) :=
  (IsInducing.subtypeVal (t := (H n : Set (V Letter)))).secondCountableTopology
instance e_sc : SecondCountableTopology c.E :=
  inferInstanceAs (SecondCountableTopology ((H n) × c.D))

abbrev volumeE : Measure c.E := Measure.addHaar

theorem ae_core [Nat.AtLeastTwo AlphabetSize.card] :
    ∀ᵐ e ∂c.volumeE, c.q e ∈ c.coding.core :=
  pull_null c.q c.q_con c.q_onto c.volumeE c.Haar c.coding.measurableSet_core
    (c.coding.ae_core c.Haar (measurePreserving_add_right c.Haar c.stepK) c.null)

theorem tiles [Nat.AtLeastTwo AlphabetSize.card] :
    ∀ᵐ e ∂c.volumeE, ∃! p, e ∈ c.patch p := c.ae_core.mono c.unique

end Frame
end Prism
