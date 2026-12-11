import Price.Strip
import Price.Match

/-! # Uniformly many endpoint records for arbitrary lattice windows -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem uniform_colors (f : A → ℝ) (hf : ‖f‖ ≤ 1) (R : ℝ) (W : ℤ) :
    ∃ K : ℕ, ∀ (m : ℤ) (S : Fin (K+1) → Finset (Edge A)),
      (∀ i, ∀ e ∈ S i, ‖piVec f e.1‖ ≤ R ∧ |layerZ e.1| ≤ m) →
      ∃ color : Fin (K+1) → Fin K, ∀ i j, color i = color j → Agree m W (S i) (S j) := by
  classical
  obtain ⟨N,hN⟩ := collar_count f hf R W
  refine ⟨2^N,?_⟩
  intro m S hs
  let C (i) := (S i).filter (fun e => m - W < |layerZ e.1|)
  let U := univ.biUnion C
  have hc : U.card ≤ N := by
    apply hN m
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    obtain ⟨hd,he'⟩ := hs i e ha
    exact ⟨hd,abs_le.mpr (by constructor <;> omega)⟩
  let F := U.powerset
  have hF : F.card ≤ 2^N := by
    rw [show F = U.powerset from rfl,card_powerset]
    exact Nat.pow_le_pow_right (by decide) hc
  let code (i) : F := ⟨C i,mem_powerset.mpr (subset_biUnion_of_mem C (mem_univ i))⟩
  let enc := F.equivFin
  refine ⟨fun i => Fin.castLE hF (enc (code i)),?_⟩
  intro i j he e hd
  have hc' : C i = C j := congrArg Subtype.val (enc.injective
    (show enc (code i) = enc (code j) from Fin.ext (congrArg (@Fin.val (2^N)) he)))
  have hm : e ∈ C i ↔ e ∈ C j := by rw [hc']
  simpa [C,hd] using hm

end Price.Directive
