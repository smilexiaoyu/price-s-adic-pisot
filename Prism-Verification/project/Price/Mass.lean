import Price.Realization
import Price.Dense

/-! # A scalar geometric criterion on the actual finite-dimensional torus -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Price

theorem union_overlap_bound {Y A : Type*} [MeasurableSpace Y] [Fintype A]
    (ν : Measure Y) [IsProbabilityMeasure ν] (B : A → Set Y)
    (hm : ∀ a, MeasurableSet (B a)) (hu : ⋃ a, B a = univ) {i j : A} (hij : i ≠ j) :
    1 + ν (B i ∩ B j) ≤ ∑ a, ν (B a) := by
  classical
  let I := Finset.univ.erase i
  let W := ⋃ a ∈ I, B a
  have he : W ∪ B i = univ := by
    rw [← hu]
    ext y
    simp only [W,I,mem_union,mem_iUnion,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro (⟨a,_,ha⟩ | h)
      · exact ⟨a,ha⟩
      · exact ⟨i,h⟩
    · rintro ⟨a,ha⟩
      by_cases e : a = i
      · exact Or.inr (e ▸ ha)
      · exact Or.inl ⟨a,e,ha⟩
  have hs : B i ∩ B j ⊆ W ∩ B i := fun y hy =>
    ⟨mem_iUnion₂.mpr ⟨j, by simp [I,hij.symm], hy.2⟩,hy.1⟩
  calc
    _ ≤ ν (W ∪ B i) + ν (W ∩ B i) := by rw [he,measure_univ]; exact add_le_add le_rfl (measure_mono hs)
    _ = ν W + ν (B i) := measure_union_add_inter W (hm i)
    _ ≤ (∑ a ∈ I, ν (B a)) + ν (B i) := add_le_add (measure_biUnion_finset_le I B) le_rfl
    _ = _ := Finset.sum_erase_add _ (fun a => ν (B a)) (Finset.mem_univ i)

namespace Directive

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

def cellMass (f : A → ℝ) (x : space σ s) (p : A) : ℝ≥0∞ :=
  ∑ i, haar (Coord p) (cell p f x i)

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.phase_onto (h : PRIC σ n l) (x : space σ s) (p : A) :
    Function.Surjective (h.phase x p) :=
  (h.coding x p (h.dense_rotation s p)).onto

theorem PRIC.cell_cover (h : PRIC σ n l) (x : space σ s) (p : A) :
    ⋃ a, cell p (h.freq s) x a = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨z,rfl⟩ := h.phase_onto x p y
  exact mem_iUnion.mpr ⟨z.val 0, by simpa using h.visit x p z 0⟩

theorem PRIC.one_le_mass (h : PRIC σ n l) (x : space σ s) (p : A) :
    1 ≤ cellMass (h.freq s) x p := by
  have hh := measure_iUnion_fintype_le (haar (Coord p)) (cell p (h.freq s) x)
  rwa [h.cell_cover x p,measure_univ] at hh

theorem PRIC.mass_iff (h : PRIC σ n l) (x : space σ s) (p : A) :
    cellMass (h.freq s) x p ≤ 1 ↔ Separated (h.freq s) x p := by
  have hm (a : A) : MeasurableSet (cell p (h.freq s) x a) :=
    (((h.compact_tile x a).image (continuous_quotient p)).isClosed).measurableSet
  constructor
  · intro hh i j hij
    have hb := (union_overlap_bound (haar (Coord p)) _ hm (h.cell_cover x p) hij).trans hh
    rw [← nonpos_iff_eq_zero, ← ENNReal.add_le_add_iff_left ENNReal.one_ne_top, add_zero]
    exact hb
  · intro hh
    have hd : Pairwise (Function.onFun (AEDisjoint (haar (Coord p))) (cell p (h.freq s) x)) :=
      fun i j hij => hh i j hij
    have he := measure_iUnion₀ hd (fun a => (hm a).nullMeasurableSet)
    rw [h.cell_cover x p,measure_univ,tsum_fintype] at he
    exact he.ge

variable [MeasurableSpace A] [BorelSpace A]

theorem PRIC.realize_of_mass (h : PRIC σ n l) (x : space σ s) (p : A)
    (hm : cellMass (h.freq s) x p ≤ 1) :
    Nonempty ((h.coding x p (h.dense_rotation s p)).MeasuredRealization (haar (Coord p))) ∧
      PureSystem (shift σ s) :=
  h.realize_of_separated x p (h.dense_rotation s p) ((h.mass_iff x p).mp hm)

def UnitMass (σ : Seq A) : Prop :=
  ∃ (f : A → ℝ) (x : space σ 0) (p : A), Frequencies σ 0 f ∧ cellMass f x p ≤ 1

/-- This theorem takes the upper bound as an explicit input. -/
theorem PRICE_of_mass (h : PRICE σ) (hm : UnitMass σ) : PisotConclusion σ := by
  obtain ⟨n,l,H,_⟩ := h
  obtain ⟨f,x,p,hf,ht⟩ := hm
  rw [H.freq_unique hf (H.freq_spec 0)] at ht
  exact (H.realize_of_mass x p ht).2

def PRICEConjecture (A : Type*) [Fintype A] [DecidableEq A] [TopologicalSpace A]
    [MeasurableSpace A] : Prop := ∀ σ : Seq A, PRICE σ → PisotConclusion σ

theorem reduction_to_mass (geometry : ∀ σ : Seq A, PRICE σ → UnitMass σ) :
    PRICEConjecture A := fun σ h => PRICE_of_mass h (geometry σ h)

end Directive
end Price
