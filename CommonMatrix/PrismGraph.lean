import CommonMatrix.PrefixCoding
import CommonMatrix.VolumeCompactness

/-! A compact extension of the actual PRICE prisms on directive space.
The generating graph includes every level of each recurrent witness, so the
frozen prism equation applies before taking closure. -/

open Matrix Set Filter Topology MeasureTheory
open Price Price.Directive
noncomputable section
namespace CommonMatrix
variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Family A I}
def tail (w : ℕ → I) (s : ℕ) : ℕ → I := fun k => w (s+k)

omit [Fintype A] in
theorem block_one_rule (w : ℕ → I) (s : ℕ) : block (F.directive w) s 1 = F.rule (w s) := by
  funext j
  simp [block, Family.directive]

omit [Fintype A] in
theorem block_eq_of_match (v w : ℕ → I) (s t n : ℕ)
    (hm : ∀ k < n, v (s+k) = w (t+k)) :
    block (F.directive v) s n = block (F.directive w) t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    simp only [block, Family.directive, hm n (Nat.lt_succ_self n), ih (fun k hk => hm k (by omega))]

theorem FrequencyData.tile_bound (d : FrequencyData F) {w : ℕ → I} {s : ℕ}
    (x : space (F.directive w) s) (i : A) {z : A → ℝ} (hz : z ∈ tile d.freq x i) :
    ∀ j, |z j| ≤ d.bound := by
  intro j
  apply closure_minimal (t := {u : A → ℝ | |u j| ≤ d.bound}) _
    (isClosed_le (continuous_apply j).abs continuous_const) hz
  rintro _ ⟨n, _, rfl⟩
  exact d.discrepancy w s _ (x.property 0 n) j

variable [TopologicalSpace A] [DiscreteTopology A]

/-- All observed prisms, paired with the corresponding tail directive. -/
def FrequencyData.observed (d : FrequencyData F) (i : A) : Set ((ℕ → I) × (A → ℝ)) :=
  {q | ∃ (v : ℕ → I) (s : ℕ) (n l : ℕ → ℕ) (H : PRIC (F.directive v) n l),
    q.1 = tail v s ∧ q.2 ∈ prism d.freq (tile d.freq (H.origin s) i)}

variable [TopologicalSpace I]
def FrequencyData.fiber (d : FrequencyData F) (w : ℕ → I) (i : A) : Set (A → ℝ) :=
  {z | (w,z) ∈ closure (d.observed i)}

omit [TopologicalSpace I] in
theorem FrequencyData.observed_bound (d : FrequencyData F) (i : A) :
    d.observed i ⊆ Prod.snd ⁻¹' Set.Icc (fun j => -(d.bound + |d.freq j|))
      (fun j => d.bound + |d.freq j|) := by
  rintro ⟨w,z⟩ ⟨v,s,n,l,H,_, y,hy,t,ht,he⟩
  change z = y + t • d.freq at he
  subst z
  have hb (j : A) : |(y + t • d.freq) j| ≤ d.bound + |d.freq j| := by
    change |y j + t * d.freq j| ≤ _
    apply (abs_add_le (y j) (t * d.freq j)).trans
    apply add_le_add (d.tile_bound _ _ hy j)
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  exact ⟨fun j => (abs_le.mp (hb j)).1, fun j => (abs_le.mp (hb j)).2⟩

theorem FrequencyData.compact_graph [Fintype I] (d : FrequencyData F) (i : A) :
    IsCompact (closure (d.observed i)) := by
  apply (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure
  intro p hp
  exact ⟨mem_univ _, closure_minimal (d.observed_bound i)
    (isClosed_Icc.preimage continuous_snd) hp⟩

theorem FrequencyData.usc_mass [Fintype I] [T2Space I] (d : FrequencyData F) (i : A) :
    UpperSemicontinuous (fun w => volume.real (d.fiber w i)) :=
  upperSemicontinuous_measureReal_of_compact_graph volume (d.compact_graph i)

theorem FrequencyData.fiber_compact [Fintype I] [T2Space I] (d : FrequencyData F)
    (w : ℕ → I) (i : A) : IsCompact (d.fiber w i) := by
  apply ((d.compact_graph i).image continuous_snd).of_isClosed_subset
    (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
  intro z hz
  exact ⟨(w,z), hz,rfl⟩

def prepend (a : I) (w : ℕ → I) : ℕ → I
  | 0 => a
  | n+1 => w n

theorem continuous_prepend (a : I) : Continuous (prepend a : (ℕ → I) → (ℕ → I)) :=
  continuous_pi fun k => by cases k with
    | zero => exact continuous_const
    | succ k => exact continuous_apply k

def affine (d : FrequencyData F) (a : I) (p : List A) (z : A → ℝ) : A → ℝ :=
  project d.freq p + (prismMatrix d.freq (F.rule a)) *ᵥ z

def prefixes (u : List A) (i : A) : Set (List A) := {p | ∃ t, u = p ++ i :: t}

omit [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
theorem finite_prefixes (u : List A) (i : A) : (prefixes u i).Finite := by
  apply u.inits.finite_toSet.subset
  rintro p ⟨t,ht⟩
  exact (List.mem_inits _ _).2 ⟨i :: t, ht.symm⟩

theorem FrequencyData.fiber_step [Fintype I] [T2Space I] (d : FrequencyData F)
    (w : ℕ → I) (i : A) {z : A → ℝ} (hz : z ∈ d.fiber w i) :
    ∃ (j : A) (p : List A), p ∈ prefixes (F.rule (w 0) j) i ∧
      z ∈ affine d (w 0) p '' d.fiber (leftShift w) j := by
  classical
  let g (a : I) (p : List A) (q : (ℕ → I) × (A → ℝ)) :=
    (prepend a q.1, affine d a p q.2)
  let U := ⋃ a : I, ⋃ j : A, ⋃ p ∈ prefixes (F.rule a j) i,
    g a p '' closure (d.observed j)
  have closed : IsClosed U := by
    apply isClosed_iUnion_of_finite
    intro a
    apply isClosed_iUnion_of_finite
    intro j
    apply (finite_prefixes _ _).isClosed_biUnion
    intro p _
    apply ((d.compact_graph j).image _).isClosed
    apply Continuous.prodMk ((continuous_prepend a).comp continuous_fst)
    exact continuous_const.add ((prismMatrix d.freq (F.rule a)).toLin'.continuous_of_finiteDimensional.comp
      continuous_snd)
  have gen : d.observed i ⊆ U := by
    rintro ⟨v,z⟩ ⟨u,s,n,l,H,hv,hz⟩
    change v = tail u s at hv
    subst v
    rw [d.freq_eq H s] at hz
    obtain ⟨j,p,t,y,hp,hy,he⟩ := (H.prism_equation 1 _ _ (H.origin_spec s)
      (H.origin_spec (s+1)) i z).mp hz
    rw [block_one_rule] at hp he
    rw [← d.freq_eq H s] at he
    rw [← d.freq_eq H (s+1)] at hy
    refine mem_iUnion.mpr ⟨u s, mem_iUnion.mpr ⟨j, mem_iUnion₂.mpr ⟨p, ⟨t,hp⟩,
      (tail u (s+1),y), subset_closure ⟨u,s+1,n,l,H,rfl,hy⟩, ?_⟩⟩⟩
    apply Prod.ext _ he.symm
    funext k
    cases k with
    | zero => simp [g, prepend, tail]
    | succ k => change u (s+1+k) = u (s+(k+1)); congr 1; omega
  obtain ⟨a,ha⟩ := mem_iUnion.mp (closure_minimal gen closed hz)
  obtain ⟨j,hj⟩ := mem_iUnion.mp ha
  obtain ⟨p,hp,⟨v,y⟩,hy,he⟩ := mem_iUnion₂.mp hj
  have hw : prepend a v = w := congrArg Prod.fst he
  have h0 : a = w 0 := congrFun hw 0
  have hl : v = leftShift w := funext fun k => congrFun hw (k+1)
  exact ⟨j,p,h0 ▸ hp, y, hl ▸ hy, h0 ▸ congrArg Prod.snd he⟩

end CommonMatrix
