import Adic.Cut
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

def Z := closure (Set.range fun t : ℕ => (c.orb t,t • c.stepK))

theorem z_orb (t : ℕ) : (c.orb t,t • c.stepK) ∈ c.Z := subset_closure ⟨t,rfl⟩
theorem closed : IsClosed c.Z := isClosed_closure

theorem transport {x : c.X} {y : c.K} (h : (x,y) ∈ c.Z) (t : ℕ) :
    (c.T^[t] x,y+t • c.stepK) ∈ c.Z := by
  let f : c.X × c.K → c.X × c.K := fun p => (c.T^[t] p.1,p.2+t • c.stepK)
  have hc : Continuous f := ((c.T.continuous.iterate t).comp continuous_fst).prodMk
    (continuous_snd.add continuous_const)
  change (x,y) ∈ f ⁻¹' c.Z
  refine closure_minimal ?_ (c.closed.preimage hc) h
  rintro _ ⟨j,rfl⟩
  change (c.T^[t] (c.T^[j] c.o),j • c.stepK + t • c.stepK) ∈ c.Z
  rw [← iterate_add_apply,add_comm (j • _),← add_smul]
  exact c.z_orb _

theorem addZ {x : c.X} {y a : c.K} (h : (x,y) ∈ c.Z) (ha : (c.o,a) ∈ c.Z) :
    (x,y+a) ∈ c.Z := by
  change (x,y) ∈ (fun p : c.X × c.K => (p.1,p.2+a)) ⁻¹' c.Z
  refine closure_minimal ?_ (c.closed.preimage (continuous_fst.prodMk
    (continuous_snd.add continuous_const))) h
  rintro _ ⟨j,rfl⟩
  change (c.orb j,j • c.stepK + a) ∈ c.Z
  rw [add_comm]; exact c.transport ha _

theorem first {x : c.X} {y : c.K} (h : (x,y) ∈ c.Z) : y.val 0 + red (c.g x) = 0 := by
  let f := fun p : c.X × c.K => p.2.val 0 + red (c.g p.1)
  have hc : Continuous f := ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).add
    (red_con.comp (c.gcont.comp continuous_fst))
  change (x,y) ∈ {p | f p = 0}
  refine closure_minimal ?_ (isClosed_eq hc continuous_const) h
  rintro _ ⟨t,rfl⟩
  change t • c.phi c.d.f 0 + red (c.g (c.orb t)) = 0
  rw [c.phi_zero,c.formula,map_sub,map_nsmul, (red_zero _).mpr ⟨_,rfl⟩]
  abel

theorem liftExists (x : c.X) : ∃ y, (x,y) ∈ c.Z := by
  have hh : x ∈ Prod.fst '' c.Z := by
    refine closure_minimal ?_ (c.closed.isCompact.image continuous_fst).isClosed (c.dense x)
    rintro _ ⟨t,rfl⟩
    exact ⟨_,c.z_orb t,rfl⟩
  obtain ⟨⟨x,y⟩,hy,rfl⟩ := hh
  exact ⟨y,hy⟩

theorem lengths : ∃ C : ℕ, ∀ m : ℕ, ∃ R : ℕ, 0 < R ∧
    (∀ i, R ≤ (c.tileWord m i).length) ∧ (∀ i, (c.tileWord m i).length ≤ C*R) := by
  let : Nonempty I := ⟨c.w 0⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ c.d.ℓ univ_nonempty
  obtain ⟨C,hC⟩ := exists_nat_gt ((c.d.L / c.d.ℓ a * c.d.L + c.d.L*c.d.D) / c.d.ρ)
  have hc := (div_lt_iff₀ c.d.rho_pos).mp hC
  refine ⟨C,fun m => ?_⟩
  obtain ⟨b,_,hb⟩ := exists_min_image univ (fun i => (c.tileWord m i).length) univ_nonempty
  let R := (c.tileWord m b).length
  have hr : 0 < R := c.d.ok.nonempty_block _ _ _ _
  refine ⟨R,hr,fun i => hb _ (mem_univ i),fun i => ?_⟩
  have he := c.d.height_le (c.tileWord m b)
  rw [tileWord,c.d.size] at he
  have hβ : c.d.β ^ m ≤ (R : ℝ) * (c.d.L / c.d.ℓ a) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (c.d.pos a)).mpr ((mul_le_mul_of_nonneg_left (ha b (mem_univ _))
      (pow_pos c.d.bpos m).le).trans he)
  have hu := (abs_le.mp (c.d.error (w := c.w) (s := 0) (u := B F c.w 0 m i)
    ⟨m,i,List.infix_rfl⟩)).1
  rw [c.d.size] at hu
  have hi := mul_le_mul hβ (c.d.upper i) (c.d.pos i).le
    (le_trans (pow_pos c.d.bpos m).le hβ)
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hl : ((B F c.w 0 m i).length : ℝ) ≤ ((C*R : ℕ) : ℝ) := by
    apply (mul_le_mul_iff_left₀ c.d.rho_pos).mp
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_right h1 (mul_nonneg c.d.Lpos.le c.d.hd)]
  exact_mod_cast hl

abbrev code (L : ℕ) := Letter × Letter × Fin L

def table (m R L : ℕ) (q : code (n := n) L) : (Fin R → Letter) × Tor Letter :=
  (pattern (c.tileWord m) R q.1 q.2.1 q.2.2.val,
    c.phi (castZ (population ((c.tileWord m q.1).take q.2.2.val))) m)

theorem record {m R L : ℕ} (hl : ∀ i, R ≤ (c.tileWord m i).length)
    (hu : ∀ i, (c.tileWord m i).length ≤ L)
    {x : c.X} {y : c.K} (h : (x,y) ∈ c.Z) :
    (c.seg R x, y.val m + c.phi (c.g x) m) ∈ Set.range (c.table m R L) := by
  let f := fun p : c.X × c.K => (c.seg R p.1,p.2.val m + c.phi (c.g p.1) m)
  have hc : Continuous f := ((c.seg_con R).comp continuous_fst).prodMk
    (((continuous_apply m).comp (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_apply m).comp (c.phi_con.comp (c.gcont.comp continuous_fst))))
  change (x,y) ∈ f ⁻¹' Set.range (c.table m R L)
  refine closure_minimal ?_ ((Set.finite_range _).isClosed.preimage hc) h
  rintro _ ⟨t,rfl⟩
  obtain ⟨e⟩ := c.cut m R t hl
  refine ⟨(e.a,e.b,⟨e.r,e.bound.trans_le (hu _)⟩),Prod.ext e.read.symm ?_⟩
  change c.phi (castZ (population ((c.tileWord m e.a).take e.r))) m =
    t • c.phi c.d.f m + c.phi (c.g (c.orb t)) m
  rw [c.formula,e.pre,population_append,show population (e.x.flatMap (c.tileWord m)) = _
    from Nonunit.Model.pop_B F c.w 0 m e.x]
  have ha (z u : Population) : castZ (z+u) = castZ z + castZ u := by funext i; simp [castZ]
  rw [ha,map_sub,map_add,map_nsmul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,c.phi_lattice]; abel

end Frame
end Prism
