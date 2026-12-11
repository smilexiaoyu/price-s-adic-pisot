import Adic.Sample
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

def margin := 4*c.d.L*c.d.D + 2*c.d.L + 1
def offsets := {z : Population | |c.d.H z| ≤ c.margin ∧ ∀ i, |piVec c.d.f z i| ≤ 1 + c.d.D + c.d.D}

theorem finite_offsets : c.offsets.Finite := by
  let : Nonempty I := ⟨c.w 0⟩
  let d := c.d
  let R := 1 + d.D + d.D
  let K := (c.margin + d.L * R) / d.ρ
  choose N hN using fun i => exists_int_ge (R + K * |d.f i|)
  let box := Set.univ.pi fun i => Set.Icc (-(N i)) (N i)
  refine (show box.Finite from Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro z hz i _
  have h := d.dot_bound _ hz.2
  rw [d.proj_dot] at h
  have ht : |∑ i, (z i : ℝ)| ≤ K := by
    apply (le_div_iff₀ d.rho_pos).mpr
    rw [← abs_of_pos d.rho_pos, ← abs_mul]
    have he : ∀ a b : ℝ, |b| ≤ |a| + |a-b| := fun a b => by
      simpa only [sub_sub_cancel] using abs_sub a (a-b)
    exact (he (d.H z) _).trans (add_le_add hz.1 h)
  have hi : |(z i : ℝ)| ≤ (N i : ℝ) := by
    apply le_trans _ (hN i)
    have he : (z i : ℝ) = piVec d.f z i + (∑ j, (z j : ℝ)) * d.f i := (sub_add_cancel ..).symm
    calc
      _ = _ := congrArg abs he
      _ ≤ _ := (abs_add_le ..).trans (add_le_add (hz.2 i) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
  exact abs_le.mp (by exact_mod_cast hi : |z i| ≤ N i)


theorem cut_error {m R t : ℕ} (e : c.Cut m R t) :
    |c.d.H (F.matrix ^ m *ᵥ population e.x) - t*c.d.ρ| ≤
      2*c.d.L*c.d.D + c.d.β^m * c.d.L := by
  let : Nonempty I := ⟨c.w 0⟩
  have hx : e.x.flatMap (c.tileWord m) ∈ language (F.directive c.w) 0 :=
    inflate_mem (s := 0) (n := m) (by simpa using e.legal)
  have hu := abs_le.mp (c.d.error hx)
  rw [tileWord,Nonunit.Model.pop_B] at hu
  have ha := (abs_le.mp (c.d.error (w := c.w) (s := 0) (u := B F c.w 0 m e.a)
    ⟨m,e.a,List.infix_rfl⟩)).1
  rw [c.d.size] at ha
  have hr := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.bound.le) c.d.rho_pos.le
  have hp := e.pos
  unfold tileWord at hp hr
  rw [congrArg (Nat.cast : ℕ → ℝ) hp,Nat.cast_add,add_mul]
  have ht := mul_le_mul_of_nonneg_left (c.d.upper e.a) (pow_pos c.d.bpos m).le
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) e.r) c.d.rho_pos.le,
    mul_nonneg c.d.Lpos.le c.d.hd, mul_nonneg (pow_pos c.d.bpos m).le c.d.Lpos.le]

theorem compare {m R s k : ℕ} (e : c.Cut m R s) (f : c.Cut m R (s+k))
    (h : c.d.Return m k) :
    ∃ z ∈ c.offsets, (f.r : ℤ) = (e.r : ℤ) - ∑ i, (F.matrix ^ m *ᵥ z) i := by
  obtain ⟨v,hv,hp,hh⟩ := h
  let z := population f.x - population e.x - v
  refine ⟨z,⟨?_,fun i => ?_⟩,?_⟩
  · have he := abs_le.mp (c.cut_error e)
    have hf := abs_le.mp (c.cut_error f)
    rw [Nat.cast_add,add_mul] at hf
    have ha := abs_le.mp hh
    have hb := one_le_pow₀ c.d.hb.le (n := m)
    have hg := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*c.d.L*c.d.D+1 by
      have := c.d.hd; have := c.d.Lpos; positivity)
    have hs := c.d.scale m z
    unfold z at hs
    rw [mulVec_sub,mulVec_sub,map_sub,map_sub] at hs
    have h1 : 0 ≤ c.d.L*c.d.D := mul_nonneg c.d.Lpos.le c.d.hd
    apply (mul_le_mul_iff_right₀ (pow_pos c.d.bpos m)).mp
    rw [← abs_of_pos (pow_pos c.d.bpos m), ← abs_mul,abs_of_pos (pow_pos c.d.bpos m),margin]
    rw [abs_le]
    constructor <;> unfold z <;> linarith
  · unfold z
    rw [piVec_sub,piVec_sub,Pi.sub_apply,Pi.sub_apply]
    have hu := (abs_sub ..).trans (add_le_add (c.d.proj_bound f.legal i) (c.d.proj_bound e.legal i))
    exact (abs_sub ..).trans ((add_le_add hu (hp i)).trans (by linarith))
  · have hlen (u : List Letter) : (∑ i, (F.matrix ^ m *ᵥ population u) i) =
        ((u.flatMap (c.tileWord m)).length : ℤ) := by
      rw [← Nonunit.Model.pop_B F c.w 0 m u,pop_eq,sum_counts]
    simp only [z,mulVec_sub,Pi.sub_apply,sum_sub_distrib,hv,hlen]
    have := e.pos
    have := f.pos
    omega

abbrev Index := Letter × Letter × c.offsets
instance : Finite c.Index := by
  let : Finite c.offsets := c.finite_offsets
  unfold Index; infer_instance

theorem representatives (R : ℕ) (y : c.K) : ∃ f : c.Index → c.X,
    (∀ i, c.phase (f i) = y) ∧ ∀ x, c.phase x = y → ∃ i, c.seg R (f i) = c.seg R x := by
  classical
  obtain ⟨m,hm⟩ := (c.d.ok.growth c.w 0 R).exists
  obtain ⟨S,hS,hs⟩ := c.sample m R y
  obtain ⟨x,hx⟩ := c.onto y
  obtain ⟨t,ht,_⟩ := hS x hx
  have he : ∃ t, t ∈ S := ⟨_,ht⟩
  let s := Nat.find he
  obtain ⟨e⟩ := c.cut m R s hm
  let W (i : c.Index) := pattern (c.tileWord m) R i.1 i.2.1
    ((e.r : ℤ) - ∑ j, (F.matrix ^ m *ᵥ i.2.2.val) j).toNat
  have h (i : c.Index) : ∃ u, c.phase u = y ∧
      ((∃ z, c.phase z = y ∧ c.seg R z = W i) → c.seg R u = W i) := by
    by_cases hi : ∃ z, c.phase z = y ∧ c.seg R z = W i
    · obtain ⟨z,hz,hz'⟩ := hi; exact ⟨z,hz,fun _ => hz'⟩
    exact ⟨x,hx,fun h => (hi h).elim⟩
  choose f hf hw using h
  refine ⟨f,hf,fun u hu => ?_⟩
  obtain ⟨l,hl,hl'⟩ := hS u hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ l from Nat.find_min' he hl)
  obtain ⟨a⟩ := c.cut m R (s+k) hm
  obtain ⟨z,hz,eq⟩ := c.compare e a (hs s (Nat.find_spec he) k hl)
  let i : c.Index := (a.a,a.b,⟨z,hz⟩)
  have hi : c.seg R u = W i := by
    rw [← hl',a.read]
    unfold W i
    simp only [← eq,Int.toNat_natCast]
  exact ⟨i,(hw i ⟨u,hu,hi⟩).trans hi.symm⟩

end Frame
end Prism
