import Adic.Tower
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

theorem indep (q : Population) (h : ∑ i, (q i : ℝ) * c.d.f i = 0) : q = 0 := by
  have hz (j : Letter) : ∀ᶠ m in atTop, (q ᵥ* F.matrix ^ m) j = 0 := by
    have ht (i : Letter) : Tendsto (fun m => columnError F.matrix c.d.f m i j) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Real.norm_eq_abs] using (c.d.sums i j).tendsto_atTop_zero
    have hl := tendsto_finsetSum univ fun i _ => (ht i).const_mul (q i : ℝ)
    simp only [mul_zero,sum_const_zero] at hl
    filter_upwards [hl.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)] with m hm
    let L := ∑ k, ((F.matrix ^ m) k j : ℝ)
    have hs : ∑ i, (q i : ℝ) * (L * c.d.f i) = 0 := by
      rw [show (fun i => (q i : ℝ) * (L * c.d.f i)) = fun i => L * (q i * c.d.f i) by
        funext i; ring, ← mul_sum,h,mul_zero]
    unfold L at hs
    simp only [columnError,mul_sub,sum_sub_distrib,hs,sub_zero] at hm
    have hu : |(q ᵥ* F.matrix ^ m) j| < 1 := by unfold vecMul dotProduct; exact_mod_cast hm
    have := abs_lt.mp hu
    omega
  obtain ⟨m,hm⟩ := (eventually_all.mpr hz).exists
  have hq : castZ q ᵥ* Rmat (F.matrix ^ m) = 0 := by
    funext j
    simpa [castZ,Rmat,vecMul,dotProduct] using congrArg (Int.cast : ℤ → ℝ) (hm j)
  have he : castZ q = 0 := by
    have hi := congrArg (fun v => v ᵥ* (Rmat (F.matrix ^ m))⁻¹) hq
    simpa only [vecMul_vecMul,Matrix.mul_nonsing_inv _ (c.unit m),vecMul_one,zero_vecMul] using hi
  funext i
  exact_mod_cast (show (q i : ℝ) = 0 from congrFun he i)

theorem densePlane (p : Letter) :
    DenseRange (fun t : ℕ => t • (fun i : {a : Letter // a ≠ p} =>
      ((- c.d.f i.val : ℝ) : UnitAddCircle))) := by
  apply denseRange_nsmul_of_no_integer_relation
  intro k m hm
  let a (i : Letter) : ℤ := if hi : i ≠ p then k ⟨i, hi⟩ else 0
  have ha : ∑ i, (a i : ℝ) * (-c.d.f i) = m := by
    rw [← sum_erase (univ : Finset Letter) (a := p) (by simp [a]),
      sum_subtype (univ.erase p) (p := fun i => i ≠ p) (fun i => by simp)]
    calc
      _ = ∑ i : {i : Letter // i ≠ p}, (k i : ℝ) * (-c.d.f i.val) := by
        exact sum_congr rfl fun i _ => by simp [a, i.property]
      _ = m := hm
  have hz : (fun i => a i + m) = 0 := by
    apply c.indep
    simp only [Int.cast_add, add_mul, sum_add_distrib, ← mul_sum, c.d.norm,
      mul_one]
    simp only [mul_neg, sum_neg_distrib] at ha
    linarith
  have hm0 : m = 0 := by simpa [a] using congrFun hz p
  funext i
  simpa [a, i.property, hm0] using congrFun hz i.val



def seg (R : ℕ) (x : c.X) := fun i : Fin R => x.val (i.val : ℤ)

theorem seg_con (R : ℕ) : Continuous (c.seg R) := by
  exact continuous_pi fun i => (continuous_apply (i.val : ℤ)).comp
    (continuous_subtype_val : Continuous fun x : c.X => x.val)

theorem g_eq {x y : c.X} (hw : ∀ i : ℕ, x.val (i : ℤ) = y.val (i : ℤ)) : c.g x = c.g y := by
  have hd (m : ℕ) : disp c.d.f x m = disp c.d.f y m := by
    apply congrArg (project _)
    apply congrArg List.ofFn
    funext i
    simpa only [zero_add] using hw i.val
  apply c.realModel.unique_lift _ (c.realModel.lift_spec y)
  intro t
  change c.g x + disp c.d.f y t ∈ tile c.d.f c.o (y.val (t : ℤ))
  rw [← hd t, ← hw t]
  exact c.realModel.lift_spec x t

def pref (t : ℕ) := window c.o.val 0 t
theorem formula (t : ℕ) : c.g (c.orb t) = castZ (population (c.pref t)) - t • c.d.f := by
  rw [c.g_orb,pop_eq]
  funext i
  simp [disp,project,pref,num,castZ,nsmul_eq_mul]

theorem g_inj : Injective fun t => c.g (c.orb t) := by
  intro s t he
  change c.g (c.orb s) = c.g (c.orb t) at he
  rw [c.formula,c.formula] at he
  let : Nontrivial Letter := Fintype.one_lt_card_iff_nontrivial.mp c.d.ok.letters
  obtain ⟨i,j,hij⟩ := exists_pair_ne (α := Letter)
  let a := population (c.pref s) i - population (c.pref t) i
  let b := (s:ℤ)-t
  have ha : (b : ℝ) * c.d.f i = a := by
    have hh := congrFun he i
    simp only [Pi.sub_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,castZ] at hh
    unfold b a; push_cast; linarith
  have hq : (fun k => (if i = k then b else 0) - a) = 0 := by
    apply c.indep
    simp [sub_mul,sum_sub_distrib,← mul_sum,c.d.norm,ite_mul,ha]
  have h0 := congrFun hq j
  have h1 := congrFun hq i
  simp [hij,b] at h0 h1
  omega

abbrev dictionary (R : ℕ) := Set.range (c.seg R)

open scoped Classical in
theorem complexity (R : ℕ) : R < Fintype.card (c.dictionary R) := by
  classical
  induction R with
  | zero => exact Fintype.card_pos_iff.mpr ⟨⟨_,c.o,rfl⟩⟩
  | succ R ih =>
    let cut : c.dictionary (R+1) → c.dictionary R := fun w =>
      ⟨fun i => w.val i.castSucc,by obtain ⟨x,hx⟩ := w.property; rw [← hx]; exact ⟨x,rfl⟩⟩
    have hs : Surjective cut := by
      rintro ⟨_,x,rfl⟩
      exact ⟨⟨_,x,rfl⟩,rfl⟩
    have hn : ¬ Injective cut := by
      intro hi
      have extn (x y : c.X) (e : c.seg R x = c.seg R y) : c.seg (R+1) x = c.seg (R+1) y :=
        congrArg Subtype.val (hi (a₁ := ⟨_,x,rfl⟩) (a₂ := ⟨_,y,rfl⟩) (Subtype.ext e))
      obtain ⟨s,t,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun t : ℕ => (⟨_,c.orb t,rfl⟩ : c.dictionary R))
      apply hne
      apply c.g_inj
      apply c.g_eq
      intro i
      have h (x y : c.X) (e : c.seg R x = c.seg R y) : x.val (i:ℤ) = y.val (i:ℤ) := by
        induction i generalizing x y with
        | zero => exact congrFun (extn x y e) ⟨0,by omega⟩
        | succ i ih =>
          have ee : c.seg R (c.T x) = c.seg R (c.T y) := by
            funext j
            have ej := congrFun (extn x y e) j.succ
            simpa [seg,T,Directive.shift,Directive.translate] using ej
          simpa [T,Directive.shift,Directive.translate] using ih _ _ ee
      exact h _ _ (congrArg Subtype.val he)
    have ht := Fintype.card_lt_of_surjective_not_injective cut hs hn
    omega

end Frame
end Prism
