import Adic.Phase
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

theorem sum_zero (y : c.K) : ∑ i, y.val 0 i = 0 := by
  have he : (fun y : c.K => ∑ i, y.val 0 i) = fun _ => (0 : UnitAddCircle) := by
    refine c.rot_dense.equalizer (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).comp ((continuous_apply (0:ℕ)).comp
        (continuous_subtype_val : Continuous fun x : c.K => x.val)))) continuous_const ?_
    funext t
    change ∑ i, t • c.phi c.d.f 0 i = (0 : UnitAddCircle)
    rw [← Finset.smul_sum,phi_zero]
    have hh : ∑ i, red c.d.f i = 0 := by
      let r := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
      change ∑ i, r (c.d.f i) = 0
      rw [← map_sum,c.d.norm]
      exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨1,one_smul ..⟩
    rw [hh,smul_zero]
  exact congrFun he y

theorem level (v : V Letter) (hv : ∑ i, v i = 0) : ∃ y : c.K, y.val 0 = red v := by
  obtain ⟨p⟩ := c.d.ok.alphabet
  let π := fun y : c.K => fun i : {j : Letter // j ≠ p} => y.val 0 i.val
  have hc : Continuous π := continuous_pi fun i => (continuous_apply i.val).comp
    ((continuous_apply 0).comp (continuous_subtype_val : Continuous fun x : c.K => x.val))
  have hr : (fun i : {j : Letter // j ≠ p} => red v i.val) ∈ Set.range π := by
    refine closure_minimal ?_ (isCompact_range hc).isClosed (c.densePlane p _)
    rintro _ ⟨t,rfl⟩
    refine ⟨-(t • c.stepK),?_⟩
    funext i
    change -(t • c.phi c.d.f 0 i.val) = t • ((-c.d.f i.val : ℝ) : UnitAddCircle)
    rw [phi_zero,AddCircle.coe_neg,smul_neg]; rfl
  obtain ⟨y,hy⟩ := hr
  refine ⟨y,?_⟩
  have hd (j : Letter) (hj : j ≠ p) : y.val 0 j = red v j := congrFun hy ⟨j,hj⟩
  funext j
  by_cases hj : j = p
  · subst j
    have ht : ∑ i, red v i = 0 := by
      let r := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
      change ∑ i, r (v i) = 0
      rw [← map_sum,hv,map_zero]
    have he := (c.sum_zero y).trans ht.symm
    rw [← add_sum_erase _ _ (mem_univ p),← add_sum_erase _ (red v) (mem_univ p)] at he
    have hu : ∑ i ∈ univ.erase p, y.val 0 i = ∑ i ∈ univ.erase p, red v i :=
      sum_congr rfl fun i h => hd i (mem_erase.mp h).1
    rw [hu] at he
    exact add_right_cancel he
  exact hd _ hj

theorem red_surj (u : Tor Letter) : ∃ v, red v = u := by
  choose v h using fun i => QuotientAddGroup.mk_surjective (u i)
  exact ⟨v,funext h⟩

theorem adj (M : Matrix Letter Letter ℤ) (x : Tor Letter) :
    act M.adjugate (act M x) = M.det • x := by
  obtain ⟨v,rfl⟩ := red_surj x
  rw [act_red,act_red,mulVec_mulVec,← map_zsmul]
  have he : Rmat M.adjugate * Rmat M = Rmat (M.adjugate * M) :=
    (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm
  rw [he,Matrix.adjugate_mul]
  have hh : Rmat (M.det • (1 : Matrix Letter Letter ℤ)) =
      (M.det : ℝ) • (1 : Matrix Letter Letter ℝ) := by
    ext i j; simp only [Rmat,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Int.coe_castRingHom,Int.cast_mul,Matrix.one_apply]; split <;> simp
  rw [hh,smul_mulVec,one_mulVec]
  congr 1
  funext i
  simp [zsmul_eq_mul]

theorem annihilate {u : Tower Letter} (h : ∀ m k, act (F.matrix ^ k) (u (m+k)) = u m)
    (h0 : u 0 = 0) (m : ℕ) : F.matrix.det ^ m • u m = 0 := by
  have he := h 0 m
  rw [zero_add,h0] at he
  rw [← det_pow, ← adj, he,map_zero]

theorem plane (v : V Letter) (hv : ∑ i, v i = 0) : c.phi v ∈ c.K := by
  let U (m : ℕ) : Set c.K := {y | y.val m = c.phi v m}
  have hc (m) : IsClosed (U m) := isClosed_eq ((continuous_apply m).comp
    (continuous_subtype_val : Continuous fun y : c.K => y.val)) continuous_const
  have hm (m) : U (m+1) ⊆ U m := by
    intro y hy
    change y.val m = c.phi v m
    rw [← c.down y m 1, ← c.lower v m 1, show y.val (m+1) = _ from hy]
  have he (m : ℕ) : (U m).Nonempty := by
    let d := F.matrix.det ^ m
    have hd : (d:ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero m c.d.ok.nonsingular
    let w := (d:ℝ)⁻¹ • v
    have hw : ∑ i, w i = 0 := by simp only [w,Pi.smul_apply,smul_eq_mul,← mul_sum,hv,mul_zero]
    obtain ⟨y,hy⟩ := c.level w hw
    have hk : d • (y.val m - c.phi w m) = 0 :=
      annihilate (F := F) (u := y.val - c.phi w)
        (fun a b => by rw [Pi.sub_apply,map_sub,c.down,c.lower];rfl)
        (by rw [Pi.sub_apply,hy,c.phi_zero,sub_self]) m
    rw [smul_sub,sub_eq_zero] at hk
    refine ⟨d • y,?_⟩
    change d • y.val m = c.phi v m
    have he : d • w = v := by
      rw [← Int.cast_smul_eq_zsmul ℝ d w]
      exact smul_inv_smul₀ hd _
    rw [hk,← Pi.smul_apply,← map_zsmul,he]
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed U
    hm he (hc 0).isCompact hc
  have e : y.val = c.phi v := funext (fun i => mem_iInter.mp hy i)
  exact e ▸ y.property

end Frame
end Prism
