import Adic.Frame
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

abbrev V (A : Type) := A → ℝ
abbrev Tor (A : Type) := A → UnitAddCircle
abbrev Tower (A : Type) := ℕ → Tor A

def red : V Letter →+ Tor Letter where
  toFun v i := (v i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' x y := by funext i; simp

theorem red_con : Continuous (red (n := n)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' _).comp (continuous_apply i)

def castZ (z : Population) : V Letter := fun i => z i

theorem red_zero (v : V Letter) : red v = 0 ↔ ∃ z : Population, castZ z = v := by
  constructor
  · intro h
    have hi (i : Letter) : ∃ k : ℤ, (k : ℝ) = v i := by
      simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff (1:ℝ)).mp
        (show (v i : UnitAddCircle) = 0 from congrFun h i)
    choose z hz using hi
    exact ⟨z,funext hz⟩
  · rintro ⟨z,rfl⟩
    funext i
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨z i,by simp [zsmul_eq_mul,castZ]⟩

def act (M : Matrix Letter Letter ℤ) : Tor Letter →+ Tor Letter where
  toFun x i := ∑ j, M i j • x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [smul_add, sum_add_distrib]

theorem act_con (M : Matrix Letter Letter ℤ) : Continuous (act M) :=
  by
    apply continuous_pi
    intro i
    change Continuous (fun x : Tor Letter => ∑ j, M i j • x j)
    fun_prop

abbrev Rmat (M : Matrix Letter Letter ℤ) := M.map (Int.castRingHom ℝ)

theorem act_red (M : Matrix Letter Letter ℤ) (v : V Letter) :
    act M (red v) = red (Rmat M *ᵥ v) := by
  funext i
  change (∑ j, M i j • (v j : UnitAddCircle)) = (((Rmat M *ᵥ v) i : ℝ) : UnitAddCircle)
  simp only [mulVec,dotProduct,Rmat,Matrix.map_apply,Int.coe_castRingHom,← AddCircle.coe_zsmul,
    zsmul_eq_mul]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) (fun j => (M i j : ℝ) * v j) univ).symm

theorem cast_mat (M : Matrix Letter Letter ℤ) (z : Population) :
    Rmat M *ᵥ castZ z = castZ (M *ᵥ z) := by
  funext i; simp [castZ,Rmat,mulVec,dotProduct]

namespace Frame
variable (c : Frame F)
include c in
theorem unit (m : ℕ) : IsUnit (Rmat (F.matrix ^ m)).det := by
  change IsUnit (((Int.castRingHom ℝ).mapMatrix (F.matrix ^ m)).det)
  rw [← RingHom.map_det,det_pow]
  exact isUnit_iff_ne_zero.mpr (by simp [c.d.ok.nonsingular])

def phi (_c : Frame F) : V Letter →+ Tower Letter where
  toFun v m := red ((Rmat (F.matrix ^ m))⁻¹ *ᵥ v)
  map_zero' := by funext m; simp
  map_add' x y := by funext m; simp [mulVec_add]

theorem phi_con : Continuous c.phi :=
  continuous_pi fun m => red_con.comp ((Rmat (F.matrix ^ m))⁻¹).toLin'.continuous_of_finiteDimensional

@[simp] theorem phi_zero (v : V Letter) : c.phi v 0 = red v := by
  change red ((Rmat (F.matrix ^ 0))⁻¹ *ᵥ v) = _
  simp [Rmat]

theorem lower (v : V Letter) (m k : ℕ) :
    act (F.matrix ^ k) (c.phi v (m+k)) = c.phi v m := by
  change act _ (red _) = red _
  rw [act_red, mulVec_mulVec]
  have e : Rmat (F.matrix ^ (m+k)) = Rmat (F.matrix ^ m) * Rmat (F.matrix ^ k) := by
    rw [pow_add]; exact map_mul (Int.castRingHom ℝ).mapMatrix _ _
  rw [e,Matrix.mul_inv_rev,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (c.unit k),one_mul]

theorem phi_lattice (m : ℕ) (z : Population) : c.phi (castZ (F.matrix^m *ᵥ z)) m = 0 := by
  change red ((Rmat (F.matrix ^ m))⁻¹ *ᵥ _) = _
  rw [← cast_mat,mulVec_mulVec,Matrix.nonsing_inv_mul _ (c.unit m),one_mulVec]
  exact (red_zero _).mpr ⟨z,rfl⟩

abbrev a := c.phi c.d.f

theorem freq (m : ℕ) : c.a m = red ((c.d.β ^ m)⁻¹ • c.d.f) := by
  have e := map_pow (Int.castRingHom ℝ).mapMatrix F.matrix m
  simp only [RingHom.mapMatrix_apply] at e
  have hf : (Rmat F.matrix ^ m) *ᵥ c.d.f = c.d.β ^ m • c.d.f := by
    clear e
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,c.d.eig,smul_smul,pow_succ]
  have hv : Rmat (F.matrix ^ m) *ᵥ ((c.d.β ^ m)⁻¹ • c.d.f) = c.d.f := by
    unfold Rmat; rw [e,mulVec_smul,hf,inv_smul_smul₀ (pow_ne_zero m c.d.bpos.ne')]
  change red ((Rmat (F.matrix ^ m))⁻¹ *ᵥ c.d.f) = _
  conv_lhs => rw [← hv,mulVec_mulVec,Matrix.nonsing_inv_mul _ (c.unit m),one_mulVec]

def K := (AddSubgroup.zmultiples c.a).topologicalClosure
instance : CompactSpace c.K := isCompact_iff_compactSpace.mp
  (AddSubgroup.isClosed_topologicalClosure _).isCompact

def stepK : c.K := ⟨c.a, AddSubgroup.le_topologicalClosure _
  (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_smul ..⟩)⟩

theorem rot_dense : DenseRange fun t : ℕ => t • c.stepK := by
  apply denseRange_zsmul_iff_nsmul.mp
  intro y
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  have hy : y.val ∈ closure (↑(AddSubgroup.zmultiples c.a) : Set (Tower Letter)) := y.property
  rw [AddSubgroup.coe_zmultiples] at hy
  exact hy

theorem down (y : c.K) (m k : ℕ) : act (F.matrix ^ k) (y.val (m+k)) = y.val m := by
  have he : (fun z : c.K => act (F.matrix ^ k) (z.val (m+k))) = fun z => z.val m := by
    apply c.rot_dense.equalizer ((act_con (F.matrix ^ k)).comp ((continuous_apply (m+k)).comp (continuous_subtype_val : Continuous fun z : c.K => z.val)))
      ((continuous_apply m).comp (continuous_subtype_val : Continuous fun z : c.K => z.val))
    funext t
    change act (F.matrix ^ k) (t • c.a (m+k)) = t • c.a m
    rw [map_nsmul, c.lower c.d.f]
  exact congrFun he y

theorem no_torsion (y : c.K) (hy : y.val 0 = 0) {r : ℕ} (hr : 0 < r)
    (h : ∀ m, r • y.val m = 0) : y = 0 := by
  have hf : (Set.univ.pi fun _ : Letter => {u : UnitAddCircle | r • u = 0}).Finite :=
    Set.Finite.pi fun _ => AddCircle.finite_torsion _ hr
  obtain ⟨v,_,hv⟩ := (frequently_exists_finite (l := atTop) hf
    (p := fun v m => y.val m = v)).mp (Frequently.of_forall fun m =>
      ⟨y.val m,fun i _ => congrFun (h m) i,rfl⟩)
  obtain ⟨b,hb⟩ := hv.exists
  apply Subtype.ext
  funext m
  obtain ⟨t,ht,he⟩ := frequently_atTop.mp hv (m+b)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show m ≤ t - b by omega)
  have h0 := c.down y 0 b
  rw [zero_add,hb,hy] at h0
  have hu := c.down y (m+k) b
  rw [show m+k+b=t by omega,he,h0] at hu
  change y.val m = 0
  rw [← c.down y m k,← hu,map_zero]
end Frame
end Prism
