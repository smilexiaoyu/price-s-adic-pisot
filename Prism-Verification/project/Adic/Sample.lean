import Adic.Phase
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

private theorem near_round_explicit (v : Letter → ℝ) (P : (Letter → ℝ) → Prop)
    (h : ∀ᶠ e in 𝓝 (0 : Letter → ℝ), P e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ‖k • red v‖ < δ →
      ∃ z : Population, P ((fun i => (z i : ℝ)) - (k : ℝ) • v) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,fun k hk => ⟨fun i => round ((k : ℝ) * v i),hs ?_⟩⟩
  rw [Metric.mem_ball,dist_zero_right]
  apply (pi_norm_lt_iff hδ).mpr
  intro i
  have hi : ‖k • (v i : UnitAddCircle)‖ < δ := (pi_norm_lt_iff hδ).mp hk i
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] at hi
  simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_sub_comm] using hi

theorem local_return (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ‖k • c.a m‖ < δ → c.d.Return m k := by
  let d := c.d
  let T := (F.matrix ^ m).map (Int.castRingHom ℝ)
  let v := (d.β ^ m)⁻¹ • d.f
  have hv : T *ᵥ v = d.f := by
    have e := map_pow (Int.castRingHom ℝ).mapMatrix F.matrix m
    simp only [RingHom.mapMatrix_apply] at e
    have hf : (F.matrix.map (Int.castRingHom ℝ) ^ m) *ᵥ d.f = d.β ^ m • d.f := by
      clear e
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,d.eig,smul_smul,pow_succ]
    unfold T v
    rw [e,mulVec_smul,hf,inv_smul_smul₀ (pow_ne_zero m d.bpos.ne')]
  let P (e : Letter → ℝ) := |∑ i, (T *ᵥ e) i| < 1 ∧
    (∀ i, |e i - (∑ j, e j) * d.f i| < 1) ∧ |d.ℓ ⬝ᵥ (T *ᵥ e)| < 1
  have hp : ∀ᶠ e in 𝓝 (0 : Letter → ℝ), P e := by
    have ct : Continuous (fun e => T *ᵥ e) := T.toLin'.continuous_of_finiteDimensional
    have ca : Continuous (fun e => |∑ i, (T *ᵥ e) i|) :=
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp ct)).abs
    have cb (i : Letter) : Continuous (fun e : Letter → ℝ => |e i - (∑ j, e j) * d.f i|) := by
      fun_prop
    have cc : Continuous (fun e => |d.ℓ ⬝ᵥ (T *ᵥ e)|) :=
      (continuous_finsetSum _ (fun i _ => continuous_const.mul ((continuous_apply i).comp ct))).abs
    exact (ca.continuousAt.eventually_lt continuousAt_const (by simp)).and
      ((eventually_all.mpr fun i => (cb i).continuousAt.eventually_lt continuousAt_const (by simp)).and
        (cc.continuousAt.eventually_lt continuousAt_const (by simp)))
  obtain ⟨δ,hδ,hk⟩ := near_round_explicit v P hp
  rw [c.freq]
  refine ⟨δ,hδ,fun k h => ?_⟩
  obtain ⟨z,ha,hb,hc⟩ := hk k h
  have he : T *ᵥ ((fun i => (z i : ℝ)) - (k : ℝ) • v) =
      (fun i => ((F.matrix ^ m *ᵥ z) i : ℝ)) - (k : ℝ) • d.f := by
    rw [mulVec_sub,mulVec_smul,hv]
    congr 1
    ext i
    simp [T,mulVec,dotProduct]
  rw [he] at ha hc
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
    d.norm,mul_one,← Int.cast_sum] at ha
  refine ⟨z,?_,fun i => ?_,?_⟩
  · have hz : |(∑ i, (F.matrix ^ m *ᵥ z) i) - (k : ℤ)| < 1 := by exact_mod_cast ha
    have := abs_lt.mp hz
    omega
  · have hh := hb i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v,sum_sub_distrib,← mul_sum,d.norm,mul_one] at hh
    unfold piVec
    convert hh.le using 2
    ring
  · rw [dotProduct_sub,dotProduct_smul,smul_eq_mul] at hc
    rw [Nonunit.Model.H,physicalHeight_eq_int_dot]
    exact hc.le


theorem sample (m R : ℕ) (y : c.K) :
    ∃ S : Set ℕ, (∀ x, c.phase x = y → ∃ t ∈ S, c.seg R (c.orb t) = c.seg R x) ∧
      ∀ s ∈ S, ∀ k : ℕ, s+k ∈ S → c.d.Return m k := by
  obtain ⟨δ,hδ,h⟩ := c.local_return m
  let U := Metric.ball (y.val m) (δ/2)
  refine ⟨{t | t • c.a m ∈ U},fun x hx => ?_,fun s hs k hk => h k ?_⟩
  · let V := c.seg R ⁻¹' {c.seg R x} ∩ (fun x => (c.phase x).val m) ⁻¹' U
    have ho : IsOpen V := ((isOpen_discrete _).preimage (c.seg_con R)).inter
      (Metric.isOpen_ball.preimage ((continuous_apply m).comp (continuous_subtype_val.comp c.con)))
    have hv : x ∈ V := ⟨rfl,by change (c.phase x).val m ∈ U; rw [hx]; exact Metric.mem_ball_self (half_pos hδ)⟩
    obtain ⟨_,⟨he,hu⟩,t,rfl⟩ := (mem_closure_iff.mp (c.dense x)) V ho hv
    change (c.phase (c.orb t)).val m ∈ U at hu
    rw [c.phase_orb] at hu
    exact ⟨t,hu,he⟩
  · have hd := dist_triangle_right ((s+k) • c.a m) (s • c.a m) (y.val m)
    rw [dist_eq_norm,add_smul,add_sub_cancel_left] at hd
    have e1 := Metric.mem_ball.mp (show s • c.a m ∈ U from hs)
    have e2 := Metric.mem_ball.mp (show (s+k) • c.a m ∈ U from hk)
    rw [add_smul] at e2
    exact hd.trans_lt (by linarith)

private theorem extract {U V : List Letter} {k C R : ℕ} (hR : 0 < R)
    (hu : V <:+: U) (hlen : k+C*R ≤ V.length)
    (hsub : ∀ b, b+k+C*R ≤ U.length → ∃ (a x y r s : List Letter),
      U = x ++ (a ++ r) ∧ U = y ++ (a ++ s) ∧ y.length = x.length + k ∧
      b ≤ x.length ∧ x.length+a.length ≤ b+C*R ∧ 2*R ≤ a.length) :
    ∃ j < C, ∀ t < R, V[j*R+t]? = V[j*R+t+k]? := by
  obtain ⟨b,hb,he⟩ := List.infix_iff_getElem?.mp hu
  obtain ⟨a,x,y,r,s,hx,hy,hl,h1,h2,h3⟩ := hsub b (by omega)
  let j := (x.length-b)/R+1
  have hj : x.length < j*R+b := by
    unfold j; rw [Nat.mul_comm]; have := Nat.lt_mul_div_succ (x.length-b) hR; omega
  have hj' : j*R+b ≤ x.length+R := by
    unfold j; rw [Nat.succ_mul]; have := Nat.div_mul_le_self (x.length-b) R; omega
  refine ⟨j,lt_of_mul_lt_mul_right (by omega : j*R < C*R) (Nat.zero_le _),fun t ht => ?_⟩
  have hi : j*R+t < V.length := by omega
  have hi' : j*R+t+k < V.length := by omega
  have hx' := he _ hi
  have hy' := he _ hi'
  rw [hx,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)] at hx'
  rw [hy,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),
    show j*R+t+k+b-y.length = j*R+t+b-x.length by omega] at hy'
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',← hx',← hy']


theorem matching [Nat.AtLeastTwo AlphabetSize.card] :
    ∃ C : ℕ, 1 < C ∧ ∀ R : ℕ, 0 < R → ∃ m, ∀ k, c.d.Return m k →
      ∀ u ∈ language (F.directive c.w) 0, k + C * R ≤ u.length →
        ∃ j < C, ∀ t < R, u[j*R+t]? = u[j*R+t+k]? := by
  let : Nonempty I := ⟨c.w 0⟩
  let d := c.d
  let w := c.w
  obtain ⟨N,hN⟩ := d.uniform
  obtain ⟨C,hC,hs⟩ := d.scales N
  refine ⟨C,hC,fun R hR => ?_⟩
  obtain ⟨l,hlo,hhi⟩ := hs R hR
  obtain ⟨p,hp,hw⟩ := hN w l
  refine ⟨l+p,?_⟩
  intro k hk u hu hl
  change u ∈ language (F.directive w) 0 at hu
  obtain ⟨a⟩ := d.ok.alphabet
  obtain ⟨m,hm,hm'⟩ := ((d.ok.occurs w 0 hu).and (eventually_ge_atTop (l+p))).exists
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm'
  have hi := hm a
  rw [block_append,zero_add] at hi
  apply extract hR hi hl
  intro b hb
  obtain ⟨i,x,y,t,s,he,hf,hg,hx,hv⟩ :=
    d.placement w l p hw (u := B F w (l+p) r a) ⟨r,a,List.infix_rfl⟩ hk b (C*R) (hhi p hp) hb
  exact ⟨_,x,y,t,s,he,hf,hg,hx,hv,hlo w i⟩


end Frame
end Prism
