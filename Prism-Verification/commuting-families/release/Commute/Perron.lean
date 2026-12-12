import Nonunit.Pool

/-! Commutation transports the Perron data. Normalized matrix powers converge
to the rank-one projection. Its range and kernel are preserved by every matrix
in the commutant, and positivity identifies the expanding eigenvalue. -/

open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Twin

variable {n : ℕ} [AlphabetSize n] {F G : Family Letter Unit}

private theorem scaled_column (d : Nonunit.Model F) (i j : Letter) :
    Tendsto (fun m : ℕ => (d.β ^ m)⁻¹ * d.ρ * ((F.matrix ^ m) i j : ℝ))
      atTop (𝓝 (d.ℓ j * d.f i)) := by
  have h (k : Letter) := d.proj_tendsto (step j) k
  have hg := tendsto_finsetSum univ fun k _ => (h k).const_mul (d.ℓ k)
  simp only [mul_zero, sum_const_zero] at hg
  have hx : Tendsto (fun m : ℕ => (d.β ^ m)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt d.hb).inv_tendsto_atTop
  have ht := (hx.mul (((h i).mul_const d.ρ).sub (hg.mul_const (d.f i)))).add_const
    (d.ℓ j * d.f i)
  simp only [zero_mul, sub_zero, zero_add] at ht
  refine ht.congr fun m => ?_
  have he := d.proj_dot (F.matrix ^ m *ᵥ step j)
  rw [d.scale,show d.H (step j) = d.ℓ j from physicalHeight_step _ _] at he
  rw [show ∑ k, d.ℓ k * Price.Directive.piVec d.f (F.matrix ^ m *ᵥ step j) k =
    _ from he]
  unfold Price.Directive.piVec step
  rw [mulVec_single_one]
  change (d.β ^ m)⁻¹ * ((((F.matrix ^ m) i j : ℝ) - _) * _ - _) + _ = _
  have hb : d.β ^ m ≠ 0 := (pow_pos d.bpos _).ne'
  field_simp
  ring

theorem scaled_limit (d : Nonunit.Model F) (x : Letter → ℝ) :
    Tendsto (fun m : ℕ => ((d.β ^ m)⁻¹ * d.ρ) •
      ((F.matrix.map (Int.castRingHom ℝ)) ^ m *ᵥ x))
      atTop (𝓝 ((d.ℓ ⬝ᵥ x) • d.f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ht := tendsto_finsetSum univ fun j _ => (scaled_column d i j).mul_const (x j)
  have he : (∑ j, d.ℓ j * d.f i * x j) = ((d.ℓ ⬝ᵥ x) • d.f) i := by
    rw [Pi.smul_apply,smul_eq_mul,dotProduct,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [he] at ht
  refine ht.congr fun m => ?_
  rw [Pi.smul_apply,smul_eq_mul,← Matrix.map_pow,mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

theorem freq_nonneg (d : Nonunit.Model F) (i : Letter) : 0 ≤ d.f i := by
  refine nonneg_of_mul_nonneg_right ?_ (d.pos i)
  apply ge_of_tendsto (scaled_column d i i)
  filter_upwards with m
  have h : 0 ≤ (F.matrix ^ m) i i := by
    rw [← F.mat_eq_pow (fun _ => ()) 0 m]
    exact Price.Directive.mat_nonneg _ _ _ _ _
  exact mul_nonneg (mul_nonneg (inv_pos.mpr (pow_pos d.bpos _)).le d.rho_pos.le)
    (by exact_mod_cast h)

private theorem some_freq (d : Nonunit.Model F) : ∃ i, 0 < d.f i := by
  by_contra! h
  have hn := sum_nonpos (s := univ) fun i _ => h i
  rw [d.norm] at hn
  exact one_pos.not_ge hn

private theorem power_eig (d : Nonunit.Model F) (p : ℕ) :
    (F.matrix.map (Int.castRingHom ℝ) ^ p) *ᵥ d.f = d.β ^ p • d.f := by
  induction p with
  | zero => simp
  | succ m ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,d.eig,smul_smul,pow_succ]

theorem freq_pos (d : Nonunit.Model F) (i : Letter) : 0 < d.f i := by
  obtain ⟨p,_,hp⟩ := d.ok.primitive
  obtain ⟨j,hj⟩ := some_freq d
  have he := congrFun (power_eig d p) i
  rw [← Matrix.map_pow,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at he
  refine pos_of_mul_pos_right ?_ (pow_pos d.bpos p).le
  rw [← he]
  have pos (k : Letter) : 0 < ((F.matrix ^ p).map (Int.castRingHom ℝ)) i k := by
    change 0 < ((F.matrix ^ p) i k : ℝ)
    exact_mod_cast hp i k
  exact sum_pos' (fun k _ => mul_nonneg (pos k).le (freq_nonneg d k))
    ⟨j,mem_univ _,mul_pos (pos j) hj⟩

theorem intertwine (d : Nonunit.Model F) (hc : Commute F.matrix G.matrix)
    (x : Letter → ℝ) :
    (d.ℓ ⬝ᵥ (G.matrix.map (Int.castRingHom ℝ) *ᵥ x)) • d.f =
      (d.ℓ ⬝ᵥ x) • (G.matrix.map (Int.castRingHom ℝ) *ᵥ d.f) := by
  let A := F.matrix.map (Int.castRingHom ℝ)
  let B := G.matrix.map (Int.castRingHom ℝ)
  have h : Commute A B := hc.map (Int.castRingHom ℝ).mapMatrix
  have ct : Continuous (fun v => B *ᵥ v) := B.toLin'.continuous_of_finiteDimensional
  have hb := (ct.tendsto _).comp (scaled_limit d x)
  rw [mulVec_smul] at hb
  refine tendsto_nhds_unique_of_eventuallyEq (scaled_limit d (B *ᵥ x)) hb ?_
  filter_upwards with m
  change _ • (A ^ m *ᵥ B *ᵥ x) = B *ᵥ (_ • (A ^ m *ᵥ x))
  rw [mulVec_smul,mulVec_mulVec,mulVec_mulVec,(h.pow_left m).eq]

theorem shared_eig (d : Nonunit.Model F) (e : Nonunit.Model G)
    (hc : Commute F.matrix G.matrix) :
    G.matrix.map (Int.castRingHom ℝ) *ᵥ d.f = e.β • d.f := by
  have ht := intertwine d hc e.f
  rw [e.eig,dotProduct_smul,smul_eq_mul,mul_comm,← smul_smul] at ht
  have hpos : 0 < d.ℓ ⬝ᵥ e.f :=
    sum_pos (fun j _ => mul_pos (d.pos j) (freq_pos e j)) univ_nonempty
  funext i
  exact mul_left_cancel₀ hpos.ne' (congrFun ht.symm i)

theorem same_freq (d : Nonunit.Model F) (e : Nonunit.Model G)
    (hc : Commute F.matrix G.matrix) : e.f = d.f := by
  have hpow (m : ℕ) : (G.matrix.map (Int.castRingHom ℝ) ^ m) *ᵥ d.f = e.β ^ m • d.f := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,shared_eig d e hc,smul_smul,pow_succ]
  have he : (e.ℓ ⬝ᵥ d.f) • e.f = e.ρ • d.f := by
    refine tendsto_nhds_unique_of_eventuallyEq (scaled_limit e d.f) tendsto_const_nhds ?_
    filter_upwards with m
    rw [hpow,smul_smul,mul_comm _ e.ρ,mul_assoc,inv_mul_cancel₀ (pow_pos e.bpos m).ne',mul_one]
  have ht := congrArg (fun v : Letter → ℝ => ∑ i, v i) he
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,e.norm,d.norm,mul_one] at ht
  rw [ht] at he
  funext i
  exact mul_left_cancel₀ e.rho_pos.ne' (congrFun he i)

theorem shared_push (d : Nonunit.Model F) (e : Nonunit.Model G)
    (hc : Commute F.matrix G.matrix) (z : Population) :
    d.H (G.matrix *ᵥ z) = e.β * d.H z := by
  let x := fun i => (z i : ℝ)
  have h := intertwine d hc x
  rw [shared_eig d e hc,smul_smul,mul_comm _ e.β] at h
  have hx : G.matrix.map (Int.castRingHom ℝ) *ᵥ x = fun i => ((G.matrix *ᵥ z) i : ℝ) := by
    ext i
    simp [x,mulVec,dotProduct]
  rw [hx] at h
  obtain ⟨i,hi⟩ := some_freq d
  rw [Nonunit.Model.H,physicalHeight_eq_int_dot,physicalHeight_eq_int_dot]
  exact mul_right_cancel₀ hi.ne' (congrFun h i)

theorem sums_right (d : Nonunit.Model F) (e : Nonunit.Model G)
    (hc : Commute F.matrix G.matrix) :
    ∀ i j, Summable (fun m => |columnError G.matrix d.f m i j|) := by
  rw [← same_freq d e hc]
  exact e.sums

end Twin
