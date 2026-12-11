import Nonunit.Perron
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Nonunit

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

open Price.Directive
namespace Model
variable (d : Model F)

def ρ := d.ℓ ⬝ᵥ d.f
def L := ∑ i, d.ℓ i

theorem Lpos : 0 < d.L := sum_pos (fun i _ => d.pos i) univ_nonempty
theorem upper (i : Letter) : d.ℓ i ≤ d.L :=
  single_le_sum (fun j _ => (d.pos j).le) (mem_univ i)

theorem proj_bound {w : ℕ → I} {s : ℕ} {u : Word}
    (hu : u ∈ language (F.directive w) s) (i : Letter) :
    |piVec d.f (population u) i| ≤ d.D := by
  rw [pop_eq,piVec_counts]
  exact d.disc w s u hu i

theorem dot_bound (v : Letter → ℝ) {r : ℝ} (hv : ∀ i, |v i| ≤ r) :
    |d.ℓ ⬝ᵥ v| ≤ d.L * r := by
  rw [L, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_pos (d.pos i)]
    exact mul_le_mul_of_nonneg_left (hv i) (d.pos i).le)

theorem proj_dot (z : Population) :
    d.ℓ ⬝ᵥ piVec d.f z = d.H z - (∑ i, (z i : ℝ)) * d.ρ := by
  change d.ℓ ⬝ᵥ ((fun i => (z i : ℝ)) - (∑ i, (z i : ℝ)) • d.f) = _
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,H,physicalHeight_eq_int_dot,ρ]

theorem error {w : ℕ → I} {s : ℕ} {u : Word}
    (hu : u ∈ language (F.directive w) s) :
    |d.H (population u) - u.length * d.ρ| ≤ d.L * d.D := by
  have e := d.dot_bound _ (d.proj_bound hu)
  rw [d.proj_dot, ← Int.cast_sum, pop_eq, sum_counts, Int.cast_natCast, ← pop_eq] at e
  exact e

theorem rho_pos [Nonempty I] : 0 < d.ρ := by
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨i⟩ := d.ok.alphabet
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt d.hb).eventually (eventually_gt_atTop (d.L * d.D / d.ℓ i))).exists
  let w : ℕ → I := fun _ => a
  have e := (abs_le.mp (d.error (w := w) (s := 0) (u := B F w 0 m i)
    ⟨m,i,List.infix_rfl⟩)).2
  rw [d.size] at e
  by_contra! hn
  linarith [(div_lt_iff₀ (d.pos i)).mp hm,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (B F w 0 m i).length) hn]

def Pool := {z : Population | |d.H z| ≤ d.L ∧ ∀ i, |piVec d.f z i| ≤ 1 + d.D + d.D}

theorem finite_pool [Nonempty I] : d.Pool.Finite := by
  let R := 1 + d.D + d.D
  let K := (d.L + d.L * R) / d.ρ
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

theorem proj_tendsto (z : Population) (i : Letter) :
    Tendsto (fun m => piVec d.f (F.matrix ^ m *ᵥ z) i) atTop (𝓝 0) := by
  have hh (j : Letter) : Tendsto (fun m => columnError F.matrix d.f m i j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using (d.sums i j).tendsto_atTop_zero
  have h := tendsto_finsetSum univ fun j _ => (hh j).mul_const (z j : ℝ)
  simp only [zero_mul,sum_const_zero] at h
  refine h.congr (fun m => ?_)
  simp only [piVec,mulVec,dotProduct,Int.cast_sum,Int.cast_mul,columnError,sub_mul,
    sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun k j => ((F.matrix ^ m) k j : ℝ) * (z j : ℝ)),
    sum_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]; ring

theorem control [Nonempty I] :
    ∃ k : ℕ, 0 < k ∧ ∀ m ≥ k, ∀ z ∈ d.Pool, ∀ i, |piVec d.f (F.matrix ^ m *ᵥ z) i| ≤ 1 := by
  have he : ∀ᶠ m in atTop, ∀ z ∈ d.Pool, ∀ i, |piVec d.f (F.matrix ^ m *ᵥ z) i| ≤ 1 :=
    (eventually_all_finite d.finite_pool).mpr fun z _ => eventually_all.mpr fun i =>
      (d.proj_tendsto z i).abs.eventually_le_const (by simp)
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  exact ⟨k+1,by omega,fun m hm => hk m (by omega)⟩

theorem pool_child {w : ℕ → I} {s : ℕ} {x y : Word} (hx : x ∈ language (F.directive w) s)
    (hy : y ∈ language (F.directive w) s) {z : Population} (hz : ∀ i, |piVec d.f z i| ≤ 1)
    {a b : Letter} (ho : PositiveParentOverlap d.ℓ a b (z + population y - population x)) :
    z + population y - population x ∈ d.Pool := by
  obtain ⟨r,t,hr,h0,ht,h1,h2⟩ := ho
  refine ⟨abs_le.mpr ⟨?_,?_⟩,fun i => ?_⟩
  · unfold H; linarith [d.upper b]
  · unfold H; linarith [d.upper a]
  · rw [piVec_sub,piVec_add,Pi.sub_apply,Pi.add_apply]
    exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add (hz i) (d.proj_bound hy i))) (d.proj_bound hx i))

end Model
end Nonunit
