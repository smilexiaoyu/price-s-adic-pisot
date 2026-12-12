import Moving.Balance
import Moving.Signs
open Matrix Filter Finset CommonMatrix
open PaperLib.Pisot.Native hiding block incidence
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Drift

variable {σ : Drift.Seq} {q : ℝ} {K : ℕ} {f : ℕ → Vec}

theorem Bounds.ratios (d : Bounds σ K q) (t : Track σ f) (s : ℕ) (i j : A) :
    f s i ≤ (K:ℝ) * f s j := by
  obtain ⟨r,hr,he⟩ := t.link s
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [mul_left_comm r,← show _ = r * f s j from congrFun he j,
    ← show _ = r * f s i from congrFun he i]
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ((t.norm _).1 k)
  have h1 : Price.Directive.incidence (σ s) i k ≤ (K:ℤ) :=
    (show (((σ s k).count i : ℕ) : ℤ) ≤ K by
      exact_mod_cast (List.count_le_length (l := σ s k) (a := i)).trans (d.cap s k))
  have h2 : (1:ℤ) ≤ Price.Directive.incidence (σ s) j k := d.pos s j k
  have h3 : (K:ℤ) ≤ (K:ℤ)*Price.Directive.incidence (σ s) j k :=
    le_mul_of_one_le_right (by omega) h2
  exact_mod_cast h1.trans h3

def radius (K : ℕ) (q : ℝ) : ℝ := (1 + D K q + D K q) * (1 + K)
def pool (K : ℕ) (q : ℝ) := {z : Population | ∀ i, |(z i : ℝ)| ≤ radius K q}

theorem finite_pool (K : ℕ) (q : ℝ) : (pool K q).Finite := by
  obtain ⟨N,hN⟩ := exists_int_ge (radius K q)
  let box := Set.univ.pi (fun _ : Letter => Set.Icc (-N) N)
  refine (show box.Finite from Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro z hz i _
  exact abs_le.mp (by exact_mod_cast (hz i).trans hN : |z i| ≤ N)

theorem box {g : Vec} (hg : normed g) (hr : ∀ i j, g i ≤ (K:ℝ)*g j)
    {z : Population} (hs : Straddles z)
    (hp : ∀ i, |piVec g z i| ≤ 1 + D K q + D K q) : z ∈ pool K q := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hs
  have ha' : (z a : ℝ) ≤ 0 := by exact_mod_cast ha
  have hb' : 0 ≤ (z b : ℝ) := by exact_mod_cast hb
  let S := ∑ i, (z i : ℝ)
  let R := 1 + D K q + D K q
  have he (i) : |(z i : ℝ) - S*g i| ≤ R := hp i
  intro i
  have hl : |S*g i| ≤ (K:ℝ)*R := by
    rcases le_total 0 S with h|h
    · rw [abs_of_nonneg (mul_nonneg h (hg.1 i))]
      exact (mul_le_mul_of_nonneg_left (hr i a) h).trans (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (he a)).1]) (by positivity))
    · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (hg.1 i)),← neg_mul]
      exact (mul_le_mul_of_nonneg_left (hr i b) (neg_nonneg.mpr h)).trans (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (he b)).2]) (by positivity))
  change |(z i : ℝ)| ≤ R*(1+K)
  rw [show (z i : ℝ) = (z i : ℝ) - S*g i + S*g i by ring]
  exact (abs_add_le ..).trans ((add_le_add (he i) hl).trans_eq (by ring))

theorem child (d : Bounds σ K q) (t : Track σ f) {s : ℕ} {x y : Word}
    (hx : x ∈ language σ s) (hy : y ∈ language σ s)
    {z : Population} (hz : ∀ i, |piVec (f s) z i| ≤ 1)
    (hs : Straddles (z + population y - population x)) :
    z + population y - population x ∈ pool K q := by
  have hp {u : Word} (hu : u ∈ language σ s) (i : Letter) :
      |piVec (f s) (population u) i| ≤ D K q := by
    rw [pop_eq,piVec_counts]; exact discrepancy d t s u hu i
  apply box (t.norm s) (d.ratios t s) hs
  intro i
  rw [piVec_sub,piVec_add,Pi.sub_apply,Pi.add_apply]
  exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (hz i) (hp hy i))) (hp hx i))

theorem start_bound {g : Vec} (hg : normed g) {z : Population}
    (hz : z ∈ pool K q) (i : Letter) : |piVec g z i| ≤ 3*radius K q := by
  rw [piVec]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (hg.1 i)]
  have hs : |∑ a, (z a : ℝ)| ≤ 2*radius K q := by
    rw [Fin.sum_univ_two,two_mul]
    exact (abs_add_le ..).trans (add_le_add (hz 0) (hz 1))
  exact (add_le_add (hz i) ((mul_le_of_le_one_right (abs_nonneg _) (hg.le_one i)).trans hs)).trans_eq
    (by ring)

/-- Control the displacement and both endpoints before using a periodic length. -/
def Short (σ : Drift.Seq) (f : ℕ → Vec) (s m : ℕ) (z : Population) :=
  ∀ i, |piVec (f s) (mat σ s m *ᵥ z) i| < 1

theorem control (K : ℕ) (q : ℝ) (hq : 0 ≤ q) (h1 : q < 1) :
    ∃ k : ℕ, 0 < k ∧ ∀ m ≥ k, ∀ {σ : Drift.Seq} {f : ℕ → Vec},
      Bounds σ K q → Track σ f → ∀ s, ∀ z ∈ pool K q,
        Short σ f s m z ∧ ∀ i, Short σ f s m (step i - z) ∧ Short σ f s m (z + step i) := by
  let R := 1+3*radius K q
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1).mul_const R
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (ht.eventually_lt_const (show 0*R < 1 by simp))
  refine ⟨k+1,by omega,?_⟩
  intro m hm σ f d t s z hz
  have aux (v : Population) (hv : ∀ i, |piVec (f (s+m)) v i| ≤ R) :
      Short σ f s m v := fun i =>
    lt_of_le_of_lt ((decay hq d.ratio f t.norm t.link v i).trans
      (mul_le_mul_of_nonneg_left (hv i) (pow_nonneg hq _))) (hk m (by omega))
  have ha := start_bound (t.norm (s+m)) hz
  refine ⟨aux z (fun i => (ha i).trans (by unfold R; linarith)),fun j => ⟨aux _ ?_,aux _ ?_⟩⟩
  · intro i
    rw [piVec_sub,Pi.sub_apply]
    exact (abs_sub ..).trans (add_le_add (pi_step (t.norm _) i j) (ha i))
  · intro i
    rw [piVec_add,Pi.add_apply]
    exact (abs_add_le ..).trans ((add_le_add (ha i) (pi_step (t.norm _) i j)).trans_eq (add_comm ..))

end Drift
