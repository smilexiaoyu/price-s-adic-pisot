import Higher.Base
open Matrix Filter Finset CommonMatrix PaperLib.Pisot.Native
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d]

/-- Signed length in genuine letters after expanding by the matrix T. -/
def wt (T : Mat d) (z : Population) : ℤ := ∑ i, (T *ᵥ z) i

def Cross (T : Mat d) (i j : Letter) (z : Population) : Prop :=
  0 < wt T (step i - z) ∧ 0 < wt T (z + step j)

theorem wt_step (σ : Sadic.Seq d) (s m : ℕ) (i : Letter) :
    wt (mat σ s m) (step i) = ((B σ s m i).length : ℤ) := by
  rw [wt,step,Matrix.mulVec_single_one]
  exact sum_counts _

theorem wt_word (σ : Sadic.Seq d) (s m : ℕ) (u : Word) :
    wt (mat σ s m) (population u) = ((u.flatMap (B σ s m)).length : ℤ) := by
  rw [wt,pop_eq,← sum_counts,counts_flatMap]; rfl

theorem wt_add (T : Mat d) (x y : Population) : wt T (x+y) = wt T x + wt T y := by
  simp [wt,mulVec_add,sum_add_distrib]

theorem wt_sub (T : Mat d) (x y : Population) : wt T (x-y) = wt T x - wt T y := by
  simp [wt,mulVec_sub,sum_sub_distrib]

theorem wt_neg (T : Mat d) (x : Population) : wt T (-x) = -wt T x := by
  simp [wt,mulVec_neg,sum_neg_distrib]

theorem some_pos {T : Mat d} (ht : ∀ i j, 0 ≤ T i j) {z : Population}
    (h : 0 < wt T z) : ∃ a, 0 < z a := by
  by_contra! hneg
  apply h.not_ge
  refine sum_nonpos fun i _ => ?_
  rw [mulVec,dotProduct]
  exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ht i j) (hneg j)

def Straddles (z : Population) : Prop := (∃ i, z i ≤ 0) ∧ (∃ j, 0 ≤ z j)

theorem cross_signs {T : Mat d} (ht : ∀ i j, 0 ≤ T i j) {i j : Letter} {z : Population}
    (h : Cross T i j z) : Straddles z := by
  obtain ⟨a,ha⟩ := some_pos ht h.1
  obtain ⟨b,hb⟩ := some_pos ht h.2
  simp only [Pi.sub_apply,Pi.add_apply,step,Pi.single_apply] at ha hb
  exact ⟨⟨a,by split at ha <;> omega⟩,⟨b,by split at hb <;> omega⟩⟩

theorem hit_signs {τ : Substitution} {i j : Letter} {z : Population}
    (h : Hit τ i j z) : Straddles z := by
  let T := Price.Directive.incidence τ
  apply cross_signs (T := T) (i := i) (j := j) (fun _ _ => Int.natCast_nonneg _)
  obtain ⟨x,y,a,r,t,hx,hy,he⟩ := h
  have e : PaperLib.Pisot.Native.incidence τ = T := by
    ext i j
    exact congrFun (pop_eq _) i
  change population x = PaperLib.Pisot.Native.incidence τ *ᵥ z + population y at he
  rw [e] at he
  have hsum := congrArg (fun v : Population => ∑ k, v k) he
  simp only [Pi.add_apply,Finset.sum_add_distrib,pop_eq,sum_counts] at hsum
  have hs (i : Letter) : wt T (step i) = (τ i).length := by
    rw [wt,step,Matrix.mulVec_single_one]
    exact sum_counts _
  change (x.length : ℤ) = wt T z + (y.length : ℤ) at hsum
  rw [Cross,wt_sub,wt_add,hs,hs,hx,hy]
  simp only [List.length_append,List.length_cons]
  omega

/-- An integer vector within transverse distance < 1 of a positive ray or its
opposite cannot have two components with opposite strict signs. -/
theorem clear_sign {f : Vec d} (hf : normed f) {v : Population}
    (hs : ∀ i, |piVec f v i| < 1) (hp : ∃ i, 0 < v i) : ∀ i, 0 ≤ v i := by
  obtain ⟨j,hj⟩ := hp
  have hh : 0 ≤ ∑ a, (v a : ℝ) := by
    by_contra! hn
    have h1 : (1:ℝ) ≤ v j := by exact_mod_cast (show (1:ℤ) ≤ v j by omega)
    have h2 := (abs_lt.mp (hs j)).2
    unfold piVec at h2
    linarith [mul_nonpos_of_nonpos_of_nonneg hn.le (hf.1 j)]
  intro i
  have hi := (abs_lt.mp (hs i)).1
  unfold piVec at hi
  have : (-1:ℝ) < v i := by linarith [mul_nonneg hh (hf.1 i)]
  have : (-1:ℤ) < v i := by exact_mod_cast this
  omega

theorem transfer {U V : Mat d} (hu : ∀ i j, 0 ≤ U i j) {f : Vec d} (hf : normed f)
    {ℓ : Letter → ℝ} {β : ℝ} (hl : ∀ i, 0 < ℓ i) (hb : 0 < β)
    (he : ∀ v : Population, physicalHeight ℓ (V *ᵥ v) = β * physicalHeight ℓ v)
    {v : Population} (hs : ∀ i, |piVec f (V *ᵥ v) i| < 1)
    (h : 0 < wt (U * V) v) : 0 < physicalHeight ℓ v := by
  have h' : 0 < wt U (V *ᵥ v) := by simpa only [wt,mulVec_mulVec] using h
  have hp := some_pos hu h'
  have hn := clear_sign hf hs hp
  apply pos_of_mul_pos_right _ hb.le
  rw [← he,physicalHeight_eq_int_dot,dotProduct]
  obtain ⟨i,hi⟩ := hp
  exact sum_pos' (fun j _ => mul_nonneg (hl j).le (by exact_mod_cast hn j))
    ⟨i,mem_univ _,mul_pos (hl i) (by exact_mod_cast hi)⟩

theorem overlap_of_ends {ℓ : Letter → ℝ} (hl : ∀ i, 0 < ℓ i)
    {i j : Letter} {z : Population} (hx : 0 < physicalHeight ℓ (step i-z))
    (hy : 0 < physicalHeight ℓ (z+step j)) : PositiveParentOverlap ℓ i j z := by
  rw [map_sub,physicalHeight_step] at hx
  rw [map_add,physicalHeight_step] at hy
  refine ⟨max 0 (physicalHeight ℓ z),min (ℓ i) (physicalHeight ℓ z+ℓ j),
    max_lt (lt_min (hl i) hy) (lt_min (by linarith) (by linarith [hl j])),
    le_max_left ..,min_le_left ..,le_max_right ..,min_le_right ..⟩

end Sadic

