import Nonunit.Gaps
open Filter Finset Function Set
open scoped Topology
noncomputable section
namespace Nonunit

variable {X A J : Type*} {T : X → X} [DecidableEq A]

def bad (T : X → X) (f : X → A) (k : ℕ) (x : X) : ℝ :=
  if f x = f (T^[k] x) then 0 else 1

def Chunks (T : X → X) (f : X → J → A) : Prop :=
  ∃ C : ℕ, 1 < C ∧ ∀ R : ℕ, 0 < R → Near fun k => ∀ (x : X) (a : J),
    ∃ j < C, ∀ t < R, f (T^[j*R+t] x) a = f (T^[j*R+t+k] x) a

def Sparse (T : X → X) (f : X → J → A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 0 < R ∧ Near fun k => ∀ (x : X) (a : J),
    (∑ t ∈ range R, bad T (fun y => f y a) k (T^[t] x)) ≤ R * ε

theorem blocks (u : ℕ → ℝ) (C R : ℕ) :
    ∑ t ∈ range (C*R), u t = ∑ j ∈ range C, ∑ t ∈ range R, u (j*R+t) := by
  induction C with
  | zero => simp
  | succ C ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem Chunks.sparse {f : X → J → A} (h : Chunks T f) : Sparse T f := by
  obtain ⟨C,hC,h⟩ := h
  have hc : (1:ℝ) < C := by exact_mod_cast hC
  let q := ((C:ℝ)-1)/C
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hl : q < 1 := (div_lt_one (by linarith : (0:ℝ) < C)).mpr (by linarith)
  have step (m : ℕ) : ∃ R : ℕ, 0 < R ∧ Near fun k => ∀ (x : X) (a : J),
      (∑ t ∈ range R, bad T (fun y => f y a) k (T^[t] x)) ≤ R * q ^ m := by
    induction m with
    | zero =>
      refine ⟨1,one_pos,∅,1,one_pos,fun k _ x a => ?_⟩
      by_cases he : f x a = f (T^[k] x) a <;> simp [bad,he]
    | succ m ih =>
      obtain ⟨R,hR,hr⟩ := ih
      refine ⟨C*R,Nat.mul_pos (by omega) hR, (hr.and (h R hR)).mono ?_⟩
      rintro k ⟨hk,he⟩ x a
      obtain ⟨j,hj,hj'⟩ := he x a
      let g t := bad T (fun y => f y a) k (T^[t] x)
      let U i := ∑ t ∈ range R, g (i*R+t)
      have hz : U j = 0 := by
        apply sum_eq_zero
        intro t ht
        have ha := hj' t (mem_range.mp ht)
        rw [Nat.add_comm (j*R+t) k,iterate_add_apply T k] at ha
        exact ite_eq_left ha
      have hu (i : ℕ) : U i ≤ R*q^m := by
        unfold U g
        simp only [Nat.add_comm (i*R),iterate_add_apply]
        exact hk _ _
      rw [blocks]
      change ∑ i ∈ range C, U i ≤ _
      rw [← sum_erase_add _ _ (mem_range.mpr hj),hz,add_zero]
      refine (sum_le_card_nsmul _ U _ (fun i _ => hu i)).trans ?_
      rw [card_erase_of_mem (mem_range.mpr hj),card_range,nsmul_eq_mul,
        Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,pow_succ]
      unfold q
      have hc0 : (0:ℝ) < C := by linarith
      apply le_of_eq
      field_simp
  intro ε hε
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hl).eventually_le_const hε).exists
  obtain ⟨R,hR,hr⟩ := step m
  exact ⟨R,hR,hr.mono fun _ h _ _ => (h _ _).trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))⟩

variable [TopologicalSpace X]

def Mean (T : X → X) : Prop :=
  ∀ g : C(X × X, ℝ), (∀ x, g (x,x) = 0) → ∀ ε : ℝ, 0 < ε →
    ∃ R : ℕ, 0 < R ∧ Near fun k => ∀ x,
      (∑ t ∈ range R, g (T^[t] x, T^[k] (T^[t] x))) ≤ R * ε

variable [CompactSpace X] [TopologicalSpace A] [DiscreteTopology A]

theorem Sparse.mean {f : X → J → A} (h : Sparse T f) (hc : ∀ i, Continuous fun x => f x i)
    (hi : Injective f) : Mean T := by
  classical
  intro g hg ε hε
  let U (i : J) := {p : X × X | f p.1 i ≠ f p.2 i}
  have hu (i : J) : IsOpen (U i) :=
    (isClosed_eq ((hc i).comp continuous_fst) ((hc i).comp continuous_snd)).isOpen_compl
  have hcpt := (isClosed_le (continuous_const (y := ε/2)) g.continuous).isCompact
  obtain ⟨S,hS⟩ := hcpt.elim_finite_subcover U hu (by
    rintro ⟨x,y⟩ hxy
    by_contra hn
    have he : x = y := hi (funext fun i => by
      by_contra hne
      exact hn (mem_iUnion.mpr ⟨i,hne⟩))
    subst y
    have := show ε/2 ≤ g (x,x) from hxy
    rw [hg] at this; linarith)
  let M := ‖g‖
  have hM : 0 ≤ M := norm_nonneg _
  let δ := ε/2 / ((S.card:ℝ)*M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R,hR,hr⟩ := h δ hδ
  refine ⟨R,hR,hr.mono fun k hk x => ?_⟩
  have bound (y : X) : g (y,T^[k] y) ≤ ε/2 +
      ∑ i ∈ S, M * bad T (fun z => f z i) k y := by
    have nn (i : J) (_ : i ∈ S) : 0 ≤ M * bad T (fun z => f z i) k y := by
      apply mul_nonneg hM; unfold bad; split <;> norm_num
    by_cases he : ε/2 ≤ g (y,T^[k] y)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hS (show (y,T^[k] y) ∈ _ from he))
      obtain ⟨hm,hn⟩ := mem_iUnion.mp hi
      have hle := single_le_sum nn hm
      have hb : bad T (fun z => f z i) k y = 1 := ite_eq_right hn
      rw [hb,mul_one] at hle
      have hh : g (y,T^[k] y) ≤ M :=
        (le_abs_self _).trans (g.norm_coe_le_norm _)
      linarith
    · linarith [sum_nonneg nn]
  apply (sum_le_sum (s := range R) fun t _ => bound (T^[t] x)).trans
  rw [sum_add_distrib,sum_comm (s := range R) (t := S),sum_const,card_range,nsmul_eq_mul]
  have hb : (∑ i ∈ S, ∑ t ∈ range R, M * bad T (fun z => f z i) k (T^[t] x)) ≤
      S.card * (M * (R * δ)) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hk x i) hM
  have he : δ * ((S.card:ℝ)*M + 1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith [congrArg ((R : ℝ) * ·) he,mul_pos (Nat.cast_pos.mpr hR) hδ]

end Nonunit
