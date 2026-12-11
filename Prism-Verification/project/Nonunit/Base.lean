import CommonMatrix.UniformBalance
import Price.OneSide
import Price.Tiles

/-! Primitivity of the common matrix supplies uniform recurrence of the actual
word language at every level, for every directive. The symbolic arguments here
specialize the frozen PRICE growth, factor cutting and orbit arguments. -/

open Matrix List Filter Finset Set Topology
open Price Price.Directive

open CommonMatrix
namespace Nonunit
variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Family A I}

structure DataOK (F : Family A I) : Prop where
  letters : 2 ≤ Fintype.card A
  primitive : Primitive F.matrix
  nonsingular : F.matrix.det ≠ 0
  pisot : IrreduciblePisot F.matrix

theorem DataOK.alphabet (h : DataOK F) : Nonempty A :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) h.letters)

theorem DataOK.positive_after (h : DataOK F) (w : ℕ → I) (s : ℕ) :
    ∃ p, ∀ i j, 0 < mat (F.directive w) s p i j := by
  obtain ⟨p, _, hp⟩ := h.primitive
  exact ⟨p, by simpa only [F.mat_eq_pow] using hp⟩

theorem DataOK.column (h : DataOK F) (w : ℕ → I) (s m : ℕ) (j : A) :
    ∃ i, 0 < mat (F.directive w) s m i j := by
  by_contra! hh
  have hz (i : A) := le_antisymm (hh i) (mat_nonneg (F.directive w) s m i j)
  have he := congrArg (fun M : Matrix A A ℤ => M j j) (Matrix.adjugate_mul (mat (F.directive w) s m))
  have hdet : (mat (F.directive w) s m).det ≠ 0 := by
    rw [F.mat_eq_pow, det_pow]
    exact pow_ne_zero m h.nonsingular
  simp [Matrix.mul_apply, hz] at he
  exact hdet he.symm

theorem DataOK.nonempty_block (h : DataOK F) (w : ℕ → I) (s m : ℕ) (j : A) :
    0 < (block (F.directive w) s m j).length := by
  obtain ⟨i, hi⟩ := h.column w s m j
  rw [mat_entry] at hi
  by_contra! he
  simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)] at hi

theorem DataOK.eventually_positive (h : DataOK F) (w : ℕ → I) (s : ℕ) :
    ∀ᶠ p in atTop, ∀ i j, 0 < mat (F.directive w) s p i j := by
  obtain ⟨p, hp⟩ := h.positive_after w s
  refine eventually_atTop.mpr ⟨p, ?_⟩
  intro k hk i j
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [mat_append, Matrix.mul_apply]
  obtain ⟨z, hz⟩ := h.column w (s+p) r j
  exact sum_pos' (fun k _ => mul_nonneg (hp i k).le (mat_nonneg _ _ _ _ _))
    ⟨z, mem_univ _, mul_pos (hp i z) hz⟩

theorem DataOK.occurs (h : DataOK F) (w : ℕ → I) (s : ℕ) {u : List A} (hw : u ∈ language (F.directive w) s) :
    ∀ᶠ p in atTop, ∀ j, u <:+: block (F.directive w) s p j := by
  obtain ⟨m, i, hi⟩ := hw
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h.eventually_positive w (s+m))
  refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  have hpos := hr t (by omega) i j
  rw [mat_entry] at hpos
  have hm : [i] <:+: block (F.directive w) (s+m) t j :=
    (singleton_infix_iff _ _).2 (count_pos_iff.mp (by exact_mod_cast hpos))
  rw [block_append]
  exact hi.trans (by simpa only [flatMap_singleton] using hm.flatMap (block (F.directive w) s m))

theorem DataOK.growth (h : DataOK F) (w : ℕ → I) (s : ℕ) (D : ℕ) :
    ∀ᶠ p in atTop, ∀ j, D ≤ (block (F.directive w) s p j).length := by
  induction D with
  | zero => exact Eventually.of_forall fun _ _ => Nat.zero_le _
  | succ D ih =>
    by_cases hD : D = 0
    · subst D; exact Eventually.of_forall fun _ _ => h.nonempty_block w _ _ _
    obtain ⟨m, hm⟩ := ih.exists
    obtain ⟨r, hr⟩ := eventually_atTop.mp (h.eventually_positive w (s+m))
    refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    have hlen : (Fintype.card A : ℤ) ≤ ((block (F.directive w) (s+m) t j).length : ℤ) := by
      rw [← sum_counts]
      calc
        _ = ∑ _ : A, (1 : ℤ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => Int.add_one_le_of_lt (hr t (by omega) i j)
    have htwo : 2 ≤ (block (F.directive w) (s+m) t j).length :=
      h.letters.trans (by exact_mod_cast hlen)
    rw [block_append]
    exact le_trans (by omega : D + 1 ≤ 2 * D)
      ((Nat.mul_le_mul_right D htwo).trans (length_lower _ _ _ hm))

theorem DataOK.decompose (h : DataOK F) (w : ℕ → I) (s m : ℕ) :
    ∃ K : ℕ, ∀ t ∈ language (F.directive w) s, ∃ p u q : List A, u ∈ language (F.directive w) (s+m) ∧
      p.length ≤ K ∧ q.length ≤ K ∧ t = p ++ u.flatMap (block (F.directive w) s m) ++ q := by
  let _ : Nonempty A := h.alphabet
  obtain ⟨K, hK⟩ := Finite.exists_le fun a => (block (F.directive w) s m a).length
  refine ⟨K, fun t ht => ?_⟩
  obtain ⟨k, hk, hkm⟩ := ((h.occurs w s ht).and (eventually_ge_atTop m)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨a⟩ := h.alphabet
  have hi := hk a
  rw [block_append] at hi
  obtain ⟨p, u, q, hu, hp, hq, he⟩ := split_factor _ hK hi
  exact ⟨p, u, q, ⟨j, a, hu⟩, hp, hq, he⟩

theorem DataOK.uniform_recurrence (h : DataOK F) (w : ℕ → I) (s : ℕ)
    {u₀ : List A} (hw : u₀ ∈ language (F.directive w) s) :
    ∃ K, ∀ v ∈ language (F.directive w) s, K ≤ v.length → u₀ <:+: v := by
  obtain ⟨m, hm⟩ := (h.occurs w s hw).exists
  obtain ⟨K, hK⟩ := h.decompose w s m
  refine ⟨2*K+1, fun v hv hlen => ?_⟩
  obtain ⟨p, u, q, _, hp, hq, rfl⟩ := hK v hv
  cases u with
  | nil => simp at hlen; omega
  | cons a u =>
    rw [flatMap_cons]
    exact (hm a).trans (by rw [← append_assoc, append_assoc (p ++ _)]; exact infix_append _ _ _)


variable [TopologicalSpace A] [DiscreteTopology A]

theorem DataOK.nonempty (h : DataOK F) (w : ℕ → I) (s : ℕ) :
    (space (F.directive w) s).Nonempty := by
  obtain ⟨a⟩ := h.alphabet
  have hex (r : ℕ) : ∃ j, 2*r ≤ (block (F.directive w) s j a).length :=
    (h.growth w s (2*r)).exists.imp fun _ h' => h' a
  choose j hj using hex
  let xs (r : ℕ) (i : ℤ) := (block (F.directive w) s (j r) a).getD (i + r).toNat a
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq xs
  refine ⟨x, fun z m => ?_⟩
  have he : ∀ᶠ r in atTop, ∀ i : Fin m, xs (φ r) (z+i.val) = x (z+i.val) := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_pi_nhds.mp hx (z+i.val)).eventually
      (show ∀ᶠ y in 𝓝 (x (z+i.val)), y = x (z+i.val) from
        (isOpen_discrete {x (z+i.val)}).mem_nhds (mem_singleton _))
  obtain ⟨r, hr, hlarge⟩ :=
    (he.and (hφ.tendsto_atTop.eventually (eventually_ge_atTop (z.natAbs + m)))).exists
  have heq : window (xs (φ r)) z m = window x z m := congrArg List.ofFn (funext hr)
  rw [← heq]
  have hlen := hj (φ r)
  exact ⟨j (φ r), a, window_infix _ a (φ r) z m (by omega) (by omega)⟩

omit [DiscreteTopology A] in
theorem DataOK.minimal (h : DataOK F) (w : ℕ → I) (s : ℕ) (x : space (F.directive w) s) :
    DenseRange (fun t : ℕ => ((shift (F.directive w) s)^[t]) x) := by
  intro y
  have hev (r : ℕ) : ∃ t : ℕ, ∀ i : ℤ, i.natAbs ≤ r → x.val (i+t) = y.val i := by
    obtain ⟨K, hK⟩ := h.uniform_recurrence w s (y.property (-(r : ℤ)) (2*r+1))
    exact centered_window (m := K) (hK _ (x.property 0 K) (by simp))
  choose f hf using hev
  have ht : Tendsto (fun r => ((shift (F.directive w) s)^[f r]) x) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop i.natAbs] with r hr
    rw [shift_iterate]
    exact hf r i hr
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun r => ⟨f r, rfl⟩)

end Nonunit
open Module
namespace Nonunit
variable {A I : Type*} [Fintype A] [DecidableEq A]

private noncomputable def total : (A → ℂ) →ₗ[ℂ] ℂ := ∑ i, LinearMap.proj i

omit [DecidableEq A] in
private theorem total_apply (v : A → ℂ) : total v = ∑ i, v i := by
  simp [total, LinearMap.sum_apply]

theorem DataOK.summable_columns {F : Family A I} [Nonempty I] (h : DataOK F) :
    ∃ (β : ℝ) (f : A → ℝ), 1 < β ∧ (∑ i, f i) = 1 ∧
      (F.matrix.map (Int.castRingHom ℝ)) *ᵥ f = β • f ∧
      ∀ i j, Summable (fun n => |columnError F.matrix f n i j|) := by
  classical
  obtain ⟨β, v, hβ, hv, hsum⟩ := h.pisot.summable_transverse
  have htot : total v ≠ 0 := by
    intro hz
    obtain ⟨j⟩ := h.alphabet
    obtain ⟨a⟩ := ‹Nonempty I›
    have hlen (n : ℕ) : 1 ≤ ‖total (fun i => ((F.matrix ^ n) i j : ℂ))‖ := by
      let w : ℕ → I := fun _ => a
      rw [total_apply, ← F.mat_eq_pow w 0 n]
      have he : (∑ i, (mat (F.directive w) 0 n i j : ℂ)) =
          ((block (F.directive w) 0 n j).length : ℂ) := by
        exact_mod_cast sum_counts (block (F.directive w) 0 n j)
      rw [he, Complex.norm_natCast]
      exact_mod_cast h.nonempty_block w 0 n j
    have := ge_of_tendsto (hsum total hz j).tendsto_atTop_zero (Eventually.of_forall hlen)
    linarith
  let c : A → ℂ := (total v)⁻¹ • v
  let f : A → ℝ := fun i => (c i).re
  have hc : total c = 1 := by simp [c, htot]
  refine ⟨β, f, hβ, ?_, ?_, fun i j => ?_⟩
  · simpa [total_apply, f, Complex.re_sum] using congrArg Complex.re hc
  · have hvc : (F.matrix.map (Int.castRingHom ℂ)) *ᵥ c = (β : ℂ) • c := by
      change _ *ᵥ ((total v)⁻¹ • v) = _ • ((total v)⁻¹ • v)
      rw [Matrix.mulVec_smul, hv, smul_comm]
    funext i
    simpa [Matrix.mulVec, dotProduct, f, Complex.re_sum, Complex.mul_re] using
      congrArg Complex.re (congrFun hvc i)
  · let L : (A → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i - c i • total
    have hk : L v = 0 := by
      change v i - ((total v)⁻¹ * v i) * total v = 0
      field_simp
      ring
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (hsum L hk j)
    intro n
    have he : (L (fun k => ((F.matrix ^ n) k j : ℂ))).re = columnError F.matrix f n i j := by
      simp [L, f, total_apply, columnError, Complex.mul_re, Complex.re_sum, Complex.im_sum,
        mul_comm]
    rw [← he]
    exact Complex.abs_re_le_norm _

theorem DataOK.uniform_discrepancy {F : Family A I} [Fintype I] [Nonempty I] (h : DataOK F) :
    ∃ (β : ℝ) (f : A → ℝ) (D : ℝ), 1 < β ∧ (∑ i, f i) = 1 ∧
      (F.matrix.map (Int.castRingHom ℝ)) *ᵥ f = β • f ∧
      ∀ w s, Discrepancy (F.directive w) s f D := by
  obtain ⟨β, f, hβ, hn, he, hs⟩ := h.summable_columns
  let _ := h.alphabet
  obtain ⟨D, hD⟩ := F.uniform_discrepancy_of_summable hs
  exact ⟨β, f, D, hβ, hn, he, hD⟩

end Nonunit
