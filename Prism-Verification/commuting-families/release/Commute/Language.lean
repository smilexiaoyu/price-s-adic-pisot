import Commute.Products
open Matrix Filter Finset Set Topology CommonMatrix Price Price.Directive List
namespace Twin.Bank
variable {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] (F : Bank A J)

theorem occurs (w : F.Path) (s : ℕ) {u : List A} (hw : u ∈ language (F.directive w) s) :
    ∀ᶠ p in atTop, ∀ j, u <:+: block (F.directive w) s p j := by
  obtain ⟨m, i, hi⟩ := hw
  obtain ⟨r, hr⟩ := eventually_atTop.mp (F.eventually_positive w (s+m))
  refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  have hpos := hr t (by omega) i j
  rw [mat_entry] at hpos
  have hm : [i] <:+: block (F.directive w) (s+m) t j :=
    (singleton_infix_iff _ _).2 (count_pos_iff.mp (by exact_mod_cast hpos))
  rw [block_append]
  exact hi.trans (by simpa only [flatMap_singleton] using hm.flatMap (block (F.directive w) s m))

theorem growth (w : F.Path) (s : ℕ) (D : ℕ) :
    ∀ᶠ p in atTop, ∀ j, D ≤ (block (F.directive w) s p j).length := by
  induction D with
  | zero => exact Eventually.of_forall fun _ _ => Nat.zero_le _
  | succ D ih =>
    by_cases hD : D = 0
    · subst D; exact Eventually.of_forall fun _ _ => F.nonempty_block w _ _ _
    obtain ⟨m, hm⟩ := ih.exists
    obtain ⟨r, hr⟩ := eventually_atTop.mp (F.eventually_positive w (s+m))
    refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    have hlen : (Fintype.card A : ℤ) ≤ ((block (F.directive w) (s+m) t j).length : ℤ) := by
      rw [← sum_counts]
      calc
        _ = ∑ _ : A, (1 : ℤ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => Int.add_one_le_of_lt (hr t (by omega) i j)
    have htwo : 2 ≤ (block (F.directive w) (s+m) t j).length :=
      (F.ok F.first).letters.trans (by exact_mod_cast hlen)
    rw [block_append]
    exact le_trans (by omega : D + 1 ≤ 2 * D)
      ((Nat.mul_le_mul_right D htwo).trans (length_lower _ _ _ hm))

theorem decompose (w : F.Path) (s m : ℕ) :
    ∃ K : ℕ, ∀ t ∈ language (F.directive w) s, ∃ p u q : List A, u ∈ language (F.directive w) (s+m) ∧
      p.length ≤ K ∧ q.length ≤ K ∧ t = p ++ u.flatMap (block (F.directive w) s m) ++ q := by
  let _ : Nonempty A := (F.ok F.first).alphabet
  obtain ⟨K, hK⟩ := Finite.exists_le fun a => (block (F.directive w) s m a).length
  refine ⟨K, fun t ht => ?_⟩
  obtain ⟨k, hk, hkm⟩ := ((F.occurs w s ht).and (eventually_ge_atTop m)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨a⟩ := (F.ok F.first).alphabet
  have hi := hk a
  rw [block_append] at hi
  obtain ⟨p, u, q, hu, hp, hq, he⟩ := split_factor _ hK hi
  exact ⟨p, u, q, ⟨j, a, hu⟩, hp, hq, he⟩

theorem uniform_recurrence (w : F.Path) (s : ℕ)
    {u₀ : List A} (hw : u₀ ∈ language (F.directive w) s) :
    ∃ K, ∀ v ∈ language (F.directive w) s, K ≤ v.length → u₀ <:+: v := by
  obtain ⟨m, hm⟩ := (F.occurs w s hw).exists
  obtain ⟨K, hK⟩ := F.decompose w s m
  refine ⟨2*K+1, fun v hv hlen => ?_⟩
  obtain ⟨p, u, q, _, hp, hq, rfl⟩ := hK v hv
  cases u with
  | nil => simp at hlen; omega
  | cons a u =>
    rw [flatMap_cons]
    exact (hm a).trans (by rw [← append_assoc, append_assoc (p ++ _)]; exact infix_append _ _ _)


variable [TopologicalSpace A] [DiscreteTopology A]

theorem nonempty (w : F.Path) (s : ℕ) :
    (space (F.directive w) s).Nonempty := by
  obtain ⟨a⟩ := (F.ok F.first).alphabet
  have hex (r : ℕ) : ∃ j, 2*r ≤ (block (F.directive w) s j a).length :=
    (F.growth w s (2*r)).exists.imp fun _ h' => h' a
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
theorem minimal (w : F.Path) (s : ℕ) (x : space (F.directive w) s) :
    DenseRange (fun t : ℕ => ((shift (F.directive w) s)^[t]) x) := by
  intro y
  have hev (r : ℕ) : ∃ t : ℕ, ∀ i : ℤ, i.natAbs ≤ r → x.val (i+t) = y.val i := by
    obtain ⟨K, hK⟩ := F.uniform_recurrence w s (y.property (-(r : ℤ)) (2*r+1))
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

end Twin.Bank
