import Higher.Base
open Matrix Filter Finset Set Topology CommonMatrix Price Price.Directive List
open PaperLib.Pisot.Native hiding block incidence
namespace Sadic.Positive
variable {d : ℕ} [AlphabetSize d] [Nat.AtLeastTwo AlphabetSize.card]
variable {σ : Sadic.Seq d} (h : Positive σ)
include h
omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem occurs (s : ℕ) {u : List Letter} (hw : u ∈ language σ s) :
    ∀ᶠ p in atTop, ∀ j, u <:+: block σ s p j := by
  obtain ⟨m, i, hi⟩ := hw
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h.eventually_positive (s+m))
  refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  have hpos := hr t (by omega) i j
  rw [mat_entry] at hpos
  have hm : [i] <:+: block σ (s+m) t j :=
    (singleton_infix_iff _ _).2 (count_pos_iff.mp (by exact_mod_cast hpos))
  rw [block_append]
  exact hi.trans (by simpa only [flatMap_singleton] using hm.flatMap (block σ s m))

theorem growth (s : ℕ) (D : ℕ) :
    ∀ᶠ p in atTop, ∀ j, D ≤ (block σ s p j).length := by
  induction D with
  | zero => exact Eventually.of_forall fun _ _ => Nat.zero_le _
  | succ D ih =>
    by_cases hD : D = 0
    · subst D; exact Eventually.of_forall fun _ _ => h.nonempty_block _ _ _
    obtain ⟨m, hm⟩ := ih.exists
    obtain ⟨r, hr⟩ := eventually_atTop.mp (h.eventually_positive (s+m))
    refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    have hlen : (Fintype.card Letter : ℤ) ≤ ((block σ (s+m) t j).length : ℤ) := by
      rw [← sum_counts]
      change (Fintype.card Letter : ℤ) ≤ ∑ i : Letter, mat σ (s+m) t i j
      calc
        (Fintype.card Letter : ℤ) = ∑ _ : Letter, (1:ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hr t (by omega) i j
    have htwo : 2 ≤ (block σ (s+m) t j).length :=
      (show 2 ≤ Fintype.card Letter by simpa using (Nat.AtLeastTwo.prop (n := AlphabetSize.card))).trans (by exact_mod_cast hlen)
    rw [block_append]
    exact le_trans (by omega : D + 1 ≤ 2 * D)
      ((Nat.mul_le_mul_right D htwo).trans (length_lower _ _ _ hm))

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem decompose (s m : ℕ) :
    ∃ K : ℕ, ∀ t ∈ language σ s, ∃ p u q : List Letter, u ∈ language σ (s+m) ∧
      p.length ≤ K ∧ q.length ≤ K ∧ t = p ++ u.flatMap (block σ s m) ++ q := by
  obtain ⟨K, hK⟩ := Finite.exists_le fun a => (block σ s m a).length
  refine ⟨K, fun t ht => ?_⟩
  obtain ⟨k, hk, hkm⟩ := ((h.occurs s ht).and (eventually_ge_atTop m)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨a⟩ := (inferInstance : Nonempty Letter)
  have hi := hk a
  rw [block_append] at hi
  obtain ⟨p, u, q, hu, hp, hq, he⟩ := split_factor _ hK hi
  exact ⟨p, u, q, ⟨j, a, hu⟩, hp, hq, he⟩

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem uniform_recurrence (s : ℕ)
    {u₀ : List Letter} (hw : u₀ ∈ language σ s) :
    ∃ K, ∀ v ∈ language σ s, K ≤ v.length → u₀ <:+: v := by
  obtain ⟨m, hm⟩ := (h.occurs s hw).exists
  obtain ⟨K, hK⟩ := h.decompose s m
  refine ⟨2*K+1, fun v hv hlen => ?_⟩
  obtain ⟨p, u, q, _, hp, hq, rfl⟩ := hK v hv
  cases u with
  | nil => simp at hlen; omega
  | cons a u =>
    rw [flatMap_cons]
    exact (hm a).trans (by rw [← append_assoc, append_assoc (p ++ _)]; exact infix_append _ _ _)




theorem nonempty (s : ℕ) :
    (space σ s).Nonempty := by
  obtain ⟨a⟩ := (inferInstance : Nonempty Letter)
  have hex (r : ℕ) : ∃ j, 2*r ≤ (block σ s j a).length :=
    (h.growth s (2*r)).exists.imp fun _ h' => h' a
  choose j hj using hex
  let xs (r : ℕ) (i : ℤ) := (block σ s (j r) a).getD (i + r).toNat a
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

omit [Nat.AtLeastTwo AlphabetSize.card] in
theorem minimal (s : ℕ) (x : space σ s) :
    DenseRange (fun t : ℕ => ((shift σ s)^[t]) x) := by
  intro y
  have hev (r : ℕ) : ∃ t : ℕ, ∀ i : ℤ, i.natAbs ≤ r → x.val (i+t) = y.val i := by
    obtain ⟨K, hK⟩ := h.uniform_recurrence s (y.property (-(r : ℤ)) (2*r+1))
    exact centered_window (m := K) (hK _ (x.property 0 K) (by simp))
  choose f hf using hev
  have ht : Tendsto (fun r => ((shift σ s)^[f r]) x) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop i.natAbs] with r hr
    rw [shift_iterate]
    exact hf r i hr
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun r => ⟨f r, rfl⟩)

end Sadic.Positive




