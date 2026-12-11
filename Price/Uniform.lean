import Price.Occurrence
import Price.CodeCore

/-! # Uniform smallness on long cylinders, using only the positive half-word -/
open Filter Topology Set List
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

theorem PRIC.same_lift (h : PRIC σ n l) (x y z : space σ s)
    (he : ∀ i : ℕ, y.val i = z.val i) :
    (h.prefixModel x).lift y = (h.prefixModel x).lift z := by
  let D := h.prefixModel x
  apply D.unique_lift (D.lift_spec y)
  intro t
  have hw : window y.val 0 t = window z.val 0 t := by
    unfold window
    apply congrArg List.ofFn
    funext i
    simp only [zero_add, he]
  change D.lift z + project (h.freq s) (window y.val 0 t) ∈ tile (h.freq s) x (y.val t)
  rw [hw, he]
  exact D.lift_spec z t

theorem PRIC.uniform_lift (h : PRIC σ n l) (x : space σ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ y z : space σ s, (∀ i : ℕ, i < m → y.val i = z.val i) →
      dist ((h.prefixModel x).lift y) ((h.prefixModel x).lift z) < ε := by
  by_contra! hbad
  choose y z he hd using hbad
  obtain ⟨p, f, hf, hp⟩ := CompactSpace.tendsto_subseq (fun m => (y m,z m))
  have hy : Tendsto (fun k => y (f k)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hz : Tendsto (fun k => z (f k)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  have hs (i : ℕ) : p.1.val i = p.2.val i := by
    have hc : Continuous (fun v : space σ s => v.val i) :=
      (continuous_apply _).comp continuous_subtype_val
    apply tendsto_nhds_unique_of_eventuallyEq (hc.continuousAt.tendsto.comp hy)
      (hc.continuousAt.tendsto.comp hz)
    filter_upwards [hf.tendsto_atTop.eventually (eventually_gt_atTop i)] with k hk
    exact he (f k) i hk
  have hc := (h.prefixModel x).continuous_lift
  have ht := (hc.continuousAt.tendsto.comp hy).dist (hc.continuousAt.tendsto.comp hz)
  rw [h.same_lift x p.1 p.2 hs, dist_self] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact not_lt.mpr (hd (f k)) hk

theorem PRIC.lift_cut (h : PRIC σ n l) (x y : space σ s) {u : List A} (hu : Starts y u) :
    (h.prefixModel x).lift (translate u.length y) =
      (h.prefixModel x).lift y + project (h.freq s) u := by
  rw [← shift_iterate]
  have hh := (h.prefixModel x).lift_iterate y u.length
  change (h.prefixModel x).lift ((shift σ s)^[u.length] y) =
    _ + project (h.freq s) (window y.val 0 u.length) at hh
  rwa [hu.window_eq] at hh

def PRIC.mark (h : PRIC σ n l) (s r : ℕ) (i : A) : space σ s :=
  (h.starts s (u := block σ s r i) ⟨r, i, List.infix_rfl⟩).choose

theorem PRIC.mark_spec (h : PRIC σ n l) (s r : ℕ) (i : A) :
    Starts (h.mark s r i) (block σ s r i) :=
  (h.starts s (u := block σ s r i) ⟨r, i, List.infix_rfl⟩).choose_spec

def PRIC.center (h : PRIC σ n l) (x : space σ s) (r : ℕ) (i : A) : A → ℝ :=
  (h.prefixModel x).lift (h.mark s r i)

theorem PRIC.close_center (h : PRIC σ n l) (x : space σ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ (i : A) (y : space σ s), Starts y (block σ s r i) →
      dist ((h.prefixModel x).lift y) (h.center x r i) < ε := by
  obtain ⟨m,hm⟩ := h.uniform_lift x hε
  filter_upwards [h.growth s m] with r hr
  intro i y hy
  apply hm
  intro a ha
  have hh := ha.trans_le (hr i)
  exact Option.some.inj ((hy a hh).symm.trans (h.mark_spec s r i a hh))

end Price.Directive
