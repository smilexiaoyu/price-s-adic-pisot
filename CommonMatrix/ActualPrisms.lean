import CommonMatrix.PrismComparison

open Matrix Filter Topology Set Function MeasureTheory List
open Price Price.Directive

namespace CommonMatrix
variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Family A I}

/-- Periodically repeat an initial segment, always of positive length. -/
def periodicPrefix (w : ℕ → I) (m : ℕ) (j : ℕ) := w (j % (m+1))

theorem periodicPrefix_recurrent (w : ℕ → I) (m : ℕ) : PrefixRecurrent (periodicPrefix w m) := by
  intro l N
  refine ⟨N*(m+1), by nlinarith, fun j _ => ?_⟩
  simp [periodicPrefix, Nat.add_mod]

theorem tendsto_periodicPrefix [TopologicalSpace I] (w : ℕ → I) :
    Tendsto (periodicPrefix w) atTop (𝓝 w) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop j] with m hm
  exact congrArg w (Nat.mod_eq_of_lt (by omega))

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace I]
  [Fintype I] [Nonempty I]

/-- Prefix marks of an aligned word are shadowed by the same marked prefixes
in periodic completions of its initial substitutions. -/
theorem FrequencyData.mark_in_fiber (d : FrequencyData F) (w : ℕ → I)
    {x : space (F.directive w) 0} (hx : Aligned x) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    disp d.freq x k + t • d.freq ∈ d.fiber w (x.val k) := by
  classical
  let v := periodicPrefix w
  choose n l H using fun m => d.family.recurrent_pric (v m) (periodicPrefix_recurrent w m)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (d.family.growth w 0 (k+1))
  have approx (m : ℕ) (hm : N ≤ m) :
      ∃ y ∈ tile d.freq ((H m).origin 0) (x.val k), dist (disp d.freq x k) y ≤ d.radius m := by
    obtain ⟨j,hj⟩ := hx m
    have hlen := hN m hm j
    obtain ⟨p,a,q,hp,hk⟩ := edge_at (block (F.directive w) 0 m j) k hlen
    rw [hp] at hj
    have ha : a = x.val k := by
      have hh := hj p.length (by simp)
      simpa [hk] using hh
    have he : block (F.directive (v m)) 0 m = block (F.directive w) 0 m := by
      apply block_eq_of_match
      intro b hb
      simp [v, periodicPrefix, Nat.mod_eq_of_lt (show b < m+1 by omega)]
    have hmark := d.shadow_mark (H m) 0 m (he.symm ▸ hp)
    rw [ha] at hmark
    have hw := hj.take_left.window_eq
    rw [hk] at hw
    simpa only [disp, hw] using hmark
  choose y hy hdist using fun r : ℕ => approx (N+r) (Nat.le_add_right _ _)
  have hr : Tendsto (fun r : ℕ => N+r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_add_left r N) tendsto_id
  have hy' : Tendsto y atTop (𝓝 (disp d.freq x k)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨r,hr'⟩ := eventually_atTop.mp ((d.radius_zero.comp hr).eventually_lt_const hε)
    refine ⟨r, fun b hb => ?_⟩
    rw [dist_comm]
    exact (hdist b).trans_lt (hr' b hb)
  apply mem_closure_of_tendsto (((tendsto_periodicPrefix w).comp hr).prodMk_nhds
    (hy'.add (tendsto_const_nhds (x := t • d.freq))))
  apply Eventually.of_forall
  intro r
  exact ⟨v (N+r),0,n _,l _,H _,by funext j; simp [tail,v],
    y r,hy r,t,ht,rfl⟩

theorem FrequencyData.aligned_prism_subset (d : FrequencyData F) (w : ℕ → I)
    {x : space (F.directive w) 0} (hx : Aligned x) (i : A) :
    prism d.freq (tile d.freq x i) ⊆ d.fiber w i := by
  rintro z ⟨u,hu,t,ht,rfl⟩
  let C : Set (A → ℝ) := {v | v + t • d.freq ∈ d.fiber w i}
  have hc : IsClosed C := isClosed_closure.preimage
    (continuous_const.prodMk (continuous_id.add continuous_const))
  apply (closure_minimal (t := C) _ hc : tile d.freq x i ⊆ C) hu
  rintro _ ⟨k,hk,rfl⟩
  change x.val k = i at hk
  change disp d.freq x k + t • d.freq ∈ d.fiber w i
  exact hk ▸ d.mark_in_fiber w hx k ht

end CommonMatrix
