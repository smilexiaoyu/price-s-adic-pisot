import Higher.Placement
import Higher.Scale
import Nonunit.Systems

open Matrix Filter Finset CommonMatrix
open PaperLib.Pisot.Native hiding block incidence
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d] [Nat.AtLeastTwo AlphabetSize.card]

open Nonunit (Gaps)
variable {σ : Sadic.Seq d} {K : ℕ} {q : ℝ} {f : ℕ → Vec d}

omit [Nat.AtLeastTwo AlphabetSize.card] in
private theorem extract {U V : Word} {k C R : ℕ} (hR : 0 < R)
    (hu : V <:+: U) (hlen : k+C*R ≤ V.length)
    (hsub : ∀ b, b+k+C*R ≤ U.length → ∃ (a x y r s : Word),
      U = x ++ (a ++ r) ∧ U = y ++ (a ++ s) ∧ y.length = x.length + k ∧
      b ≤ x.length ∧ x.length+a.length ≤ b+C*R ∧ 2*R ≤ a.length) :
    ∃ j < C, ∀ t < R, V[j*R+t]? = V[j*R+t+k]? := by
  obtain ⟨b,hb,he⟩ := List.infix_iff_getElem?.mp hu
  obtain ⟨a,x,y,r,s,hx,hy,hl,h1,h2,h3⟩ := hsub b (by omega)
  let j := (x.length-b)/R+1
  have hj : x.length < j*R+b := by
    unfold j; rw [Nat.mul_comm]; have := Nat.lt_mul_div_succ (x.length-b) hR; omega
  have hj' : j*R+b ≤ x.length+R := by
    unfold j; rw [Nat.succ_mul]; have := Nat.div_mul_le_self (x.length-b) R; omega
  refine ⟨j,lt_of_mul_lt_mul_right (by omega : j*R < C*R) (Nat.zero_le _),fun t ht => ?_⟩
  have hi : j*R+t < V.length := by omega
  have hi' : j*R+t+k < V.length := by omega
  have hx' := he _ hi
  have hy' := he _ hi'
  rw [hx,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)] at hx'
  rw [hy,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),
    show j*R+t+k+b-y.length = j*R+t+b-x.length by omega] at hy'
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',← hx',← hy']

theorem gaps (d : Bounds σ K q) (t : Track σ f) : Gaps σ := by
  obtain ⟨N,hN⟩ := uniform K q d.hq d.small
  obtain ⟨C,hC,hs⟩ := d.scales N
  refine ⟨C,hC,fun R hR => ?_⟩
  obtain ⟨l,hlo,hhi⟩ := hs R hR
  obtain ⟨p,hp,hw⟩ := hN d t l
  apply (near f t.norm t.link (l+p)).mono
  intro k hk u hu hl
  obtain ⟨m,hm,hm'⟩ := ((d.pos.occurs 0 hu).and (eventually_ge_atTop (l+p))).exists
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm'
  have hi := hm 0
  rw [block_append,zero_add] at hi
  apply extract hR hi hl
  intro b hb
  obtain ⟨i,x,y,t',s,he,hf,hg,hx,hv⟩ :=
    placement d t l p hw (u := B σ (l+p) r 0) ⟨r,0,List.infix_rfl⟩ hk b (C*R) (hhi p hp) hb
  exact ⟨_,x,y,t',s,he,hf,hg,hx,hv,hlo i⟩

theorem Bounds.pure (d : Bounds σ K q) : Price.PureSystem (Price.Directive.shift σ 0) := by
  obtain ⟨g,hn,he⟩ := frequencies σ d.pos
  let _ := (d.pos.nonempty 0).to_subtype
  exact (gaps d (show Track σ g from ⟨hn,he⟩)).mean.pure
    (Price.Directive.shift σ 0).continuous (d.pos.minimal 0)

end Sadic


