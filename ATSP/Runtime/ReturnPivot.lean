/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Direction
public import ATSP.Runtime.Lists
public import ATSP.Path.GateCode
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The short path list for a pivot

Only pairs of listed arms are needed for the sharp path bound. The
endpoint table is tried once and the two arm lists share a split LP.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank Local
open Process (Walk)

variable {V : Type} [DecidableEq V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {ξ : ℚ}

def Failed (x : Amount V) (T : Finset V) (Y : A → ℚ) (ξ : ℚ) (w : Walk V) : Prop :=
  Route x T w.1 w.2.1 w.2.2 → Short.score Y w.1 w.2.2 ≤ Short.K + ξ

theorem failed_link {s t u : V} {l m : List V} (p : Route x T s u l)
    (q : Route (rev x) T t u m) (h : Failed x T Y ξ (Pivot.link (s,l) (t,m))) :
    Short.joined Y (see s l) (see t m) (fare Y s l) (fare Y t m) ≤ Short.K + ξ := by
  obtain ⟨r,hr,eq,hcost⟩ := reverse_cost Y q
  unfold Failed Pivot.link at h
  dsimp only at h
  rw [← eq,List.tail_cons] at h
  have he : see u r = see t m := by
    funext R
    simp only [see,hit,eq,List.toFinset_reverse]
  have hh := h (p.append hr)
  unfold Short.score fare at hh
  unfold Short.joined fare
  unfold fare at hcost
  rw [path_union p,he,p.walk.charge_append,hcost] at hh
  exact hh

variable [Fintype V] [BoxLP.Order V] {s : Scales.Row}
    {R W : Table.Labels (V × V) T s} {G : Table.Geometry T}
    {solver : Optimize.Solver}

def pairs (solver : Optimize.Solver) (b : Pivot.Board x T A) (d : T → T → ℚ) (v : T) :
    List (Walk V) :=
  match Pivot.lists solver b.L x T v b.shores with
  | none => []
  | some (P,Q) =>
    let l := Pivot.segments b.order b.L b.shores x v d P
    let r := Pivot.segments b.order b.L b.shores (rev x) v (fun i j => d j i) Q
    (l.product r).map fun z => Pivot.link z.1 z.2

def trials (solver : Optimize.Solver) (b : Pivot.Board x T A) (d : T → T → ℚ) :=
  (b.order.product b.order).map (fun e => (e.1.val,e.2.val,b.trace e.1 e.2)) ++
    b.order.flatMap (pairs solver b d)

variable (b : Pivot.Board x T A) (ok : Optimize.Correct solver)
include ok

theorem pairs_spec (h : Instance x T Y G.length)
    (input : Labels x T R.loc R.total) (output : Labels (rev x) T W.loc W.total)
    (M : Table.Model R W G) (v : T) :
    let C := pairs solver b G.length v
    C.length ≤ Short.card (Fintype.card V) ∧
    ∀ ξ, (∀ w ∈ C, Failed x T Y ξ w) → (Short.point M v).Rows ξ := by
  have hs : Shores x T b.shores.toFinset := b.enum.symm ▸ h.shores
  have he : ∀ U ∈ b.shores.toFinset, incoming x U = 1 := b.enum.symm ▸ h.tight
  obtain ⟨P,Q,eq,hp,hq,pair⟩ :=
    Pivot.lists_spec ok b.full h.tour h.proper v.property hs he
  rw [b.enum] at hp hq pair
  simp only [pairs,eq,List.length_map,Pivot.prod_length,Pivot.segments_size]
  refine ⟨Nat.mul_le_mul (Nat.add_le_add_right hp.size 1) (Nat.add_le_add_right hq.size 1),?_⟩
  intro ξ bad
  obtain ⟨l,_,hl⟩ := b.side h.length hp input (M.input_bound v v v)
    (M.input_far v v v) (M.input_marginals v v v)
  obtain ⟨r,_,hr⟩ := b.swap.side h.length.reverse hq output (M.output_bound v v v)
    (M.output_far v v v) (M.output_marginals v v v)
  refine Short.rows l r h.nonneg pair ?_
  intro s l' hs t m ht
  obtain ⟨il,pl⟩ := Pivot.member hl hs
  obtain ⟨ir,pr⟩ := Pivot.member hr ht
  apply failed_link pl.route pr.route
  exact bad _ (List.mem_map.mpr ⟨((s,l'),(t,m)),List.mem_product.mpr ⟨il,ir⟩,rfl⟩)

omit ok in
private theorem flat_bound {I J : Type} (vs : List I) (f : I → List J)
    {m : ℕ} (size : ∀ i, (f i).length ≤ m) :
    (vs.flatMap f).length ≤ vs.length * m := by
  induction vs with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (size i)

theorem trials_spec (h₀ : Instance x T Y G.length)
    (input : Labels x T R.loc R.total) (output : Labels (rev x) T W.loc W.total)
    (M : Table.Model R W G) (hb : Table.Bounds s) :
    let C := trials solver b G.length
    C.length ≤ Short.familySize (Fintype.card V) T.card ∧
    ∃ H : Candidate x T, (H.start.val,H.stop.val,H.trail) ∈ C ∧
      Short.succeeds H Y (Short.bonus M) := by
  let C := trials solver b G.length
  have piv := pairs_spec b ok h₀ input output M
  refine ⟨?_,?_⟩
  · have bound := flat_bound b.order (pairs solver b G.length) (fun v => (piv v).1)
    simp only [trials,List.length_append,List.length_map,Pivot.prod_length]
    exact Nat.add_le_add (Nat.mul_le_mul b.size b.size) (bound.trans (Nat.mul_le_mul_right _ b.size))
  by_contra no
  let U := Short.bonus M
  have failed (H : Candidate x T) (hm : (H.start.val,H.stop.val,H.trail) ∈ C) :
      ¬ Short.succeeds H Y U := fun good => no ⟨H,hm,good⟩
  have miss (e : T × T) : ¬ Short.succeeds (b.table e) Y U := by
    apply failed
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨e,List.mem_product.mpr ⟨b.covers _,b.covers _⟩,rfl⟩)
  have other (i j) : U i j ≤ Short.h + Short.K * (1-G.length i j) := by
    have leg := b.trace_spec i j
    have bad := lt_of_not_ge (miss (i,j))
    change Short.score Y i.val (b.trace i j) < 2 + Short.rate - U i j at bad
    have low := h₀.length.lower i j _ leg.route
    have le := Short.table_score h₀.nonneg leg
    unfold Short.K at le
    unfold Short.rate at bad
    unfold Short.h Short.K
    linarith only [bad,le,low]
  obtain ⟨a,c,eq⟩ := h₀.length.diameter
  obtain ⟨⟨i,j⟩,_,min⟩ := exists_min_image univ (fun e : T × T => U e.1 e.2)
    ⟨(a,c),mem_univ _⟩
  have least (s t) : U i j ≤ U s t := min (s,t) (mem_univ _)
  let ξ := Short.h - U i j
  have nn : 0 ≤ ξ := by
    have le := other a c
    rw [eq,sub_self,mul_zero,add_zero] at le
    exact sub_nonneg.mpr ((least a c).trans le)
  refine Short.excluded M hb i j ξ nn (by unfold ξ U; ring) other (fun v => (piv v).2 ξ ?_)
  intro w hw hr
  let H : Candidate x T := ⟨⟨w.1,hr.start⟩,⟨w.2.1,hr.stop⟩,w.2.2,hr⟩
  have lt := lt_of_not_ge (failed H
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,b.covers _,hw⟩)))
  change Short.value H Y ≤ Short.K + ξ
  unfold Short.rate at lt
  unfold ξ Short.h Short.K
  linarith only [lt,least H.start H.stop]

end ATSP.Runtime.Return
