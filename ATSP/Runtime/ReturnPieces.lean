/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnIndex
public import ATSP.Runtime.Expand

/-! # Physical wires and gate traversals in the open ledger -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Network ATSP.Scaled
open ATSP.Prices.Compact (Point)

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {P : ReturnPlan hx R} {σ τ : ℚ} {vs : List V}
    (B : Adjusted P (Compact.prices p {s,t}) σ τ)

def wireEnds (e : B.E) : V × V :=
  let a := (Runtime.Placement.left B.D e).getD t
  let b := (Runtime.Placement.right B.D e).getD t
  orient B.o (a,if splitAt B e then a else b)

def wirePath (vs : List V) (e : B.E) : Record V :=
  let u := wireEnds B e
  (u.1,Expand.leg vs x univ (Sparse.edge p {s,t}) u.1 u.2)

def postPath (e : B.E) : Record V :=
  (Rooted.locate t (B.realArc e,!B.o),[])

def gatePath (vs : List V) (z : B.Z) (g : B.G) (a b : Option V) : Record V :=
  let H := B.f g.1
  let l := Expand.expand (enlarged vs) (directed B.o hx) H.zone (markedEdge x R p s t)
    H.i H.j H.l a b (decide (g.2 = Adjusted.host (B := B) z g.1))
  ((endsAt t B.o a b).1, projectWalk t B.o a l)

def records (vs : List V) (es : List B.E) (z : B.Z) : Joint B.E B.G → Record V :=
  Sum.elim (wirePath B vs) (Sum.elim (postPath B) (fun g =>
    gatePath B vs z g (arrival B z es g) (departure B z es g)))

variable {B} {z : B.Z} (D : Adjusted.Placement B z)
    (full : ∀ i, i ∈ vs) (hn : ∀ A, 0 ≤ Compact.prices p {s,t} A)

include full hn in
theorem wirePath_spec (e : B.E) (hu : Clip.left z e ≠ 0) :
    (wirePath B vs e).1 = D.site (B.graph.edge (.inl e)).1 ∧
    D.length (.inl e) (wirePath B vs e).2 := by
  obtain ⟨l,hw,hc⟩ := D.physical e hu
  have he : wireEnds B e =
      (D.site (B.graph.edge (.inl e)).1,D.site (B.graph.edge (.inl e)).2) := by
    obtain ⟨ha,hb⟩ := D.wire e hu
    rw [D.geometry,ha,hb,wireEnds,splitAt_eq]
    rfl
  have route : Route x univ _ _ l := ⟨hw,fun i _ => mem_univ i⟩
  obtain ⟨hm,le⟩ := Expand.leg_spec full hn (Sparse.edge_eq p {s,t}) route
  rw [wirePath,he]
  exact ⟨rfl,hm.walk,le.trans hc⟩

theorem postPath_spec (e : B.E) (hu : z (.inr (.inl e)) ≠ 0) :
    (postPath B e).1 = D.site (B.graph.edge (.inr (.inl e))).1 ∧
    D.length (.inr (.inl e)) (postPath B e).2 := by
  refine ⟨?_,D.vertical _ (D.post _ hu) rfl⟩
  have he := D.geometry (.inr (.inl e))
  rw [← D.post _ hu] at he
  rw [(Prod.mk.inj he).1]
  have hh (o : Bool) (a : V) : (orient o (a,a)).1 = a := by cases o <;> rfl
  exact (hh B.o (D.site (B.clip.raw (.inr (.inl e))).1)).symm

include full hn in
theorem gatePath_spec (g : B.G) (hg : Clip.gateFlow z g ≠ 0) :
    let m := gatePath B vs z g (D.a g) (D.b g)
    m.1 = D.site (B.graph.edge (.inr (.inr g))).1 ∧
    D.length (.inr (.inr g)) m.2 ∧
    ∃ l, Route (directed B.o hx) (B.f g.1).zone (D.a g) (D.b g) l ∧
      D.requested g l ∧
      ∀ k ∈ D.a g :: l, k.getD t ∈ D.site (B.graph.edge (.inr (.inr g))).1 :: m.2 := by
  obtain ⟨q,r,hq,hr,ha,hb⟩ := D.contacts g hg
  have move (h : g.2 = swing (Option V)) : Adjusted.used (B := B) z g.1 = true := by
    refine decide_eq_true ?_
    rw [← h]
    exact hg
  have h := Expand.correct (enlarged_full full) (Rooted.nonneg hn x R)
    (markedEdge_eq x R p s t) (Expand.of_covers (B.covers g.1))
    (Adjusted.used (B := B) z g.1) g.2 q r ha hb move
  dsimp only at h
  rw [hq,hr] at h
  obtain ⟨hl,le,req,_⟩ := h
  obtain ⟨hm,he,hv⟩ := projectWalk_spec (hl.mono (B.located g.1)) (Compact.prices p {s,t}) R
  have eq := Prod.mk.inj (D.geometry (.inr (.inr g)))
  refine ⟨eq.1.symm,?_,_,hl,req,?_⟩
  · rw [Adjusted.Placement.length,eq.1,eq.2]
    exact ⟨hm,he.trans_le le⟩
  · rw [eq.1]
    exact hv

end ATSP.Runtime.Return
