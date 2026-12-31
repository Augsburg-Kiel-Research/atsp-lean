/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Attachment
public import ATSP.Network.Excursion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # The stopped subtree in Lemma 2

Fix one component in the expanded solution and mark the images belonging
to it. The residual is what remains after removing complete outside passages
with their stubs. In an unattached marked set every residual arc lies on
a directed cycle in that set, since all its incoming stubs would be upper.
The outward witness on the first marked deletion gate rules this out. -/

@[expose] public section
namespace ATSP.Attachment
open Finset Relation

variable {V : Type*} [DecidableEq V] [Fintype V] {S : Finset V} {x : Amount V}

def Closed (x : Amount V) (S : Finset V) : Prop :=
  ∀ i j, 0 < x (i,j) → (i ∈ S ↔ j ∈ S)

theorem Closed.cuts (h : Closed x S) (hn : ∀ a, 0 ≤ x a) :
    incoming x S = 0 ∧ outgoing x S = 0 := by
  constructor
  · exact sum_eq_zero fun j hj => sum_eq_zero fun i hi =>
      (hn (i,j)).eq_or_lt.elim Eq.symm fun hp =>
        ((mem_sdiff.mp hi).2 ((h _ _ hp).mpr hj)).elim
  · exact sum_eq_zero fun i hi => sum_eq_zero fun j hj =>
      (hn (i,j)).eq_or_lt.elim Eq.symm fun hp =>
        ((mem_sdiff.mp hj).2 ((h _ _ hp).mp hi)).elim

/-- Incoming stubs have all been accounted for. The cut equation implies
that no marked outgoing stub can remain, even on an isolated image. -/
theorem Closed.balance (h : Closed x S) (hn : ∀ a, 0 ≤ x a)
    (hd : ∀ i ∈ S, div x i ≤ 0) : ∀ i ∈ S, div x i = 0 := by
  have hsum : ∑ i ∈ S, div x i = 0 := by
    rw [sum_div, (h.cuts hn).1,(h.cuts hn).2,sub_self]
  exact (sum_eq_zero_iff_of_nonpos hd).mp hsum

/-- The return path stays in the marked set. -/
theorem Closed.return_path (h : Closed x S) (hn : ∀ a, 0 ≤ x a)
    (hb : ∀ i ∈ S, div x i = 0) {i j : V} (hi : i ∈ S) (he : 0 < x (i,j)) :
    ReflTransGen (Subtree.edge x S) j i := by
  classical
  have hj := (h i j he).mp hi
  let R := S.filter (ReflTransGen (Subtree.edge x S) j)
  have hj' : j ∈ R := mem_filter.mpr ⟨hj,.refl⟩
  have ho : outgoing x R = 0 := by
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    rcases (hn (u,v)).eq_or_lt with hz|pos
    · exact hz.symm
    obtain ⟨hu',hr⟩ := mem_filter.mp hu
    have hv' := (h u v pos).mp hu'
    exact ((mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hv',hr.tail ⟨hu',hv',pos⟩⟩)).elim
  have hn' := sum_div x R
  rw [sum_eq_zero (fun k hk => hb k (mem_filter.mp hk).1), ho, zero_sub, eq_comm,
    neg_eq_zero] at hn'
  by_contra hf
  have hi' : i ∈ univ \ R :=
    mem_sdiff.mpr ⟨mem_univ _,fun hi => hf (mem_filter.mp hi).2⟩
  have pos : 0 < incoming x R :=
    he.trans_le ((single_le_sum (f := fun u => x (u,j)) (fun _ _ => hn _) hi').trans
      (single_le_sum (f := fun v => ∑ u ∈ univ \ R, x (u,v))
       (fun _ _ => sum_nonneg fun _ _ => hn _) hj'))
  exact pos.ne hn'.symm

/-- At the time i is deleted, vertices deleted at the same or a larger
depth still remain. A stage is the strong component of the local graph
induced by these vertices. -/
structure Forest (V : Type*) where
  arc : V → V → Prop
  depth : V → ℕ

namespace Forest

def reach (F : Forest V) (i : V) : V → V → Prop :=
  ReflTransGen fun u v => F.depth i ≤ F.depth u ∧ F.depth i ≤ F.depth v ∧ F.arc u v

def block (F : Forest V) (i j : V) : Prop := F.reach i i j ∧ F.reach i j i

omit [DecidableEq V] [Fintype V] in
theorem block_iff (F : Forest V) {i u v : V} (h : F.reach i u v) (g : F.reach i v u) :
    F.block i u ↔ F.block i v :=
  ⟨fun a => ⟨a.1.trans h, g.trans a.2⟩,fun a => ⟨a.1.trans g,h.trans a.2⟩⟩

end Forest

/-- All input stubs of the residual are upper. The outward alternatives
encode the end of the gate trace. A path through a private passage cannot
be a final witness. The two outside uses never have to agree in number. -/
structure Low (p : Events) (S : Finset V) (x : Amount V) (F : Forest V) : Prop where
  outside : p.lowerIn → p.lowerOut
  marked : p.met → S.Nonempty
  nonneg : ∀ a, 0 ≤ x a
  closed : Closed x S
  localArc : ∀ i j, 0 < x (i,j) → F.arc i j
  inflow : ∀ i ∈ S, 0 < div x i → p.upperIn
  trace : ∀ i ∈ S, p.attached ∨ (∃ j ∈ S, div x j ≠ 0) ∨
    (∃ j ∈ S, F.depth j < F.depth i) ∨
    ∃ u ∈ S, ∃ v, 0 < x (u,v) ∧ ¬(F.block i u ↔ F.block i v)

theorem Low.valid {p : Events} {F : Forest V} (h : Low p S x F) : Valid p := by
  refine ⟨h.outside, fun hm => ?_⟩
  by_contra ha
  have hb := h.closed.balance h.nonneg (fun i hi =>
    le_of_not_gt fun hp => ha (.inr (h.inflow i hi hp)))
  obtain ⟨i,hi,hmin⟩ := exists_min_image S F.depth (h.marked hm)
  rcases h.trace i hi with a|⟨j,hj,b⟩|⟨j,hj,c⟩|⟨u,hu,v,he,neq⟩
  · exact ha a
  · exact b (hb j hj)
  · exact c.not_ge (hmin j hj)
  apply neq
  have step {a b : V} (hab : Subtree.edge x S a b) : F.reach i a b :=
    .single ⟨hmin a hab.1,hmin b hab.2.1,h.localArc a b hab.2.2⟩
  apply F.block_iff (step ⟨hu,(h.closed _ _ he).mp hu,he⟩)
  have hr := h.closed.return_path h.nonneg hb hu he
  have trans {a b} (r : ReflTransGen (Subtree.edge x S) a b) : F.reach i a b := by
    induction r with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (step e)
  exact trans hr

end ATSP.Attachment
