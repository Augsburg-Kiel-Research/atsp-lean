/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Glue
import Mathlib.Tactic.Linarith

/-! # Enumerating every interleaving and gluing of two child profiles -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} {ps qs xs ys : List (Piece V)}

def Split (ps xs ys : List (Piece V)) : Prop :=
  ∃ zs, zs.Perm (xs++ys) ∧ Join zs ps

def splices (xs ys : List (Piece V)) := (xs++ys).permutations.flatMap joins

theorem mem_splices : ps ∈ splices xs ys ↔ Split ps xs ys := by
  constructor
  · intro h
    obtain ⟨zs,hp,hj⟩ := List.mem_flatMap.mp h
    exact ⟨zs,List.mem_permutations.mp hp,join_of_mem hj⟩
  · rintro ⟨zs,hp,hj⟩
    exact List.mem_flatMap.mpr ⟨zs,List.mem_permutations.mpr hp,hj.mem⟩

theorem splice_count (xs ys : List (Piece V)) :
    (splices xs ys).length = (xs.length + ys.length).factorial * 2^(xs.length + ys.length) := by
  have hh (ws : List (List (Piece V))) (hp : ∀ zs ∈ ws, zs.Perm (xs++ys)) :
      (ws.flatMap joins).length = ws.length * 2^(xs.length + ys.length) := by
    induction ws with
    | nil => simp
    | cons z zs ih =>
      rw [List.forall_mem_cons] at hp
      rw [List.flatMap_cons,List.length_append,joins_length,hp.1.length_eq,List.length_append,
        ih hp.2,List.length_cons,Nat.succ_mul,add_comm]
  unfold splices
  rw [hh _ (fun _ hz => List.mem_permutations.mp hz),List.length_permutations,List.length_append]

theorem perm_bill (c : DirectedMetric V) (h : ps.Perm qs) : bill c ps = bill c qs :=
  (h.map (Piece.cost c)).sum_eq

theorem perm_trace (h : ps.Perm qs) : (trace ps).Perm (trace qs) :=
  h.flatMap (fun _ _ => List.Perm.refl _)

theorem rearrange {es : List (V × V)} (h : (ports ps).Perm es) :
    ∃ qs, qs.Perm ps ∧ ports qs = es := by
  induction es generalizing ps with
  | nil =>
    have he := h.eq_nil
    simp [ports] at he
    subst ps
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons e es ih =>
    have hm : e ∈ ports ps := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hp
    have hh : (xs ++ p::ys).Perm (p :: (xs++ys)) := List.perm_middle
    have hs : (ports (p::(xs++ys))).Perm (p.ends::es) :=
      (hh.symm.map Piece.ends).trans h
    rw [ports_cons] at hs
    obtain ⟨qs,hq,he⟩ := ih hs.cons_inv
    exact ⟨p::qs,(hq.cons p).trans hh.symm,by rw [ports_cons,he]⟩

theorem Split.bill_le (c : DirectedMetric V) (h : Split ps xs ys) :
    bill c xs + bill c ys ≤ bill c ps := by
  obtain ⟨zs,hz,hj⟩ := h
  rw [← bill_append,← perm_bill c hz]
  exact hj.bill_le c

theorem Split.trace_perm (h : Split ps xs ys) : (trace ps).Perm (trace xs ++ trace ys) := by
  obtain ⟨zs,hz,hj⟩ := h
  rw [hj.trace_eq,← trace_append]
  exact perm_trace hz

theorem Split.covers [DecidableEq V] {A B : Finset V} (h : Split ps xs ys)
    (hx : Covers A xs) (hy : Covers B ys) : Covers (A ∪ B) ps := by
  intro i hi
  exact h.trace_perm.mem_iff.mpr (List.mem_append.mpr
    ((Finset.mem_union.mp hi).imp (hx i) (hy i)))

theorem Split.substitute (c : DirectedMetric V) (h : Split ps xs ys)
    {xs' ys' : List (Piece V)} (hx : ports xs' = ports xs) (hy : ports ys' = ports ys) :
    ∃ qs ∈ splices xs' ys', ports qs = ports ps ∧
      bill c qs - (bill c xs' + bill c ys') = bill c ps - (bill c xs + bill c ys) := by
  obtain ⟨zs,hz,hj⟩ := h
  have hp : (ports (xs'++ys')).Perm (ports zs) := by
    rw [ports_append,hx,hy,← ports_append]
    exact hz.symm.map Piece.ends
  obtain ⟨zs',hp',he⟩ := rearrange hp
  obtain ⟨qs,hq,hh,hc⟩ := hj.replace c he
  rw [perm_bill c hp',perm_bill c hz,bill_append,bill_append] at hc
  exact ⟨qs,mem_splices.mpr ⟨_,hp',hq⟩,hh,hc⟩

end ATSP.Reduction
