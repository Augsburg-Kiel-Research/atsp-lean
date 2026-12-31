/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Repair
public import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith

/-!
# Joining profiles at a binary split

Order the child pieces and decide at each boundary whether to insert
one arc and fuse consecutive pieces. Substitution of a cheaper solution
with the same ordered endpoints leaves every joining charge unchanged.
-/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*}

inductive Join : List (Piece V) → List (Piece V) → Prop where
  | nil : Join [] []
  | keep (p : Piece V) {ps qs} : Join ps qs → Join (p::ps) (p::qs)
  | fuse (p : Piece V) {ps q qs} : Join ps (q::qs) → Join (p::ps) (p.link q::qs)

def attach (p : Piece V) : List (Piece V) → List (Piece V)
  | [] => [p]
  | q::qs => p.link q :: qs

def joins : List (Piece V) → List (List (Piece V))
  | [] => [[]]
  | p::ps => (joins ps).flatMap (fun qs => [p::qs,attach p qs])

variable {ps qs : List (Piece V)}

theorem Join.mem (h : Join ps qs) : qs ∈ joins ps := by
  induction h with
  | nil => exact List.mem_cons_self
  | keep p _ ih => exact List.mem_flatMap.mpr ⟨_,ih,List.mem_cons_self⟩
  | fuse p _ ih => exact List.mem_flatMap.mpr ⟨_,ih,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem join_of_mem (h : qs ∈ joins ps) : Join ps qs := by
  induction ps generalizing qs with
  | nil =>
    simp [joins] at h
    exact h.symm ▸ Join.nil
  | cons p ps ih =>
    rw [joins,List.mem_flatMap] at h
    obtain ⟨zs,hz,hq⟩ := h
    have hj := ih hz
    rcases List.mem_cons.mp hq with rfl|h'
    · exact .keep _ hj
    obtain rfl := List.mem_singleton.mp h'
    cases zs with
    | nil => exact .keep _ hj
    | cons => exact .fuse _ hj

theorem Join.trace_eq (h : Join ps qs) : trace qs = trace ps := by
  induction h with
  | nil => rfl
  | keep p _ ih => rw [trace_cons p,ih,trace_cons p]
  | fuse p _ ih =>
    rw [trace_cons,Piece.visits_link,List.append_assoc,trace_cons p]
    exact congrArg (p.visits ++ ·) ih

theorem Join.bill_le (c : DirectedMetric V) (h : Join ps qs) : bill c ps ≤ bill c qs := by
  induction h with
  | nil => exact le_rfl
  | keep p _ ih => rw [bill_cons,bill_cons c p]; exact add_le_add_right ih _
  | @fuse p ps q qs _ ih =>
    rw [bill_cons c p,bill_cons c (p.link q),Piece.cost_link]
    rw [bill_cons] at ih
    linarith only [ih,c.nonneg p.stop q.start]

theorem Join.replace (c : DirectedMetric V) (h : Join ps qs) {rs : List (Piece V)}
    (hp : ports rs = ports ps) :
    ∃ zs, Join rs zs ∧ ports zs = ports qs ∧ bill c zs - bill c rs = bill c qs - bill c ps := by
  induction h generalizing rs with
  | nil =>
    simp [ports] at hp
    subst rs
    exact ⟨[],.nil,rfl,rfl⟩
  | @keep p ps qs _ ih =>
    cases rs with
    | nil => simp [ports] at hp
    | cons r rs =>
      rw [ports_cons r,ports_cons p,List.cons.injEq] at hp
      obtain ⟨zs,hj,he,hc⟩ := ih hp.2
      refine ⟨_,.keep r hj,?_,?_⟩
      · rw [ports_cons r,ports_cons p,hp.1,he]
      · simp only [bill_cons]
        linarith only [hc]
  | @fuse p ps q qs _ ih =>
    cases rs with
    | nil => simp [ports] at hp
    | cons r rs =>
      rw [ports_cons r,ports_cons p,List.cons.injEq] at hp
      obtain ⟨zs,hj,he,hc⟩ := ih hp.2
      cases zs with
      | nil => simp [ports] at he
      | cons z zs =>
        rw [ports_cons z,ports_cons q,List.cons.injEq] at he
        have hse := congrArg Prod.fst hp.1
        have hte := congrArg Prod.snd hp.1
        have hsf := congrArg Prod.fst he.1
        have htf := congrArg Prod.snd he.1
        simp only [Piece.ends] at hse hte hsf htf
        refine ⟨_,.fuse r hj,?_,?_⟩
        · rw [ports_cons (r.link z),ports_cons (p.link q),he.2]
          simp only [Piece.ends,Piece.stop_link]
          exact congrArg (· :: ports qs) (Prod.ext hse htf)
        · rw [bill_cons c z,bill_cons c q] at hc
          rw [bill_cons c (r.link z),bill_cons c (p.link q),Piece.cost_link,Piece.cost_link,
            bill_cons c r,bill_cons c p,hte,hsf]
          linarith only [hc]

theorem Join.append {xs ys : List (Piece V)} (h : Join ps qs) (k : Join xs ys) :
    Join (ps++xs) (qs++ys) := by
  induction h with
  | nil => exact k
  | keep p _ ih => exact .keep p ih
  | fuse p _ ih => exact .fuse p ih

theorem joins_length (ps : List (Piece V)) : (joins ps).length = 2^ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hh (ws : List (List (Piece V))) :
        (ws.flatMap fun qs => [p::qs,attach p qs]).length = ws.length*2 := by
      induction ws with
      | nil => rfl
      | cons q qs hj =>
        rw [List.flatMap_cons,List.length_append,hj,List.length_cons]
        simp only [List.length_cons,List.length_nil]
        omega
    rw [joins,hh,ih,List.length_cons,pow_succ]

end ATSP.Reduction
