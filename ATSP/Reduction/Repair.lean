/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Piece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repairing a leaf of the fragment tree

An ordered profile specifies the pairing of the starts and ends.
Insert one approximate tour at the first start and then take each
profile arc directly. The resulting pieces preserve all ordered endpoints
and collectively cover the part. This costs at most the bound in Lemma 11.
-/

@[expose] public section
namespace ATSP.Reduction

open ATSP.Network Cslib.Algorithms.Lean.TSP

variable {V : Type*} {c : DirectedMetric V} {U : Finset V}

def RangeBound (c : DirectedMetric V) (U : Finset V) (d : ℚ) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, c.cost i j ≤ d

def VisitsPart (U : Finset V) (s : V) (l : List V) : Prop := ∀ i ∈ U, i ∈ s::l

/-- An oracle for rooted tours, compared against every spanning closed
walk within its requested part. -/
def TourOracle (c : DirectedMetric V) (α : ℚ) (solve : Finset V → V → List V) : Prop :=
  ∀ U, ∀ s ∈ U, VisitsPart U s (solve U s) ∧
    ∀ l, VisitsPart U s l → (∀ i ∈ l, i ∈ U) →
      walkCost c.cost s (solve U s) s ≤ α * walkCost c.cost s l s

namespace Within

variable {p : Piece V} {ps : List (Piece V)}

theorem start (h : Within U (p::ps)) : p.start ∈ U :=
  h _ (List.mem_append_left _ p.start_mem)

theorem stop (h : Within U (p::ps)) : p.stop ∈ U :=
  h _ (List.mem_append_left _ p.stop_mem)

theorem tail (h : Within U (p::ps)) : Within U ps :=
  fun i hi => h i (List.mem_append_right _ hi)

theorem stitch (h : Within U (p::ps)) : (p.stitch ps).stop ∈ U :=
  h _ ((p.visits_stitch ps) ▸ (p.stitch ps).stop_mem)

end Within

theorem stitch_bound {p : Piece V} {ps : List (Piece V)} {d : ℚ}
    (hd : RangeBound c U d) (hw : Within U (p::ps)) :
    (p.stitch ps).cost c ≤ bill c (p::ps) + ps.length*d := by
  induction ps generalizing p with
  | nil => simp [Piece.stitch,bill]
  | cons q qs ih =>
    have he := hd _ hw.stop _ hw.tail.start
    rw [Piece.stitch,Piece.cost_link,Piece.stitch_start,bill_cons c p,List.length_cons,Nat.cast_succ]
    linarith only [he,ih hw.tail]

theorem closing_bound {p : Piece V} {ps : List (Piece V)} {d : ℚ}
    (hd : RangeBound c U d) (hw : Within U (p::ps)) :
    walkCost c.cost (p.stitch ps).start (p.stitch ps).tail (p.stitch ps).start ≤
      bill c (p::ps) + (p::ps).length*d := by
  have he := hd _ hw.stitch _ hw.start
  have hc := stitch_bound hd hw
  rw [← Piece.charge_last,Piece.charge_app,charge,charge,add_zero]
  change (p.stitch ps).cost c + c.cost (p.stitch ps).stop (p.stitch ps).start ≤ _
  rw [Piece.stitch_start,List.length_cons,Nat.cast_succ]
  linarith only [he,hc]

def attachTour (solve : Finset V → V → List V) (U : Finset V) (e : V × V) : Piece V :=
  ⟨e.1,solve U e.1 ++ [e.1,e.2]⟩

def repair (solve : Finset V → V → List V) (U : Finset V) :
    List (V × V) → List (Piece V)
  | [] => []
  | e::es => attachTour solve U e :: es.map Piece.direct

variable {α d : ℚ} {solve : Finset V → V → List V}

theorem attach_ends (e : V × V) : (attachTour solve U e).ends = e := by
  simp [attachTour,Piece.ends,Piece.stop,Piece.finish_app,finish]

theorem attach_cost (e : V × V) :
    (attachTour solve U e).cost c =
      walkCost c.cost e.1 (solve U e.1) e.1 + c.cost e.1 e.2 := by
  rw [← Piece.charge_last]
  simp [attachTour,Piece.cost,Piece.charge_app,charge,add_assoc]

theorem repair_ports (es : List (V × V)) : ports (repair solve U es) = es := by
  cases es with
  | nil => rfl
  | cons e es =>
    rw [repair,ports_cons,attach_ends]
    simp [ports,Function.comp_def,Piece.ends_direct]

theorem repair_covers (ho : TourOracle c α solve) {e : V × V} (hs : e.1 ∈ U)
    (es : List (V × V)) : Covers U (repair solve U (e::es)) := by
  intro i hi
  rw [repair,trace_cons]
  apply List.mem_append_left
  have hh := (ho U _ hs).1 _ hi
  simpa only [attachTour,Piece.visits,List.cons_append] using
    (List.mem_append_left [e.1,e.2] hh)

theorem direct_bound (hd : RangeBound c U d) {ps : List (Piece V)} (hw : Within U ps) :
    bill c ((ports ps).map Piece.direct) ≤ ps.length*d := by
  induction ps with
  | nil => simp [bill,ports]
  | cons p ps ih =>
    rw [ports_cons,List.map_cons,bill_cons,Piece.cost_direct,List.length_cons,Nat.cast_succ]
    have he := hd _ hw.start _ hw.stop
    change c.cost p.start p.stop + _ ≤ _
    linarith only [he,ih hw.tail]

theorem repair_bound (ho : TourOracle c α solve) (ha : 0 ≤ α) (hd : RangeBound c U d)
    {ps : List (Piece V)} (hw : Within U ps) (hc : Covers U ps) :
    bill c (repair solve U (ports ps)) ≤ α*bill c ps + (α+1)*ps.length*d := by
  cases ps with
  | nil => simp [repair,ports,bill]
  | cons p ps =>
    have hv : VisitsPart U (p.stitch ps).start (p.stitch ps).tail := by
      change ∀ i ∈ U, i ∈ (p.stitch ps).visits
      rw [Piece.visits_stitch]
      exact hc
    have hu : ∀ i ∈ (p.stitch ps).tail, i ∈ U := by
      intro i hi
      apply hw
      rw [← Piece.visits_stitch]
      exact List.mem_cons_of_mem _ hi
    have hm := (ho _ _ (show (p.stitch ps).start ∈ U from (p.stitch_start ps).symm ▸ hw.start)).2
      _ hv hu
    have ht := hm.trans (mul_le_mul_of_nonneg_left (closing_bound hd hw) ha)
    rw [Piece.stitch_start] at ht
    have hh := direct_bound hd hw
    rw [ports_cons,List.map_cons,bill_cons,Piece.cost_direct] at hh
    rw [ports_cons,repair,bill_cons,attach_cost]
    change walkCost c.cost p.start (solve U p.start) p.start + _ + _ ≤ _
    linarith only [ht,hh]

end ATSP.Reduction
