/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPLeaves
public import ATSP.Runtime.DPPrune
public import ATSP.Runtime.DPSplice

/-! # Polynomial space per layer and polynomial time for the complete table

Only lists of walks and sets persist between rounds. All temporary bills
are recomputed in binary in the transition; none is carried into a new row. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

variable {m B : ℕ}

theorem vertices_bits (l : List (Fin m)) {k : ℕ} (h : l.length ≤ k) :
    bits (l.map Fin.val) ≤ k * (2*m+1) :=
  bits_map h fun i _ => (bits_nat i.val).le.trans i.isLt.le

theorem packed_bits (s : Finset (Fin m)) : bits (pack (label m) s) ≤ m * (2*m+1) := by
  apply vertices_bits (ordered (label m) s)
  rw [ordered_length]
  simpa only [Fintype.card_fin] using s.card_le_univ

theorem tail_bound {p : Piece (Fin m)} {l : List (Piece (Fin m))} (h : p ∈ l) :
    p.tail.length ≤ (trace l).length := by
  obtain ⟨a,d,rfl⟩ := List.append_of_mem h
  rw [trace_append,trace_cons,List.length_append,List.length_append,Piece.visits,
    List.length_cons]
  omega

def rowBound (m B : ℕ) :=
  2 * (m * (2*m+1)) + 1 + B * (2 * (2*m + 1 + B*(m+2) * (2*m+1)) + 1)

theorem table_width {keys : List (State (Fin m))} {c : DirectedMetric (Fin m)}
    {solve : Finset (Fin m) → Fin m → List (Fin m)} {r : ℕ} {v : Entry (Fin m)}
    (hw : ∀ k ∈ keys, k.2.length ≤ B) (h : v ∈ table c solve keys r) :
    v.walks.length ≤ B := by
  simpa only [Entry.key,ports,List.length_map] using hw _ (table_fits h).1

theorem row_bits {keys : List (State (Fin m))} {c : DirectedMetric (Fin m)}
    {solve : Finset (Fin m) → Fin m → List (Fin m)} {r : ℕ} {v : Entry (Fin m)}
    (hw : ∀ k ∈ keys, k.2.length ≤ B) (h : v ∈ table c solve keys r) :
    bits (row v) ≤ rowBound m B := by
  have hh := table_width hw h
  have ht : (trace v.walks).length ≤ B*(m+2) := by
    have hc : (trace v.walks).length ≤ v.walks.length*(Fintype.card (Fin m)+2) := by
      cases r <;> rw [table] at h <;> exact prune_size h
    rw [Fintype.card_fin] at hc
    exact hc.trans (Nat.mul_le_mul_right _ hh)
  rw [row,bits_pair,rowBound]
  refine Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (packed_bits _)))
    (bits_map hh ?_)
  intro p hp
  rw [leg,bits_pair,bits_nat]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ p.start.isLt.le))
    (vertices_bits _ ((tail_bound hp).trans ht))

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))} {sub : Parts}
    {keys : ∀ x, List (State (Fin (n x)))}

theorem row_bound_time (hn : Runs e n) (B : ℕ) :
    Runs e (fun x => rowBound (n x) B) := by
  have h := ((Runs.const 2).times hn).plus (.const 1)
  have h' := h.plus (((Runs.const B).times (hn.plus (.const 2))).times h)
  exact ((((Runs.const 2).times (hn.times h)).plus (.const 1))).plus
    ((Runs.const B).times (((Runs.const 2).times h').plus (.const 1)))

theorem table_time (ht : Subtime sub) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x))) (hk : Scan e keys (fun _ => key))
    (hw : ∀ x, ∀ k ∈ keys x, k.2.length ≤ B) :
    Scan e (fun x => table (c x) (embed (sub (n x) (c x))) (keys x) (n x))
      (fun _ => row) := by
  let t := fun x j => table (c x) (embed (sub (n x) (c x))) (keys x) j
  let s := fun x j => (t x j).map row
  let z := iterInput e n s
  have hb := Scan.count hk |>.times (((Runs.const 2).times
    (row_bound_time hn B)).plus (.const 1))
  have hl := leaves_time ht hn hc hk
  refine hn.iter s (prune_time hn hc hk hl) ?_ hb.bound ?_
  · have old : Scan z (fun u => t u.w u.i) (fun _ => row) := Runs.prev
    have add := layer_time old (fun u _ hv => table_width (hw u.w) hv)
    have leaves' : Scan z
        (fun u => leaves (embed (sub (n u.w) (c u.w))) (keys u.w)) (fun _ => row) :=
      Runs.outer hl
    have keys' : Scan z (fun u => keys u.w) (fun _ => key) := Runs.outer hk
    exact prune_time hn.outer hc.outer keys' (leaves'.append add)
  · intro x r _
    exact bits_map table_length fun _ hv => row_bits (hw x) hv

theorem fin_range (hn : Runs e n) :
    Scan e (fun x => List.finRange (n x)) (fun _ => Fin.val) := by
  apply hn.range.congr
  intro x
  apply List.ext_getElem <;> simp

theorem full_set (hn : Runs e n) :
    HasSet e (fun x => label (n x)) (fun _ => Finset.univ) := by
  apply ((fin_range hn).toSet (a := fun x => label (n x))).congr
  intro x
  apply congrArg (pack _)
  ext
  simp

theorem step_time (ht : Subtime sub) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x)))
    {b : Ω → ℕ} (hb : Runs e b) (hB : ∀ x, b x ≤ B)
    {s t : ∀ x, Fin (n x)} {l : ∀ x, List (Fin (n x))}
    (hs : Runs e (fun x => (s x).val)) (hu : Runs e (fun x => (t x).val))
    (hl : Runs e (fun x => (l x).map Fin.val)) :
    Runs e (fun x => (step (c x) (embed (sub (n x) (c x))) (b x) (s x) (t x) (l x)).map
      Fin.val) := by
  have hv : Runs e (fun x => (full (s x) (t x) (l x)).visits.map Fin.val) :=
    (hs.cons (hl.append hu.single)).congr fun _ =>
      by simp only [full,Piece.visits,List.map_cons,List.map_append,List.map_nil]
  have hk := states_time hv hb hB
  have htab := table_time ht hn hc hk
    (fun x _ h => (states_width h).trans (hB x))
  have root : Runs e (fun x => key (Finset.univ,[(s x,t x)])) :=
    (full_set hn).pair (hs.pair hu).single
  have hw := winner_time hn hc root htab
  simpa only [step,Fintype.card_fin] using extract_time hs hu hl hw

end ATSP.Runtime.DP
