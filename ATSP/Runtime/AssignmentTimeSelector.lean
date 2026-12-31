/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeRequest

/-! # The successor and predecessor of a vertex in the selected assignment -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Halving
open ATSP.Machine Assignment

@[instance_reducible] def order (m : ℕ) := BoxLP.Order.ofList (List.finRange m) (fun i => List.mem_finRange i)

def pick {m : ℕ} (c : DirectedMetric (Fin m)) := selector (order m) c

theorem order_items (m : ℕ) : (order m).items = List.finRange m :=
  List.dedup_eq_self.mpr (List.nodup_finRange _)

theorem order_rank {m : ℕ} (i : Fin m) : (order m).rank i = i.val := by
  have he := (order m).numbering.symm_apply_apply i
  have h : (order m).items[(order m).rank i]? = some i :=
    (List.getElem?_eq_getElem (show (order m).rank i < (order m).items.length from
      ((order m).numbering i).isLt)).trans (congrArg some he)
  rw [order_items] at h
  have hk : (order m).rank i < m := by
    have hh : (order m).rank i < (order m).items.length := ((order m).numbering i).isLt
    rw [order_items,List.length_finRange] at hh
    exact hh
  simpa [List.getElem?_eq_getElem (show (order m).rank i < (List.finRange m).length by
    simpa using hk),Fin.ext_iff] using h

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))} {A : ∀ x, Finset (Fin (n x))} {i : ∀ x, A x}

theorem order_time (hn : Runs e n) (ha : HasSet e (fun x => DP.label (n x)) A) :
    Scan e (fun x => ((order (n x)).restrict (A x)).items) (fun _ => tag) := by
  let l := fun x => List.finRange (n x)
  have hs : Scan e (fun x => (l x).filter (fun j => decide (j ∈ A x))) (fun _ => Fin.val) := (DP.fin_range hn).filter (fun x j => decide (j ∈ A x))
    (HasSet.mem (Ω := Cursor l) (a := fun u => DP.label (n u.w)) (s := fun u => A u.w)
      (i := fun u => u.item) ha.capture (Runs.item _ _ _))
  apply Runs.congr hs
  intro x
  simp only [BoxLP.Order.restrict,order_items]
  exact (List.attachWith_map_val (f := Fin.val) (p := fun j => j ∈ A x)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)).symm

theorem scan_time {o : ∀ x, BoxLP.Order (A x)} {w : ∀ x, A x → ℚ}
    (ho : Scan e (fun x => (o x).items) (fun _ => tag))
    (hi : Runs e (fun x => tag (i x)))
    (hw : Runs (read (fun x => (o x).items) e (fun _ => tag))
      (fun u => w u.w u.item)) :
    Runs e (fun x => tag (scan (o x) (w x) (i x))) := by
  have ht := ho.filter (fun x j => decide (w x j = 1)) (hw.equal (.const 1))
  apply ((Runs.atIndex ht (.const 0)).getD hi).congr
  intro x
  rw [← List.head?_eq_getElem?,List.head?_map,List.head?_filter,scan]
  cases (o x).items.find? (fun j => decide (w x j = 1)) <;> rfl

theorem successor_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (ha : HasSet e (fun x => DP.label (n x)) A) (h : ∀ x, 2 ≤ (A x).card)
    (hi : Runs e (fun x => tag (i x))) :
    Runs e (fun x => tag ((pick (c x)).get (A x) (h x) (i x))) := by
  have ho := order_time hn ha
  let l := fun x => ((order (n x)).restrict (A x)).items
  apply Runs.congr (scan_time (i := i) (o := fun x => (order (n x)).restrict (A x))
    (w := fun x j => z (c x) ((order (n x)).restrict (A x)) (h x) (i x) j)
    ho hi (z_time (Ω := Cursor l) (o := fun u => (order (n u.w)).restrict (A u.w))
      (i := fun u => i u.w) (j := fun u => u.item)
      hn.capture hc.capture (Runs.capture ho) (fun u => h u.w) hi.capture (Runs.item _ _ _)))
  intro x
  rfl

theorem predecessor_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (ha : HasSet e (fun x => DP.label (n x)) A) (h : ∀ x, 2 ≤ (A x).card)
    (hi : Runs e (fun x => tag (i x))) :
    Runs e (fun x => tag (((pick (c x)).get (A x) (h x)).symm (i x))) := by
  have ho := order_time hn ha
  let l := fun x => ((order (n x)).restrict (A x)).items
  apply Runs.congr (scan_time (i := i) (o := fun x => (order (n x)).restrict (A x))
    (w := fun x j => z (c x) ((order (n x)).restrict (A x)) (h x) j (i x))
    ho hi (z_time (Ω := Cursor l) (o := fun u => (order (n u.w)).restrict (A u.w))
      (i := fun u => u.item) (j := fun u => i u.w)
      hn.capture hc.capture (Runs.capture ho) (fun u => h u.w) (Runs.item _ _ _) hi.capture))
  intro x
  rfl

end ATSP.Runtime.Halving
