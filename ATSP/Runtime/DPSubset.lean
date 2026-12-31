/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPRelabel
public import ATSP.Runtime.DPTable

/-! # Uniform time for restricting the metric, solving and lifting the tour -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

open Turing.MultiTapeTM

variable {m : ℕ}

theorem indexed_labels (U : Finset (Fin m)) :
    (List.finRange (labels U).length).map (fun i => (number U i).val) = labels U := by
  apply List.ext_getElem
  · simp
  · intro i _ h
    rw [List.getElem_map,List.getElem_finRange]
    rfl

theorem induced_entries (c : DirectedMetric (Fin m)) (U : Finset (Fin m)) :
    MetricTape.entries (induced c U) =
      (labels U).flatMap fun i => (labels U).map (c.cost i) := by
  have hh : ∀ l : List (Fin m), l = labels U →
      MetricTape.entries (induced c U) = l.flatMap fun i => l.map (c.cost i) := by
    intro l he
    rw [he.trans (indexed_labels U).symm]
    simp only [MetricTape.entries,List.flatMap_map,List.map_map,Function.comp_def,induced]
  exact hh _ rfl

theorem at_label (U : Finset (Fin m)) (i : Fin (labels U).length) :
    ((pack (label m) U)[i.val]?).getD 0 = (number U i).val.val := by
  change (((labels U).map Fin.val)[i.val]?).getD 0 = _
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

theorem idx_map (s : Fin m) (l : List (Fin m)) : (l.map Fin.val).idxOf s.val = l.idxOf s := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    simp only [beq_iff_eq,Fin.val_inj]

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))} {U : ∀ x, Finset (Fin (n x))}
    {i : ∀ x, Fin (n x)} {tour : Tours}

theorem induced_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hs : HasSet e (fun x => label (n x)) U) :
    Runs e (fun x => MetricTape.entries (induced (c x) (U x))) := by
  let l := fun x => labels (U x)
  have hl : Scan e l (fun _ => Fin.val) := hs
  have ha := Runs.item l e (fun _ => Fin.val)
  have hm : Scan (read l e (fun _ => Fin.val)) (fun u => l u.w) (fun _ => Fin.val) :=
    Runs.capture hl
  have hm' := hm.map (fun u j => (c u.w).cost u.item j) (by
    let d := read l e (fun _ => Fin.val)
    have h1 : Runs d (fun u => n u.w) := hn.capture
    have h2 : Runs d (fun u => MetricTape.entries (c u.w)) := hc.capture
    exact matrix_read h1.capture h2.capture ha.capture (Runs.item _ _ _))
  exact (hl.flatMap (fun x i => (l x).map ((c x).cost i)) hm').congr fun _ =>
    (induced_entries _ _).symm

theorem restrict_valid (ht : TourTime tour) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hs : HasSet e (fun x => label (n x)) U) (hi : Runs e (fun x => (i x).val))
    (ok : ∀ x, i x ∈ U x) :
    Runs e (fun x => (embed (restrict tour (n x) (c x)) (U x) (i x)).map Fin.val) := by
  let r := fun x => (number (U x)).symm ⟨i x,ok x⟩
  let visits := fun x => tour _ (induced (c x) (U x)) (r x)
  have hlen : Runs e (fun x => (labels (U x)).length) := Scan.count hs.scan
  have hidx : Runs e (fun x => (r x).val) :=
    ((Runs.pair hs hi).call (ComputableInPolyTime.idxOf code)).congr fun _ => idx_map _ _
  obtain ⟨_,hg,he⟩ := ht
  have hvisit : Scan e visits (fun _ => Fin.val) :=
    ((hlen.pair ((induced_time hn hc hs).pair hidx)).call hg).congr fun _ => he _ _ _
  have hout := hvisit.map (fun x j => (number (U x) j).val.val) (by
    have hq : Runs (read visits e (fun _ => Fin.val))
        (fun u => pack (label (n u.w)) (U u.w)) := hs.capture
    exact ((hq.atIndex (Runs.item _ _ _)).getD (.const 0)).congr fun _ => at_label _ _)
  apply hout.congr
  intro x
  rw [Reduction.embed,dite_eq_left (ok x),restrict,List.map_map,List.map_map]
  rfl

theorem restrict_time (ht : TourTime tour) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hs : HasSet e (fun x => label (n x)) U) (hi : Runs e (fun x => (i x).val)) :
    Runs e (fun x => (embed (restrict tour (n x) (c x)) (U x) (i x)).map Fin.val) := by
  apply Runs.split (hs.mem (i := i) hi)
  · exact restrict_valid ht (hn.reindex Subtype.val) (hc.reindex Subtype.val)
      (U := fun x : {x // i x ∈ U x} => U x.val) (hs.reindex Subtype.val) (hi.reindex Subtype.val)
      (fun x => x.property)
  · exact (Runs.const []).congr fun x => by rw [Reduction.embed,dite_eq_right x.property]; rfl

structure Query where
  size : ℕ
  matrix : DirectedMetric (Fin size)
  group : Finset (Fin size)
  root : Fin size

def request (q : Query) : Request :=
  (q.size,MetricTape.entries q.matrix,pack (label q.size) q.group,q.root.val)

theorem subtime (ht : TourTime tour) : Subtime (restrict tour) := by
  have h := Runs.input request
  obtain ⟨g,hg,he⟩ := restrict_time ht (n := Query.size) (c := Query.matrix)
    (U := Query.group) (i := Query.root) h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd
  exact ⟨g,hg,fun m d S r => he ⟨m,d,S,r⟩⟩

end ATSP.Runtime.DP
