/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Machine.RuntimeIteration
public import ATSP.Machine.RuntimeSets
public import ATSP.Reduction.Polynomial
public import ATSP.Runtime.MetricTape

/-! # Encoded witnesses in the prescribed-path dynamic program

An entry stores its vertex set in canonical order and the actual directed
walks, with the starting vertex kept separately. We never need to enumerate
the full power set. All costs are read from the original row-major matrix
and recomputed by summing binary rationals along the stored arcs. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

abbrev Key := List ℕ × List (ℕ × ℕ)
abbrev Leg := ℕ × List ℕ
abbrev Row := List ℕ × List Leg

variable {m : ℕ}

def label (m : ℕ) : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
def port (p : Fin m × Fin m) : ℕ × ℕ := (p.1.val,p.2.val)
def key (k : State (Fin m)) : Key := (pack (label m) k.1,k.2.map port)
def leg (p : Piece (Fin m)) : Leg := (p.start.val,p.tail.map Fin.val)
def row (v : Entry (Fin m)) : Row := (pack (label m) v.group,v.walks.map leg)

theorem port_inj : Function.Injective (port (m := m)) := by
  intro i j h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem key_inj : Function.Injective (key (m := m)) := by
  intro i j h
  exact Prod.ext ((pack _).injective (congrArg Prod.fst h))
    ((List.map_injective_iff.mpr port_inj) (congrArg Prod.snd h))

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))}
    {i j : ∀ x, Fin (n x)} {l : ∀ x, List (Fin (n x))}
    {p : ∀ x, Piece (Fin (n x))} {v : ∀ x, Entry (Fin (n x))}

theorem matrix_read (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hi : Runs e (fun x => (i x).val)) (hj : Runs e (fun x => (j x).val)) :
    Runs e (fun x => (c x).cost (i x) (j x)) :=
  ((hc.atIndex ((hi.times hn).plus hj)).getD (.const 0)).congr fun x => by
    rw [MetricTape.read]; rfl

theorem short (hs : Runs e (fun x => (i x).val)) (ht : Runs e (fun x => (j x).val))
    (hl : Runs e (fun x => (l x).map Fin.val)) :
    Runs e (fun x => (shortcut (i x) (j x) (l x)).map Fin.val) := by
  have hh : Scan e l (fun _ z => z.val) := hl
  have hf := hh.filter (fun x z => decide (z ≠ i x ∧ z ≠ j x)) (by
    let a := Runs.item l e (fun _ z => z.val)
    exact ((a.equal hs.capture).compl.conj (a.equal ht.capture).compl).congr
      fun u => by simp [Fin.val_inj])
  exact (Runs.dedup hf).congr fun _ =>
    List.dedup_map_of_injective Fin.val_injective _

theorem stop_eq (p : Piece (Fin m)) :
    (leg p).2.reverse.headD (leg p).1 = p.stop.val := by
  rcases p with ⟨s,t⟩
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t v _ => simp [leg,Piece.stop,Piece.finish_last]

theorem stop_time (hp : Runs e (fun x => leg (p x))) :
    Runs e (fun x => (p x).stop.val) :=
  (hp.snd.reverse.headD hp.fst).congr fun _ => stop_eq _

theorem slim_time (hp : Runs e (fun x => leg (p x))) :
    Runs e (fun x => leg (p x).slim) := by
  have ht := stop_time hp
  exact (hp.fst.pair ((short hp.fst ht hp.snd).append ht.single)).congr
    fun _ => by simp only [leg,Piece.slim,List.map_append,List.map_cons,List.map_nil]

theorem slim_entry (hv : Runs e (fun x => row (v x))) :
    Runs e (fun x => row (v x).slim) := by
  have hw : Scan e (fun x => (v x).walks) (fun _ => leg) := hv.snd
  exact hv.fst.pair (hw.mapTo (fun _ => Piece.slim) (fun _ => leg)
    (slim_time (Runs.item _ _ _)))

theorem passes (hv : Runs e (fun x => row (v x))) {k : ∀ x, State (Fin (n x))}
    (hk : Runs e (fun x => key (k x))) :
    Runs e (fun x => decide ((v x).Fits (k x))) := by
  have hw : Scan e (fun x => (v x).walks) (fun _ => leg) := hv.snd
  have hport : Scan e (fun x => ports (v x).walks) (fun _ => port) :=
    hw.mapTo (fun _ => Piece.ends) (fun _ => port) (by
      have h := Runs.item (fun x => (v x).walks) e (fun _ => leg)
      exact h.fst.pair (stop_time h))
  have htrace : Scan e (fun x => trace (v x).walks) (fun _ z => z.val) :=
    hw.bind (fun _ => Piece.visits) (fun _ z => z.val) (by
      have h := Runs.item (fun x => (v x).walks) e (fun _ => leg)
      exact h.fst.cons h.snd)
  have hg : HasSet e (fun x => label (n x)) (fun x => (v x).group) := hv.fst
  have hcover := hg.subset (htrace.toSet (a := fun x => label (n x)))
  have heq : Runs e (fun x => decide ((v x).key = k x)) :=
    (Runs.equal (f := fun x => key (v x).key) (hv.fst.pair hport) hk).congr
      fun _ => by simp only [key_inj.eq_iff]
  apply (heq.conj hcover).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Entry.Fits,Covers,Finset.subset_iff,List.mem_toFinset]

theorem route_zip (s : Fin m) (t : List (Fin m)) :
    (route s t).map port = (s.val :: t.map Fin.val).zip (t.map Fin.val) := by
  induction t generalizing s with
  | nil => rfl
  | cons i l ih =>
    change port (s,i) :: (route i l).map port =
      (s.val,i.val) :: (i.val :: l.map Fin.val).zip (l.map Fin.val)
    rw [ih]; rfl

theorem cost_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hv : Runs e (fun x => row (v x))) :
    Runs e (fun x => bill (c x) (v x).walks) := by
  have hw : Scan e (fun x => (v x).walks) (fun _ => leg) := hv.snd
  have ha : Scan e (fun x => arcs (v x).walks) (fun _ => port) :=
    hw.bind (fun _ p => route p.start p.tail) (fun _ => port) (by
      have h := Runs.item (fun x => (v x).walks) e (fun _ => leg)
      exact ((h.fst.cons h.snd).zip h.snd).congr fun _ => (route_zip _ _).symm)
  have h := Runs.item (fun x => arcs (v x).walks) e (fun _ => port)
  exact (ha.map (fun x p => (c x).cost p.1 p.2)
    (matrix_read hn.capture hc.capture h.fst h.snd)).sum.congr fun _ => (bill_toll _ _).symm

end ATSP.Runtime.DP
