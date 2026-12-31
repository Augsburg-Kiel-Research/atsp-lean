/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SeedRoutes
public import ATSP.Runtime.OwnerTime

/-! # Enumerating nonempty contiguous subwalks in order -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000
@[expose] public section
namespace ATSP.Runtime.SeedRoutes
open ATSP.Machine Pricing Reach

def routeCode {n : ℕ} (w : Fin n × List (Fin n)) : ℕ × List ℕ :=
  (w.1.val,w.2.map Fin.val)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ t, List (Fin (n t))}

private theorem tails_time (ho : HasOrder e L) :
    Scan e (fun t => (L t).tails) (fun _ q => q.map Fin.val) := by
  refine (((Scan.count ho).plus (.const 1)).range.select
    (fun t j => ((L t).drop j).map Fin.val) ?_).congr ?_
  · exact Scan.drop (e := read (fun t => List.range ((L t).length + 1)) e (fun _ i => i))
      (a := fun u => vertex (n u.w)) (l := fun u => L u.w)
      ho.capture Runs.slot
  · intro t
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp

private theorem inits_time (ho : HasOrder e L) :
    Scan e (fun t => (L t).inits) (fun _ q => q.map Fin.val) := by
  refine (((Scan.count ho).plus (.const 1)).range.select
    (fun t j => ((L t).take j).map Fin.val) ?_).congr ?_
  · exact Scan.take (e := read (fun t => List.range ((L t).length + 1)) e (fun _ i => i))
      (a := fun u => vertex (n u.w)) (l := fun u => L u.w)
      ho.capture Runs.slot
  · intro t
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp

private theorem keep_nonempty {m : ℕ} (l : List (List (Fin m))) :
    ((l.map (List.map Fin.val)).filter fun q => !(decide (q = []))).map
      (fun q => (q.headD 0,q.tail)) =
      (l.filterMap asWalk).map routeCode := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i <;> simp only [List.map_cons,List.map_nil,List.filter_cons,
      decide_true,Bool.not_true,Bool.false_eq_true,ite_false,List.filterMap_cons,asWalk,
      reduceCtorEq,decide_false,Bool.not_false,ite_true,ih]
    rfl

private theorem initial_pieces_time (ho : HasOrder e L) :
    Scan e (fun t => (L t).inits.filterMap asWalk) (fun _ => routeCode) := by
  have kept := Runs.keep (inits_time ho) (fun _ q => !(decide (q = [])))
    (Runs.slot.equal (.const [])).negBool
  exact (kept.select (fun _ q => (q.headD 0,q.tail))
    ((Runs.slot.headD (.const 0)).pair Runs.slot.tail)).congr fun _ => keep_nonempty _

theorem pieces_time (ho : HasOrder e L) :
    Scan e (fun t => pieces (L t)) (fun _ => routeCode) :=
  (tails_time ho).bind (J := fun t => Fin (n t) × List (Fin (n t)))
    (fun _ q => q.inits.filterMap asWalk) (fun _ => routeCode)
    (initial_pieces_time (e := read (fun t => (L t).tails) e (fun _ q => q.map Fin.val))
      (L := fun u => u.item) (Runs.item _ _ _))

end ATSP.Runtime.SeedRoutes
