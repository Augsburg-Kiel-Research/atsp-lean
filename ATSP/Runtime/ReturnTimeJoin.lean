/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeSection

/-! # The joined plan selected from the two interval paths -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t v : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {L : ∀ u, Fin 2 → List (Fin (n u))}

theorem describe_time {a : ∀ u, Middle (x u) (v u)}
    (hl : Scan e (fun u => visits (a u)) (fun u => vertex (n u))) :
    Runs e (fun u => describe (a u)) := by
  have ha : Runs e (fun u => (a u).start.val.val) := (Runs.headD hl (.const 0)).congr
    fun _ => rfl
  have hb : Runs e (fun u => (a u).stop.val.val) := by
    apply (((Runs.reverse hl).atIndex (.const 0)).getD (.const 0)).congr
    intro u
    rw [← List.head?_eq_getElem?,List.head?_reverse,List.getLast?_map,
      show (visits (a u)).getLast? = some (a u).stop.val from (a u).route.last]
    rfl
  exact ha.pair (hb.pair (Runs.tail hl))

theorem section_time {l : ∀ u, List (Fin (n u))}
    (walk : ∀ u, SupportWalk (x u) (s u) (t u) (l u))
    (meet : ∀ u, ∃ j ∈ s u :: l u, j ∈ component (x u) (v u))
    (hx : Reach.HasGraph e x) (hs : Runs e (fun u => (s u).val))
    (hv : Runs e (fun u => (v u).val)) (hl : Scan e l (fun u => vertex (n u))) :
    Runs e (fun u =>
      describe (Return.restrictPath (x u) (v u) (t u) (s u) (l u) (walk u) (meet u)).val) := by
  apply describe_time
  simp only [section_eq]
  let M := fun u => s u :: l u
  let a := fun u (i : Fin (n u)) => i.val
  have h : HasVertices (read M e a) (fun u => Return.region (x u.w) (v u.w)) :=
    (region_time hx hv).capture
  exact (hl.cons (i := s) hs).filter (fun u j => decide (j ∈ Return.region (x u) (v u)))
    (h.mem (i := fun u => u.item) (Runs.item _ _ _))

variable {c : ∀ u, DirectedMetric (Fin (n u))}
    (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    (H : ∀ u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (prices (p u) {s u,t u}) (p u).π)
    (pair : ∀ u, Pair (x u) (prices (p u) {s u,t u}) (L u))

namespace Core
variable (z : Core e x p s t)
include z

theorem join {a b : ∀ u, Middle (x u) (v u)}
    (hv : Runs e (fun u => (v u).val)) (ha : Runs e (fun u => describe (a u)))
    (hb : Runs e (fun u => describe (b u))) :
    Runs e (fun u => describe ((routing H u).join (a u) (b u))) := by
  have link := z.route H hv (i := fun u => (a u).stop) (j := fun u => (b u).start)
    ha.snd.fst hb.fst
  apply (ha.fst.pair (hb.snd.fst.pair ((ha.snd.snd.append link.snd.snd).append hb.snd.snd))).congr
  intro u
  simp only [describe,Path.Table.join,Path.Table.link,List.map_append]

theorem joined (D : ∀ u, Finset (Fin (n u)))
    (hl : ∀ k, Scan e (fun u => L u k) (fun u => vertex (n u))) :
    Ready e (fun u => Return.joined (routing H u) (feas u) (D u) (pair u)) := by
  refine z.equalMass (m := fun u => Return.join (routing H u) (feas u) (pair u)) ?_
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  let w := fun k y => (Return.piece (feas (r y)) (pair (r y)) k (i y).val).val
  have hh (k) : Runs g (fun y => describe (w k y)) :=
    section_time (x := fun y => x (r y)) (v := fun y => (i y).val)
      (s := fun y => s (r y)) (t := fun y => t (r y)) (l := fun y => L (r y) k)
      (fun y => (pair (r y)).walk k)
      (fun y => meets_component (feas (r y)) (i y).val ((pair (r y)).walk k))
      zz.graph zz.start hi ((hl k).base (p := r) hg)
  exact zz.join (fun y => H (r y)) (a := w 0) (b := w 1) hi (hh 0) (hh 1)

end Core
end ATSP.Runtime.ReturnTime
