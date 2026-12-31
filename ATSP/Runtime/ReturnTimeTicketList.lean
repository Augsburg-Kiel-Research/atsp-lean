/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTicketKeys

/-! # Enumerating exits in chain order and pairs at consecutive components -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P : ∀ u, ReturnPlan (feas u) (D u)}
    {c : ∀ u, DirectedMetric (Fin (n u))} {σ : Ω → ℚ}

abbrev crossingList (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    (D : ∀ u, Finset (Fin (n u))) :=
  fun u => Return.crossings (List.finRange (n u)) (feas u) (D u)

theorem crossings_time (z : Core e x p s t) (hd : HasVertices e D) :
    Scan e (crossingList feas D) (fun _ => crossCode) := by
  let L := fun u => Return.members (List.finRange (n u)) (D u)
  have hi := Runs.item L e (indexOf D)
  refine (members_time z.graph.fst hd).bind (J := fun u => Crossing (feas u) (D u))
    (fun u i => (Return.exits (List.finRange (n u)) (feas u) i.val).map (Sigma.mk i))
    (fun _ => crossCode) ?_
  have h := exits_time (Ω := Cursor L) (v := fun q => q.item.val) (fun q => feas q.w)
    z.graph.capture hi z.stop.capture
  exact h.mapTo (J := fun q => Crossing (feas q.w) (D q.w)) (fun q i => ⟨q.item,i⟩)
    (fun _ => crossCode) (hi.capture.pair (Runs.item _ _ _))

theorem couplings_time (z : Core e x p s t) (hd : HasVertices e D)
    (rep : ∀ u, Representatives (x u) (D u)) :
    Scan e (fun u => Return.couplings (List.finRange (n u)) (orderOf rep feas u))
      (fun _ => coupleCode) := by
  let L := crossingList feas D
  let C := orderOf rep feas
  have hi := Runs.item L e (fun _ => crossCode)
  refine (crossings_time (feas := feas) z hd).bind (J := fun u => Rooted.Coupling (C u))
    (fun u i => (Return.exits (List.finRange (n u)) (feas u) ((C u).next i.1).val).map
      (Sigma.mk i)) (fun _ => coupleCode) ?_
  have hn := next_time (Ω := Cursor L) (r := fun q => q.item.1) z.graph.capture hd.capture
    z.start.capture z.stop.capture hi.fst (fun q => rep q.w) (fun q => feas q.w)
  have h := exits_time (Ω := Cursor L) (v := fun q => ((C q.w).next q.item.1).val)
    (fun q => feas q.w) z.graph.capture hn z.stop.capture
  exact h.mapTo (J := fun q => Rooted.Coupling (C q.w)) (fun q i => ⟨q.item,i⟩)
    (fun _ => coupleCode) (hi.capture.pair (Runs.item _ _ _))

theorem closing_time (z : Core e x p s t) (hd : HasVertices e D)
    (rep : ∀ u, Representatives (x u) (D u)) :
    Runs e (fun u => ticketCode (C := orderOf rep feas u)
      (.inl (Return.close (crossingList feas D u)))) := by
  let L := crossingList feas D
  let f := fun u (i : Crossing (feas u) (D u)) => decide (i.2.val.2 = none)
  have hi := Runs.item L e (fun _ => crossCode)
  have test : Runs (read L e (fun _ => crossCode)) (fun q => f q.w q.item) := by
    apply (hi.snd.snd.equal (.const none)).congr
    intro q
    simp [crossCode,port,f]
  have a := (crossings_time (feas := feas) z hd).filter f test
  apply ((Runs.const 1).pair ((Runs.headD a (.const default)).pair (.const default))).congr
  intro u
  obtain ⟨i,hi,_⟩ := Return.close_spec (rep u)
    (Return.crossings_full (finOrder (n u)).full (feas u) (D u))
  rw [List.headD_eq_head?_getD,List.head?_map,List.head?_filter]
  change (1,((Return.close (L u)).map crossCode).getD default,default) = _
  change Return.close (crossingList feas D u) = some i at hi
  dsimp only [L]
  rw [hi]
  rfl

end ATSP.Runtime.ReturnTime
