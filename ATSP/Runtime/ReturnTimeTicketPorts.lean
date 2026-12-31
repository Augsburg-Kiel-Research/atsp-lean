/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTicketFrame

/-! # Departure and arrival ports and shortest support walks -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Available
variable {Ω : Type} {R A : Type} [Code R] [Code A] {e : Ω → R} {z : Ω → Packet A}
    {i j : ∀ t, Fin (z t).n} {a : ∀ t, (z t).X}

theorem shortest (h : Available e z) (hi : Runs e (fun t => (i t).val))
    (hj : Runs e (fun t => (j t).val)) :
    Runs e (fun t => ((Paths.shortest (z t).L (z t).x Finset.univ
      (Sparse.edge (z t).p {(z t).s,(z t).t}) (i t) (j t)).getD []).map Fin.val) := by
  have hn := h.core.graph.fst
  have q := EulerPaths.numbered_time (order := fun t => (z t).L)
    (x := fun t => (z t).x) (p := fun t => (z t).p) (B := fun t => {(z t).s,(z t).t})
    (s := i) (t := j) hn (EulerPaths.fin_order hn) h.core.graph.snd
    (vertices hn) h.core.book hi hj
  apply (q.getD (.const [])).congr
  intro t
  cases Paths.shortest (z t).L (z t).x Finset.univ
    (Sparse.edge (z t).p {(z t).s,(z t).t}) (i t) (j t) <;> rfl

theorem departing (h : Available e z) (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => (z t).addr (.inl (dep (some (a t)),false))) :=
  (some_time (h.station.get (i := fun t => (dep (some (a t)),false))
    (((some_time ha.snd.fst).pair ha.snd.snd).pair (.const false)))).pair (.const none)

omit [Code A] in
theorem final_exit (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => decide ((a t).2.val.2 = none)) := by
  apply (ha.snd.snd.equal (.const none)).congr
  intro t
  simp [crossCode,port]

theorem arriving (h : Available e z) (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => (z t).addr (.inl (arr (some (a t)),true))) := by
  refine (some_time (h.station.get (i := fun t => (arr (some (a t)),true)) ?_)).pair (.const none)
  have f := (Runs.const (none : Option ℕ)).pair (some_time h.core.start)
  have d := (some_time ha.snd.fst).pair ha.snd.snd
  apply (((final_exit (a := a) ha).branch f d).pair (.const true)).congr
  intro t
  simp only [stationCode,arr]
  split <;> rfl

theorem enter_time (h : Available e z) (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => (Return.enter (some (a t))).val) := by
  apply ((final_exit (a := a) ha).branch h.core.start (ha.snd.snd.getD h.core.stop)).congr
  intro t
  simp only [Return.enter,crossCode,port]
  cases (a t).2.val.2 <;> rfl

theorem toll_time (h : Available e z) (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => Return.arcToll (Sparse.edge (z t).p {(z t).s,(z t).t})
      (dep (some (a t)))) := by
  have f := Pricing.toll_time h.core.book ha.snd.fst (ha.snd.snd.getD (.const 0))
  apply ((final_exit (a := a) ha).branch (.const 0) f).congr
  intro t
  simp only [crossCode,port,dep]
  cases (a t).2.val.2 with
  | none => rfl
  | some j =>
    simp only [reduceCtorEq,ite_false,Option.map_some,Option.getD_some,Return.arcToll,
      Pricing.tollAt_eq,Sparse.edge_eq]

theorem next_time (h : Available e z) (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => ((z t).C.next (a t).1).val.val) :=
  ReturnTime.next_time (r := fun t => (a t).1) h.core.graph h.roots
    h.core.start h.core.stop ha.fst (fun t => (z t).rep) (fun t => (z t).feas)

end Available

end ATSP.Runtime.ReturnTime
