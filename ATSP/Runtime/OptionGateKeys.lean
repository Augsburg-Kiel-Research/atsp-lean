/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeKeys
public import ATSP.Runtime.OptionGraph

/-! # Subdivided graphs. Port, gate and LP column keys

A gate is either a named slot or a pair of fixed ports. Every list
uses the exact order passed to the feasibility routine. -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine BoxLP Local OfferLP Scaled

open GateTape (P K J Side bools)

variable {m : ℕ}

def pid (p : Port (V m)) : P := (p.1,p.2.1,vertex m p.2.2.1,vertex m p.2.2.2)

def gid : G (V m) → K
  | .inl b => (b,none)
  | .inr (p,q) => (none,some (pid p,pid q))

def col (j : Col (V m)) : J := (j.1,pid j.2.1,gid j.2.2)

def side (i : V m × G (V m)) : Side := (vertex m i.1,gid i.2)

theorem pid_inj : Function.Injective (pid (m := m)) := by
  rintro ⟨a,b,i,j⟩ ⟨d,f,u,v⟩
  simp [pid,(vertex m).injective.eq_iff]

theorem gid_inj : Function.Injective (gid (m := m)) := by
  rintro (a|⟨p,q⟩) (b|⟨r,s⟩) <;> simp [gid,pid_inj.eq_iff]

theorem col_inj : Function.Injective (col (m := m)) := by
  rintro ⟨a,p,g⟩ ⟨b,q,h⟩
  simp [col,pid_inj.eq_iff,gid_inj.eq_iff]

theorem side_inj : Function.Injective (side (m := m)) := by
  rintro ⟨i,g⟩ ⟨j,h⟩
  simp [side,(vertex m).injective.eq_iff,gid_inj.eq_iff]

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}

theorem verts (hn : Runs e n) : Catalog e (I := fun x => V (n x)) (fun x => vertex (n x)) :=
  OptionTape.order_time hn

theorem ports (hn : Runs e n) : Catalog e (I := fun x => Port (V (n x))) (fun _ => pid) :=
  product bools (product bools (product (verts hn) (verts hn)))

theorem gates (hn : Runs e n) : Catalog e (I := fun x => G (V (n x))) (fun _ => gid) := by
  refine both (I := fun _ => Option Bool) (J := fun x => Port (V (n x)) × Port (V (n x)))
    (f := fun _ => gid) (.const ((items (Option Bool)).map (fun b => ((b,none) : K)))) ?_
  have h := product (ports hn) (ports hn)
  refine h.map (fun _ pq => gid (.inr pq)) ?_
  exact (Runs.const none).pair ((Runs.item _ _ _).single.atIndex (.const 0))

theorem columns (hn : Runs e n) :
    Catalog e (I := fun x => Col (V (n x))) (fun _ => col) :=
  product bools (product (ports hn) (gates hn))

theorem sides (hn : Runs e n) :
    Catalog e (I := fun x => V (n x) × G (V (n x))) (fun _ => side) :=
  product (verts hn) (gates hn)

end ATSP.Runtime.OptionGate
