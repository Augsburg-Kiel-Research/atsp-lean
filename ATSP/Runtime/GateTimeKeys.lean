/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeLists

/-! # Port, gate and LP column keys

A gate is either a named slot or a pair of fixed ports. Every list
uses the exact order passed to the feasibility routine. -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine BoxLP Local OfferLP Scaled

abbrev P := Bool × Bool × ℕ × ℕ
abbrev K := Option Bool × Option (P × P)
abbrev J := Bool × P × K
abbrev Side := ℕ × K

variable {m : ℕ}

def pid (p : Port (Fin m)) : P := (p.1,p.2.1,p.2.2.1.val,p.2.2.2.val)

def gid : G (Fin m) → K
  | .inl b => (b,none)
  | .inr (p,q) => (none,some (pid p,pid q))

def col (j : Col (Fin m)) : J := (j.1,pid j.2.1,gid j.2.2)

def side (i : Fin m × G (Fin m)) : Side := (i.1.val,gid i.2)

theorem pid_inj : Function.Injective (pid (m := m)) := by
  rintro ⟨a,b,i,j⟩ ⟨d,f,u,v⟩
  simp [pid,Fin.val_inj]

theorem gid_inj : Function.Injective (gid (m := m)) := by
  rintro (a|⟨p,q⟩) (b|⟨r,s⟩) <;> simp [gid,pid_inj.eq_iff]

theorem col_inj : Function.Injective (col (m := m)) := by
  rintro ⟨a,p,g⟩ ⟨b,q,h⟩
  simp [col,pid_inj.eq_iff,gid_inj.eq_iff]

theorem side_inj : Function.Injective (side (m := m)) := by
  rintro ⟨i,g⟩ ⟨j,h⟩
  simp [side,Fin.val_inj,gid_inj.eq_iff]

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}

theorem bools : Catalog e (I := fun _ => Bool) (fun _ i => i) :=
  .const _

theorem verts (hn : Runs e n) : Catalog e (I := fun x => Fin (n x)) (fun _ => Fin.val) :=
  hn.range.congr fun x => by
    change List.range _ = (List.finRange _).map _
    apply List.ext_getElem <;> simp

theorem ports (hn : Runs e n) : Catalog e (I := fun x => Port (Fin (n x))) (fun _ => pid) :=
  product bools (product bools (product (verts hn) (verts hn)))

theorem gates (hn : Runs e n) : Catalog e (I := fun x => G (Fin (n x))) (fun _ => gid) := by
  refine both (I := fun _ => Option Bool) (J := fun x => Port (Fin (n x)) × Port (Fin (n x)))
    (f := fun _ => gid) (.const ((items (Option Bool)).map (fun b => ((b,none) : K)))) ?_
  have h := product (ports hn) (ports hn)
  refine h.map (fun _ pq => gid (.inr pq)) ?_
  exact (Runs.const none).pair ((Runs.item _ _ _).single.atIndex (.const 0))

theorem columns (hn : Runs e n) :
    Catalog e (I := fun x => Col (Fin (n x))) (fun _ => col) :=
  product bools (product (ports hn) (gates hn))

theorem sides (hn : Runs e n) :
    Catalog e (I := fun x => Fin (n x) × G (Fin (n x))) (fun _ => side) :=
  product (verts hn) (gates hn)

end ATSP.Runtime.GateTape
