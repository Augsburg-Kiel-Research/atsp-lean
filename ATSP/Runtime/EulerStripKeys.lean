/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimePlan
public import ATSP.Runtime.OwnerTime
public import ATSP.Runtime.StripsPositions
public import ATSP.Machine.RuntimePairs

/-! # Enumerating plans, gates and ports in the prescribed order -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000
@[expose] public section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Local GateTape Scaled

abbrev ID := ℕ × K

def key {n m : ℕ} : Key (Fin n) m ↪ ID :=
  ⟨fun p => (p.1.val,gid p.2),by rintro ⟨i,g⟩ ⟨j,h⟩; simp [Fin.val_inj,gid_inj.eq_iff]⟩

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n m : Ω → ℕ}
    {L : ∀ t, List (Fin (n t))}

theorem dedup_time (hl : HasOrder e L) : HasOrder e (fun t => (L t).dedup) :=
  (Runs.dedup hl).congr fun t => List.dedup_map_of_injective (vertex (n t)).injective _

theorem bool_time : Scan e (fun _ => [false,true]) (fun _ i => i) := .const _

theorem ports_time (hl : HasOrder e L) :
    Scan e (fun t => Strips.ports (L t)) (fun _ => pid) :=
  Scan.product bool_time (Scan.product bool_time (Scan.product (dedup_time hl) (dedup_time hl)))

theorem order_time (hl : HasOrder e L) :
    Scan e (fun t => Strips.order (L t)) (fun _ => gid) := by
  let a := fun t => Strips.ports (L t)
  have h := (ports_time hl).product (ports_time hl)
  have q : Scan e (fun t => ((a t).product (a t)).map (Sum.inr : _ → G (Fin (n t))))
      (fun _ => gid) :=
    h.mapTo (J := fun t => G (Fin (n t))) (fun _ => Sum.inr) (fun _ => gid)
      ((Runs.const none).pair ((Runs.item _ _ _).single.atIndex (.const 0)))
  exact (Runs.const (gid (m := 0) (.inl none))).cons
    ((Runs.const (gid (m := 0) (.inl (some false)))).cons
      ((Runs.const (gid (m := 0) (.inl (some true)))).cons q))

theorem keys_time (hl : HasOrder e L) (hm : Runs e m) :
    Scan e (fun t => (List.finRange (m t)).product (Strips.order (L t)))
      (fun _ => key) :=
  Scan.product (verts hm) (order_time hl)

theorem portAt_time {b : Ω → Bool} {v : ∀ t, Fin (n t) × Fin (n t)}
    (hb : Runs e b) (hv : Runs e (fun t => ((v t).1.val,(v t).2.val))) (l : Bool) :
    Runs e (fun t => pid (portAt (b t) l (v t))) := by
  refine (hb.pair ((Runs.const l).pair (hb.test.branch hv (hv.snd.pair hv.fst)))).congr ?_
  intro t
  cases b t <;> simp [portAt,pid]

end ATSP.Runtime.EulerCircuit
