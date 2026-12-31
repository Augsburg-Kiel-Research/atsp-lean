/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGatePlan
public import ATSP.Runtime.OwnerTime
public import ATSP.Runtime.StripsPositions
public import ATSP.Machine.RuntimePairs

/-! # Regional solver. Enumerating plans, gates and ports in the prescribed order -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open Local
open GateTape (K)
open OptionGate (gid pid gid_inj plan vector_time)
abbrev ID := ℕ × K

def key {n m : ℕ} : Key (V n) m ↪ ID :=
  ⟨fun p => (p.1.val,gid p.2),by rintro ⟨i,g⟩ ⟨j,h⟩; simp [Fin.val_inj,gid_inj.eq_iff]⟩

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n m : Ω → ℕ}
    {L : ∀ t, List (V (n t))}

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
  have q : Scan e (fun t => ((a t).product (a t)).map (Sum.inr : _ → G (V (n t))))
      (fun _ => gid) :=
    h.mapTo (J := fun t => G (V (n t))) (fun _ => Sum.inr) (fun _ => gid)
      ((Runs.const none).pair ((Runs.item _ _ _).single.atIndex (.const 0)))
  exact (Runs.const (gid (m := 0) (.inl none))).cons
    ((Runs.const (gid (m := 0) (.inl (some false)))).cons
      ((Runs.const (gid (m := 0) (.inl (some true)))).cons q))

theorem keys_time (hl : HasOrder e L) (hm : Runs e m) :
    Scan e (fun t => (List.finRange (m t)).product (Strips.order (L t)))
      (fun _ => key) :=
  Scan.product (GateTape.verts hm) (order_time hl)

theorem portAt_time {b : Ω → Bool} {v : ∀ t, V (n t) × V (n t)}
    (hb : Runs e b) (hv : Runs e (fun t => (vertex (n t) (v t).1,vertex (n t) (v t).2))) (l : Bool) :
    Runs e (fun t => pid (portAt (b t) l (v t))) := by
  refine (hb.pair ((Runs.const l).pair (hb.test.branch hv (hv.snd.pair hv.fst)))).congr ?_
  intro t
  cases b t <;> simp [portAt,pid]

end Region
end ATSP.Runtime.ReturnTime
