/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerStripBounds
public import ATSP.Runtime.EulerStripKeys

/-! # Tiling one physical arc end with a local plan -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Local GateTape Scaled

abbrev Action := Option (K × K)

def describe {n : ℕ} (a : Network.Stages.Action (G (Fin n))) : Action :=
  a.map (fun p => (gid p.1,gid p.2))

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ t, List (Fin (n t))} {cap : ∀ t, Port (Fin (n t)) → ℚ}
    {τ b u d : Ω → ℚ} {q r : ∀ t, Port (Fin (n t))} {p : ∀ t, Plan (cap t) (τ t)}

private theorem weights (hn : Runs e n) (hl : HasOrder e L)
    (hp : Runs e (fun t => plan (p t))) (hq : Runs e (fun t => pid (q t))) :
    Scan e (fun t => Strips.order (L t)) (fun t => (p t).arrive (q t)) ∧
    Scan e (fun t => Strips.order (L t)) (fun t => (p t).depart (q t)) := by
  let l := fun t => Strips.order (L t)
  have hi := Runs.item l e (fun _ => gid)
  have h (b : Bool) := vector_time (Ω := Cursor l) (p := fun v => p v.w)
    (j := fun v => (b,q v.w,v.item)) hn.capture hp.capture
      ((Runs.const b).pair (hq.capture.pair hi))
  exact ⟨(order_time hl).map _ (h true),(order_time hl).map _ (h false)⟩

private theorem join_eq {m : ℕ} (a b : Option (G (Fin m))) :
    (if a.map gid = none ∨ b.map gid = none then none
      else some ((a.map gid).getD default,(b.map gid).getD default)) =
      describe (a.bind fun g => b.map fun h => (g,h)) := by
  cases a <;> cases b <;> simp [describe]

private theorem action_time (hn : Runs e n) (hl : HasOrder e L)
    (hp : Runs e (fun t => plan (p t))) (hq : Runs e (fun t => pid (q t)))
    (hb : Runs e b) (hu : Runs e u) :
    Runs e (fun t => describe (Strips.act (Strips.order (L t)) (p t) (q t) (b t) (u t))) := by
  obtain ⟨ha,hd⟩ := weights (q := q) hn hl hp hq
  have a := lookup_time (order_time hl) ha hb hu
  have d := lookup_time (order_time hl) hd hb hu
  have both := (a.getD (.const default)).pair (d.getD (.const default))
  exact (((a.equal (.const none)).disj (d.equal (.const none))).branch (.const none)
    (both.single.atIndex (.const 0))).congr (fun _ => join_eq _ _)

private theorem points_time (hn : Runs e n) (hl : HasOrder e L)
    (hp : Runs e (fun t => plan (p t))) (hq : Runs e (fun t => pid (q t)))
    (hb : Runs e b) :
    Runs e (fun t => Strips.points (Strips.order (L t)) (p t) (q t) (b t)) := by
  obtain ⟨ha,hd⟩ := weights (q := q) hn hl hp hq
  exact hb.cons ((endpoints_time ha hb).append (endpoints_time hd hb))

theorem tile_points (hn : Runs e n) (hl : HasOrder e L)
    (hp : Runs e (fun t => plan (p t))) (hq : Runs e (fun t => pid (q t)))
    (hr : Runs e (fun t => pid (r t))) (hd : Runs e d) :
    Runs e (fun t => Strips.Tiles.points (Strips.order (L t)) (p t) (q t) (r t) (d t)) :=
  (points_time (q := q) hn hl hp hq (.const 0)).append
    (points_time (q := r) hn hl hp hr (hd.sub (weights (q := r) hn hl hp hr).1.sum))

theorem tile_action (hn : Runs e n) (hl : HasOrder e L)
    (hp : Runs e (fun t => plan (p t))) (hq : Runs e (fun t => pid (q t)))
    (hr : Runs e (fun t => pid (r t))) (hd : Runs e d) (hu : Runs e u) :
    Runs e (fun t => describe
      (Strips.Tiles.act (Strips.order (L t)) (p t) (q t) (r t) (d t) (u t))) := by
  refine ((hu.le (weights (q := q) hn hl hp hq).1.sum).branch
    (action_time (q := q) hn hl hp hq (.const 0) hu)
    (action_time (q := r) hn hl hp hr (hd.sub (weights (q := r) hn hl hp hr).1.sum) hu)).congr ?_
  intro t
  unfold Strips.Tiles.act Strips.Tiles.amount
  rw [apply_ite describe]

end ATSP.Runtime.EulerCircuit
