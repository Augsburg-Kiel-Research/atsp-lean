/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeDiameter
public import ATSP.Runtime.GateTimeTests

/-! # Constructing the tariff menu from the directed distance matrix -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Scaled

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {d : ∀ u, Gate.Data (Fin (n u))} {s t : ∀ u, Fin (n u)}
    {g : ∀ u, Local.G (Fin (n u))}

theorem flat_center (hd : Runs e (fun x => matrix (d x)))
    (hg : Runs e (fun x => gid (g x))) :
    Runs e (fun x => (Local.Rates.flat (d x).cost (d x).diam).core (g x)) := by
  have a := hd.snd.fst
  apply ((hg.equal (.const (none,none))).branch
    (hd.snd.snd.snd.add ((Runs.const 2).mul a)) a).congr
  intro x
  cases g x with
  | inl b => cases b <;> simp [gid,matrix,Local.Rates.flat]
  | inr h => rcases h with ⟨i,j⟩; simp [gid,matrix,Local.Rates.flat]

theorem special_center (hd : Runs e (fun x => matrix (d x)))
    (hg : Runs e (fun x => gid (g x))) (s t : ∀ x, Fin (n x)) (b : Bool) :
    Runs e (fun x => (Gate.special (d x) (s x) (t x) b).central (g x)) := by
  have a := hd.snd.snd.fst
  have f := hg.snd.getD (.const default)
  have r := val_time hd.fst.fst hd.fst.snd f.fst.snd.snd.snd f.snd.snd.snd.snd
  apply ((hg.snd.equal (.const none)).branch
    ((hg.fst.equal (.const none)).branch
      (hd.snd.snd.snd.add ((Runs.const b).test.branch a (.const 0)))
      ((hg.fst.equal (.const (some true))).branch (hd.snd.fst.sub a) (.const 0))) r).congr
  intro x
  rcases g x with (_|(_|_))|⟨i,j⟩ <;> simp [Gate.special,gid,matrix,pid,val_vector]

theorem central_time (hd : Runs e (fun x => matrix (d x)))
    (s t : ∀ x, Fin (n x)) (k : Option Bool) :
    Runs e (fun x => table gid (Gate.menu (d x) (s x) (t x) k).central) := by
  have v := Runs.item (fun x => items (Local.G (Fin (n x)))) e (fun _ => gid)
  refine Scan.map (gates (n := n) hd.fst.fst) _ (v.pair ?_)
  cases k with
  | none => exact flat_center hd.capture v
  | some b => exact special_center hd.capture v (fun u => s u.w) (fun u => t u.w) b

theorem left_time (hd : Runs e (fun x => matrix (d x)))
    (hs : Runs e (fun x => (s x).val)) (t : ∀ x, Fin (n x)) (k : Option Bool) :
    Runs e (fun x => table side (Function.uncurry (Gate.menu (d x) (s x) (t x) k).enter)) := by
  let l := fun x => items (Fin (n x) × Local.G (Fin (n x)))
  have v := Runs.item l e (fun _ => side)
  refine Scan.map (sides (n := n) hd.fst.fst) _ (v.pair ?_)
  cases k with
  | none => exact .const 0
  | some b =>
    let w := if b then some true else none
    have hh := val_time hd.fst.fst.capture hd.fst.snd.capture v.fst hs.capture
    apply ((v.snd.equal (.const (w,none))).branch hh (.const 0)).congr
    intro u
    have eq : gid u.item.2 = (w,none) ↔ u.item.2 = Sum.inl w :=
      show gid u.item.2 = gid (Sum.inl w) ↔ _ from gid_inj.eq_iff
    simp only [side,matrix,eq,val_vector]
    rfl

theorem right_time (hd : Runs e (fun x => matrix (d x)))
    (s : ∀ x, Fin (n x)) (ht : Runs e (fun x => (t x).val)) (k : Option Bool) :
    Runs e (fun x => table side (Function.uncurry (Gate.menu (d x) (s x) (t x) k).leave)) := by
  let l := fun x => items (Fin (n x) × Local.G (Fin (n x)))
  have v := Runs.item l e (fun _ => side)
  refine Scan.map (sides (n := n) hd.fst.fst) _ (v.pair ?_)
  cases k with
  | none => exact .const 0
  | some b =>
    let w := if b then some true else none
    have hh := val_time hd.fst.fst.capture hd.fst.snd.capture ht.capture v.fst
    apply ((v.snd.equal (.const (w,none))).branch hh (.const 0)).congr
    intro u
    have eq : gid u.item.2 = (w,none) ↔ u.item.2 = Sum.inl w :=
      show gid u.item.2 = gid (Sum.inl w) ↔ _ from gid_inj.eq_iff
    simp only [side,matrix,eq,val_vector]
    rfl

theorem menu_time (hd : Runs e (fun x => matrix (d x)))
    (hs : Runs e (fun x => (s x).val)) (ht : Runs e (fun x => (t x).val)) (k : Option Bool) :
    Runs e (fun x => rates (Gate.menu (d x) (s x) (t x) k)) := by
  refine (left_time hd hs t k).pair ((right_time hd s ht k).pair
    ((central_time hd s t k).pair ?_))
  cases k with
  | none => exact .const (false,0)
  | some b => exact (Runs.const b).pair ((hd.snd.snd.snd.add hd.snd.snd.fst).sub hd.snd.fst)

end ATSP.Runtime.GateTape
