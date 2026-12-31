/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimePorts
public import ATSP.Runtime.ReturnPass

/-! # Computing the incidence bijections in both directions -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Finset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {D : ∀ u, Finset (Fin (n u))} {r w : ∀ u, D u}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)}

def fits {m : ℕ} {S T : Finset (Fin m)} (s t : Fin m) (a : Labels S) (b : Labels T) :=
  decide ((a.2 = none ∧ b.2 = none ∧ a.1.val = t ∧ b.1.val = s) ∨
    (a.2 = some b.1.val ∧ b.2 = some a.1.val))

theorem fits_time {S T : ∀ u, Finset (Fin (n u))}
    {a : ∀ u, Labels (S u)} {b : ∀ u, Labels (T u)}
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (ha : Runs e (fun u => port (a u))) (hb : Runs e (fun u => port (b u))) :
    Runs e (fun u => fits (s u) (t u) (a u) (b u)) := by
  apply (((ha.snd.equal (.const none)).conj ((hb.snd.equal (.const none)).conj
    ((ha.fst.equal ht).conj (hb.fst.equal hs)))).disj
    ((ha.snd.equal (some_time hb.fst)).conj (hb.snd.equal (some_time ha.fst)))).congr
  intro u
  apply Bool.eq_iff_iff.mpr
  rcases a u with ⟨i,_|j⟩ <;> rcases b u with ⟨k,_|l⟩ <;> simp [port,fits,Fin.val_inj]

variable {a : ∀ u, Exits (feas u) (r u).val} {b : ∀ u, Entrances (feas u) (w u).val}

theorem matching_time (hx : Reach.HasGraph e x) (hs : Runs e (fun u => (s u).val))
    (ht : Runs e (fun u => (t u).val)) (hw : Runs e (fun u => (w u).val.val))
    (ha : Runs e (fun u => port (a u).val))
    (rep : ∀ u, Representatives (x u) (D u))
    (step : ∀ u, Step (x u) (s u) (t u) (r u).val (w u).val) :
    Runs e (fun u => port (((Return.pairing (finOrder (n u)).full (rep u)
      (feas u) (r u) (w u) (step u)).val (a u)).val)) := by
  let L := fun u => Return.entrances (List.finRange (n u)) (feas u) (w u).val
  let g := fun u (j : Entrances (feas u) (w u).val) => port j.val
  refine first_time (L := L) (a := g)
    (i := fun u => (Return.pairing (finOrder (n u)).full (rep u)
      (feas u) (r u) (w u) (step u)).val (a u))
    (f := fun u j => fits (s u) (t u) (a u).val j.val)
    (entrances_time feas hx hw hs) ?_ (fun _ => (Option.some_get _).symm)
  exact fits_time (e := read L e g) (s := fun u => s u.w) (t := fun u => t u.w)
    (a := fun u => (a u.w).val) (b := fun u => u.item.val)
    hs.capture ht.capture ha.capture (Runs.item _ _ _)

theorem inverse_time (hx : Reach.HasGraph e x) (hs : Runs e (fun u => (s u).val))
    (ht : Runs e (fun u => (t u).val)) (hr : Runs e (fun u => (r u).val.val))
    (hb : Runs e (fun u => port (b u).val))
    (rep : ∀ u, Representatives (x u) (D u))
    (step : ∀ u, Step (x u) (s u) (t u) (r u).val (w u).val) :
    Runs e (fun u => port (((Return.pairing (finOrder (n u)).full (rep u)
      (feas u) (r u) (w u) (step u)).val.symm (b u)).val)) := by
  let L := fun u => Return.exits (List.finRange (n u)) (feas u) (r u).val
  let g := fun u (j : Exits (feas u) (r u).val) => port j.val
  refine first_time (L := L) (a := g)
    (i := fun u => (Return.pairing (finOrder (n u)).full (rep u)
      (feas u) (r u) (w u) (step u)).val.symm (b u))
    (f := fun u j => fits (s u) (t u) j.val (b u).val)
    (exits_time feas hx hr ht) ?_ (fun _ => (Option.some_get _).symm)
  exact fits_time (e := read L e g) (s := fun u => s u.w) (t := fun u => t u.w)
    (a := fun u => u.item.val) (b := fun u => (b u.w).val)
    hs.capture ht.capture (Runs.item _ _ _) hb.capture

abbrev orderOf (rep : ∀ u, Representatives (x u) (D u))
    (feas : ∀ u, PathFeasible (s u) (t u) (x u)) :=
  fun u => Return.chain (finOrder (n u)).full (rep u) (feas u)

theorem pair_time (hx : Reach.HasGraph e x) (hd : HasVertices e D)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hr : Runs e (fun u => (r u).val.val)) (ha : Runs e (fun u => port (a u).val))
    (rep : ∀ u, Representatives (x u) (D u)) :
    Runs e (fun u => port (((orderOf rep feas u).pair (r u) (a u)).val)) :=
  matching_time (a := a) hx hs ht (next_time hx hd hs ht hr rep feas) ha rep
    (fun u => (orderOf rep feas u).step (r u))

theorem port_cast {m : ℕ} {s t : Fin m} {x : Amount (Fin m)} {D : Finset (Fin m)}
    {feas : PathFeasible s t x} {i j : D} (h : i = j) (b : Entrances feas i.val) :
    port (cast (congrArg (fun w : D => Entrances feas w.val) h) b).val = port b.val := by
  cases h
  rfl

theorem previous_time (hx : Reach.HasGraph e x) (hd : HasVertices e D)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hw : Runs e (fun u => (w u).val.val)) (hb : Runs e (fun u => port (b u).val))
    (rep : ∀ u, Representatives (x u) (D u)) :
    Runs e (fun u => port (Return.previous (orderOf rep feas u) (w u) (b u)).val) := by
  let C := orderOf rep feas
  let k := fun u => (C u).next.symm (w u)
  let c := fun u => cast (congrArg (fun j : D u => Entrances (feas u) j.val)
    ((C u).next.apply_symm_apply (w u)).symm) (b u)
  exact inverse_time (r := k) (w := fun u => (C u).next (k u)) (b := c)
    hx hs ht (prev_time hx hd hs ht hw rep feas)
    (hb.congr (fun u => (port_cast ((C u).next.apply_symm_apply (w u)).symm (b u)).symm)) rep (fun u => (C u).step (k u))

end ATSP.Runtime.ReturnTime
