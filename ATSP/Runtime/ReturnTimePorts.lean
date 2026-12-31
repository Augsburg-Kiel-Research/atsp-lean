/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeChain

/-! # Constructing and pricing the positive entrances and exits -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Finset

abbrev Port := ℕ × Option ℕ

def port {m : ℕ} {S : Finset (Fin m)} (a : Labels S) : Port := (a.1.val.val,a.2.map Fin.val)

theorem port_inj {m : ℕ} (S : Finset (Fin m)) : Function.Injective (port (S := S)) := by
  rintro ⟨i,_|j⟩ ⟨i',_|j'⟩ <;> simp [port,Fin.val_inj]

variable {Ω : Type} {R A B : Type} [Code R] [Code A] [Code B] {e : Ω → R} {n : Ω → ℕ}
    {s t v : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}

theorem some_time {a : Ω → A} (h : Runs e a) : Runs e (fun u => some (a u)) :=
  (h.single.atIndex (.const 0)).congr (fun _ => rfl)

theorem product_time {I J : Ω → Type} {a : ∀ u, I u → A} {b : ∀ u, J u → B}
    {L : ∀ u, List (I u)} {M : ∀ u, List (J u)}
    (h : Scan e L a) (k : Scan e M b) :
    Scan e (fun u => L u ×ˢ M u) (fun u => Prod.map (a u) (b u)) := by
  apply h.bind (fun u i => (M u).map fun j => (i,j))
  have g : Scan (read L e a) (fun u => M u.w) (fun u => b u.w) := Runs.capture k
  exact g.mapTo (fun u j => (u.item,j)) _ ((Runs.item _ _ _).capture.pair (Runs.item _ _ _))

theorem options_time {I : Ω → Type} {a : ∀ u, I u → A} {L : ∀ u, List (I u)}
    (h : Scan e L a) : Scan e (fun u => none :: (L u).map some) (fun u => Option.map (a u)) :=
  Scan.cons (i := fun _ => none)
    (h.mapTo (fun _ => some) (fun u => Option.map (a u)) (some_time (Runs.item _ _ _)))
    (Runs.const none)

theorem ports_time (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val)) :
    Scan e (fun u => Return.labels (List.finRange (n u)) (x u) (v u)) (fun _ => port) :=
  product_time (internal_time hx hv) (options_time (GateTape.verts hx.fst))

variable {a : ∀ u, Labels (component (x u) (v u))}

theorem outside_time (ha : Runs e (fun u => port (a u))) :
    Runs e (fun u => ((a u).2.getD (a u).1.val).val) := by
  apply (ha.snd.getD ha.fst).congr
  intro u
  rcases a u with ⟨i,_|j⟩ <;> rfl

theorem weight_time {f : ∀ u, Amount (Fin (n u))}
    (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val))
    (hs : Runs e (fun u => (s u).val)) (ha : Runs e (fun u => port (a u)))
    (hf : Runs e (fun u => f u ((a u).2.getD (a u).1.val,(a u).1.val))) :
    Runs e (fun u => Return.weight (x u) (v u) (s u) (f u) (a u)) := by
  have hm := (region_time hx hv).mem (i := fun u => (a u).2.getD (a u).1.val) (outside_time ha)
  apply ((ha.snd.equal (.const none)).branch ((ha.fst.equal hs).branch (.const 1) (.const 0))
    (hm.branch (.const 0) hf)).congr
  intro u
  rcases a u with ⟨i,_|j⟩ <;> simp [port,Return.weight,Fin.val_inj]

theorem inward_time (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val))
    (hs : Runs e (fun u => (s u).val)) (ha : Runs e (fun u => port (a u))) :
    Runs e (fun u => Return.weight (x u) (v u) (s u) (x u) (a u)) :=
  weight_time hx hv hs ha (Reach.flow_time (v := fun u => (a u).1.val) hx (outside_time ha) ha.fst)

theorem outward_time (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val))
    (ht : Runs e (fun u => (t u).val)) (ha : Runs e (fun u => port (a u))) :
    Runs e (fun u => Return.weight (x u) (v u) (t u) (fun q => x u q.swap) (a u)) :=
  weight_time (f := fun u q => x u q.swap) hx hv ht ha
    (Reach.flow_time (u := fun u => (a u).1.val) hx ha.fst (outside_time ha))

variable (feas : ∀ u, PathFeasible (s u) (t u) (x u))

theorem exits_time (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val))
    (ht : Runs e (fun u => (t u).val)) :
    Scan e (fun u => Return.exits (List.finRange (n u)) (feas u) (v u))
      (fun _ j => port j.val) := by
  let L := fun u => Return.labels (List.finRange (n u)) (x u) (v u)
  let b := fun u => port (S := component (x u) (v u))
  have hw := outward_time (e := read L e b) (x := fun u => x u.w)
    (v := fun u => v u.w) (t := fun u => t u.w) (a := fun u => u.item)
    hx.capture hv.capture ht.capture (Runs.item _ _ _)
  exact restrict_time (L := L) (a := b) (P := fun u i => 0 < (exitPorts (feas u) (v u)).mass i)
    (f := fun u i => decide (0 < Return.weight (x u) (v u) (t u) (fun q => x u q.swap) i))
    (fun _ _ => by rw [decide_eq_true_eq,Return.weight_eq]; rfl)
    (ports_time hx hv) ((Runs.const 0).lt hw)

theorem entrances_time (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val))
    (hs : Runs e (fun u => (s u).val)) :
    Scan e (fun u => Return.entrances (List.finRange (n u)) (feas u) (v u))
      (fun _ j => port j.val) := by
  let L := fun u => Return.labels (List.finRange (n u)) (x u) (v u)
  let b := fun u => port (S := component (x u) (v u))
  have hw := inward_time (e := read L e b) (x := fun u => x u.w)
    (v := fun u => v u.w) (s := fun u => s u.w) (a := fun u => u.item)
    hx.capture hv.capture hs.capture (Runs.item _ _ _)
  exact restrict_time (L := L) (a := b) (P := fun u i => 0 < (entryPorts (feas u) (v u)).mass i)
    (f := fun u i => decide (0 < Return.weight (x u) (v u) (s u) (x u) i))
    (fun _ _ => by rw [decide_eq_true_eq,Return.weight_eq]; rfl)
    (ports_time hx hv) ((Runs.const 0).lt hw)

end ATSP.Runtime.ReturnTime
