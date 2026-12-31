/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerShortest
public import ATSP.Runtime.TariffTime

/-! # Constructing the support matrix from the original primal vector -/

set_option synthInstance.maxSize 8192
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine

def pairs (n : ℕ) := (List.range n).product (List.range n)

def grid (n : ℕ) (g : ℕ → ℕ → ℚ) : Matrix ℕ :=
  (pairs n).map fun p => (p,g p.1 p.2)

theorem grid_value {n : ℕ} (g : ℕ → ℕ → ℚ) (i j : Fin n) :
    value (grid n g) (i.val,j.val) = g i.val j.val := by
  have hp : (i.val,j.val) ∈ pairs n := by simp [pairs]
  have hm : ((i.val,j.val),g i.val j.val) ∈ grid n g := List.mem_map.mpr ⟨_,hp,rfl⟩
  have hu (q : ℚ) (h : ((i.val,j.val),q) ∈ grid n g) : q = g i.val j.val := by
    obtain ⟨p,_,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  rw [value,read_list hm hu]
  rfl

theorem grid_primal {n : ℕ} (x : Amount (Fin n)) (i j : Fin n) :
    value (grid n (Pricing.val n (Flat.vector x))) (i.val,j.val) = x (i,j) :=
  (grid_value _ i j).trans (Pricing.val_vector _ i j)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}

theorem pairs_time (hn : Runs e n) : Runs e (fun x => pairs (n x)) := by
  have h := hn.range
  refine h.selectMany (fun x i => (List.range (n x)).map fun j => (i,j)) ?_
  have hi := Runs.slot (u := fun x => List.range (n x)) (e := e)
  have hj : Runs (Machine.read (fun x => List.range (n x)) e (fun _ i => i))
      (fun p => List.range (n p.w)) := h.capture
  exact hj.select (fun i j => (i.item,j)) (hi.capture.pair .slot)

theorem grid_time {g : Ω → ℕ → ℕ → ℚ} (hn : Runs e n)
    (h : Runs (read (fun x => pairs (n x)) e (fun _ i => i))
      (fun p => g p.w p.item.1 p.item.2)) :
    Runs e (fun x => grid (n x) (g x)) :=
  (pairs_time hn).select (fun x p => (p,g x p.1 p.2)) (Runs.slot.pair h)

theorem primal_time {l : Ω → List ℚ} (hn : Runs e n) (hl : Runs e l) :
    Runs e (fun x => grid (n x) (Pricing.val (n x) (l x))) :=
  grid_time hn (Pricing.val_time hn.capture hl.capture Runs.slot.fst Runs.slot.snd)

end ATSP.Runtime.EulerPaths
