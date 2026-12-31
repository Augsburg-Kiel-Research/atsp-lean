/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Locations
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Locating the endpoints of a gate by scanning labelled wires

The two sides are scanned independently. The list may have repetitions.
An unused side receives the supplied default vertex.
-/

@[expose] public section
namespace ATSP.Runtime.Placement
open Finset Network

variable {U E G V : Type*} [DecidableEq U] [DecidableEq G]

/-- First matching wire and the exact number of tests performed. -/
def scan (d : E → U ⊕ G) (x : E → ℚ) (g : G) : List E → Option E × ℕ
  | [] => (none,0)
  | e :: l =>
    if d e = .inr g ∧ x e ≠ 0 then (some e,1)
    else let p := scan d x g l; (p.1,p.2+1)

def locate (d : E → U ⊕ G) (x : E → ℚ) (w : E → V) (r : V) (l : List E) (g : G) :=
  ((scan d x g l).1.map w).getD r

theorem steps (d : E → U ⊕ G) (x : E → ℚ) (g : G) (l : List E) :
    (scan d x g l).2 ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [scan,List.length_cons]
    split
    · exact Nat.succ_pos _
    · exact Nat.succ_le_succ ih

variable {d : E → U ⊕ G} {x : E → ℚ} {g : G} {i : E} {l : List E}

theorem first (unique : ∀ j, d j = .inr g → x j ≠ 0 → j = i)
    (hi : d i = .inr g) (ho : x i ≠ 0) (hm : i ∈ l) :
    (scan d x g l).1 = some i := by
  induction l with
  | nil => simp at hm
  | cons j l ih =>
    rw [scan]
    split
    · next hj => exact congrArg some (unique j hj.1 hj.2)
    · next hj =>
      apply ih
      exact (List.mem_cons.mp hm).resolve_left (fun h => hj (h ▸ And.intro hi ho))

variable [Fintype E]

theorem scan_for (full : ∀ e, e ∈ l) (hz : ∀ e, ∃ k : ℕ, x e = k)
    (hu : throughput d x g ≤ 1) (hi : d i = .inr g) (ho : x i ≠ 0) :
    (scan d x g l).1 = some i := by
  obtain ⟨j,_,_,unique⟩ := used_label d hz hu (label_for hz hi ho)
  exact first (fun e he hx => (unique e he hx).trans (unique i hi ho).symm) hi ho (full i)

theorem locate_for (w : E → V) (r : V) (full : ∀ e, e ∈ l) (hz : ∀ e, ∃ k : ℕ, x e = k)
    (hu : throughput d x g ≤ 1) (hi : d i = .inr g) (ho : x i ≠ 0) :
    locate d x w r l g = w i := by
  rw [locate,scan_for full hz hu hi ho]
  rfl

theorem scan_unit (full : ∀ e, e ∈ l) (hz : ∀ e, ∃ k : ℕ, x e = k)
    (hu : throughput d x g ≤ 1) (hp : 0 < throughput d x g) :
    ∃ e, (scan d x g l).1 = some e ∧ d e = .inr g ∧ x e = 1 := by
  obtain ⟨e,he,hx,unique⟩ := used_label d hz hu hp
  exact ⟨e,first unique he (hx.trans_ne one_ne_zero) (full e),he,hx⟩

/-- Recover ordinary incidence from the two copies of each gate in the
compiled circuit. No action table is needed by the scan. -/
def unsplit : U ⊕ G × Bool → U ⊕ G := Sum.map id Prod.fst

omit [DecidableEq U] [DecidableEq G] in
theorem unsplit_port (b : Bool) (v : U ⊕ G) : unsplit (port b v) = v := by
  cases v <;> rfl

variable [Fintype G]

def incoming (C : Circuit (U ⊕ G × Bool) (E ⊕ G)) (e : E) :=
  unsplit (C.edge (.inl e)).2

def outgoing (C : Circuit (U ⊕ G × Bool) (E ⊕ G)) (e : E) :=
  unsplit (C.edge (.inl e)).1

variable {A : Gates U E G} {u : E → ℚ} {v : G → ℚ} {z : E ⊕ G → ℚ}

theorem start_for (full : ∀ e, e ∈ l) (h : (A.circuit u v).Rounding z)
    (w : E → V) (r : V) (hi : (A.wire i).2 = .inr g) (ho : z (.inl i) ≠ 0) :
    locate (incoming (A.circuit u v)) (z ∘ Sum.inl) w r l g = w i := by
  have he : incoming (A.circuit u v) = fun e => (A.wire e).2 :=
    funext fun _ => unsplit_port false _
  rw [he]
  exact locate_for w r full (fun _ => h.integral _)
    ((Gates.labels h g).2.1.trans_le (Gates.labels h g).2.2.2) hi ho

theorem stop_for (full : ∀ e, e ∈ l) (h : (A.circuit u v).Rounding z)
    (w : E → V) (r : V) (hi : (A.wire i).1 = .inr g) (ho : z (.inl i) ≠ 0) :
    locate (outgoing (A.circuit u v)) (z ∘ Sum.inl) w r l g = w i := by
  have he : outgoing (A.circuit u v) = fun e => (A.wire e).1 :=
    funext fun _ => unsplit_port true _
  rw [he]
  exact locate_for w r full (fun _ => h.integral _)
    ((Gates.labels h g).2.2.1.trans_le (Gates.labels h g).2.2.2) hi ho

def work (C : Circuit (U ⊕ G × Bool) (E ⊕ G)) (z : E ⊕ G → ℚ) (l : List E) :=
  ∑ g, ((scan (incoming C) (z ∘ Sum.inl) g l).2 + (scan (outgoing C) (z ∘ Sum.inl) g l).2)

theorem work_le (C : Circuit (U ⊕ G × Bool) (E ⊕ G)) (z : E ⊕ G → ℚ) (l : List E) :
    work C z l ≤ Fintype.card G * (2 * l.length) := by
  apply (sum_le_sum (s := univ) (g := fun _ => 2 * l.length)
    (fun g _ => (Nat.add_le_add (steps (incoming C) (z ∘ Sum.inl) g l)
      (steps (outgoing C) (z ∘ Sum.inl) g l)).trans_eq (two_mul _).symm)).trans
  simp

end ATSP.Runtime.Placement
