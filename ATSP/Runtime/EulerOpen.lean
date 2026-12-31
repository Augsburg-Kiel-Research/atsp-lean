/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerProgram
public import ATSP.Path.Circuit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Open traversal after deleting the distinguished closing label

The record source only matters on labels of positive flow. The correctness
proof takes a join certificate for the aggregate built from those records,
so the machine has no need to reconstruct auxiliary network sites.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack
open Finset Path Network Attachment Prices Cslib.Algorithms.Lean.TSP

variable {V E : Type*} [DecidableEq V] [Fintype V] {s t : V} {x y : Amount V}
    {order : List V} {R : Finset V} {seed : R → Finset V}
    {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

theorem joined_walk (ho : ∀ i, i ∈ order) (hx : PathFeasible s t x)
    (hr : Representatives x R) (h : Joined x y s t R seed) :
    EulerWalk s t y (euler order s y) := by
  apply euler_spec ho h.integral h.boundary
  intro S nonempty hs ht
  by_contra! hle
  have hi := le_antisymm hle (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.integral.nonneg _)
  have out := boundary_div h.boundary S
  rw [hi,sub_zero,ite_eq_right hs,ite_eq_right ht,sub_zero] at out
  have closed := closed_of_no_entry h.integral.nonneg out hi
  apply hs
  refine join_closed hx h.boundary h.integral.nonneg h.support closed (fun i => ?_) nonempty
  obtain ⟨v,hv,hi'⟩ := hr.all i
  rw [component_eq hi']
  obtain ⟨hu,he⟩ := h.lift S closed ⟨v,hv⟩
  exact he.lift hu

variable [DecidableEq E] {z : E → ℚ} {ids : List E} {r : E} {p : E → V × List V}
    {A : Type} [DecidableEq A]

def openAmount (ids : List E) (r : E) (z : E → ℚ) (p : E → V × List V) : Amount V :=
  fun a => ∑ i ∈ ids.toFinset, omitClosing z r i * visits (p i).1 (p i).2 a

def openInput (f : V ↪ A) (order : List V) (s t : V) (ids : List E)
    (r : E) (z : E → ℚ) (p : E → V × List V) : Input A :=
  encode f order s t s [] ids (omitClosing z r) (fun i => (p i).1) (fun i => (p i).2)

theorem open_eq (f : V ↪ A) (s t : V) (p : E → V × List V) (r : E)
    (ho : ∀ i, i ∈ order) (nd : ids.Nodup) (hi : ∀ i, ∃ k : ℕ, z i = k)
    (hle : ∀ i, i ≠ r → (p i).2 ≠ [] → z i ≤ (limit (Fintype.card V) : ℚ)) :
    execute (openInput f order s t ids r z p) =
      (shortcut s t (euler order s (openAmount ids r z p))).map f := by
  have integ (i) : ∃ k : ℕ, omitClosing z r i = k := by
    unfold omitClosing
    split
    · exact ⟨0,by simp⟩
    · exact hi i
  have le (i) (hp : (p i).2 ≠ []) : omitClosing z r i ≤ (limit order.length : ℚ) := by
    unfold omitClosing
    split
    · exact Nat.cast_nonneg _
    · next ne => exact (hle i ne hp).trans (Nat.cast_le.mpr (limit_le ho))
  have eq := program_sum f order s t s [] (fun i => (p i).1) nd integ
    (w := fun i => (p i).2) le
  rw [visits,zero_add] at eq
  unfold execute openInput encode
  rw [List.length_map]
  exact eq

theorem open_spec (f : V ↪ A) (ho : ∀ i, i ∈ order) (nd : ids.Nodup)
    (hi : ∀ i, ∃ k : ℕ, z i = k)
    (hle : ∀ i, i ≠ r → (p i).2 ≠ [] → z i ≤ (limit (Fintype.card V) : ℚ))
    (hx : PathFeasible s t x) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x Y π)
    (h : Joined x (openAmount ids r z p) s t R seed)
    {B : ℚ} (hb : price (toll Y) (openAmount ids r z p) ≤ B) :
    let ys := shortcut s t (euler order s (openAmount ids r z p))
    execute (openInput f order s t ids r z p) = ys.map f ∧
      Hamiltonian s t ys ∧ walkCost c.cost s ys t ≤ B - (π t - π s) := by
  obtain ⟨ham,le⟩ := (joined_walk ho hx hr h).shortcut_spec c
  rw [terminal_tolls H h.boundary h.integral.nonneg h.support] at le
  exact ⟨open_eq f s t p r ho nd hi hle,ham,le.trans (sub_le_sub hb le_rfl)⟩

end ATSP.Runtime.EulerStack
