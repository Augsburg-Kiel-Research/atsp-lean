/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnOrder
public import ATSP.Runtime.Sparse
public import ATSP.Path.Traverse
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Regional tolls and projection to the original orientation

The subdivided network has exactly one extra marker per representative.
Evaluate its prices by a sparse sum. A gate in reversed orientation is
projected by reversing the full walk before dropping its first vertex.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices
open ATSP.Prices.Compact (Point)

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}

def markedSum (x : Amount V) (R : Finset V) (p : Point V) (s t : V)
    (f : Finset (Option V) → ℚ) :=
  (∑ A ∈ Sparse.shores p {s,t}, Compact.prices p {s,t} A * f (embed A.val)) +
    ∑ i ∈ R, f (embed (region x i))

theorem markedSum_eq (x : Amount V) (R : Finset V) (p : Point V) (s t : V)
    (f : Finset (Option V) → ℚ) :
    markedSum x R p s t f = ∑ A, Rooted.prices x R (Compact.prices p {s,t}) A * f A.val := by
  have he := Sparse.sum p {s,t} (fun A y => y * f (embed A.val)) (by simp)
  simp only [markedSum,he,region_eq]
  rw [Rooted.dot x R _ (fun A => f A.val),← sum_coe_sort R (fun i => f (embed (component x i)))]
  rfl

def markedEdge (x : Amount V) (R : Finset V) (p : Point V) (s t : V) (i j : Option V) :=
  markedSum x R p s t (fun A => (enters A (i,j) + enters A (j,i)) / 2)

theorem markedEdge_eq (x : Amount V) (R : Finset V) (p : Point V) (s t : V) :
    markedEdge x R p s t = toll (Rooted.prices x R (Compact.prices p {s,t})) := by
  funext i j
  simp only [markedEdge,markedSum_eq,← mul_div_assoc,toll]

def projectWalk (t : V) (o : Bool) (a : Option V) (l : List (Option V)) :=
  (if o then (a :: l).reverse.tail else l).map (fun i => i.getD t)

theorem projectWalk_spec {o : Bool} {v : V} {a b : Option V} {l : List (Option V)}
    (h : Route (directed o hx) (embed (component x v)) a b l)
    (Y : Shore {s,t} → ℚ) (R : Finset V) :
    let m := projectWalk t o a l
    SupportWalk x (endsAt t o a b).1 (endsAt t o a b).2 m ∧
      Network.charge (toll Y) (endsAt t o a b).1 m =
        Network.charge (toll (Rooted.prices x R Y)) a l ∧
      ∀ k ∈ a :: l, k.getD t ∈ (endsAt t o a b).1 :: m := by
  cases a with
  | none => exact (none_out h.start).elim
  | some i =>
    cases b with
    | none => exact (none_out h.stop).elim
    | some j =>
      have he (m : List V) : (m.map some).map (fun k => k.getD t) = m := by
        simp [List.map_map,Function.comp_def]
      have hv (i : V) (m : List V) (k : Option V) (hk : k ∈ some i :: m.map some) :
          k.getD t ∈ i :: m := by
        rcases List.mem_cons.mp hk with rfl|hk
        · exact List.mem_cons_self
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hk
        exact List.mem_cons_of_mem _ hu
      cases o with
      | false =>
        obtain ⟨m,rfl,hm,hc⟩ := Rooted.project Y R h
        simp only [projectWalk,Bool.false_eq_true,ite_false,he]
        exact ⟨hm.walk,hc.symm,hv _ _⟩
      | true =>
        obtain ⟨p,hp,eq,hc⟩ := turn_route (Rooted.prices x R Y) h
        obtain ⟨m,rfl,hm,hp⟩ := Rooted.project Y R hp
        simp only [projectWalk,ite_true,← eq,List.tail_cons,he]
        exact ⟨hm.walk,hp.symm.trans hc,fun k hk =>
          hv j m k (by rw [eq]; exact List.mem_reverse.mpr hk)⟩

end ATSP.Runtime.Return
