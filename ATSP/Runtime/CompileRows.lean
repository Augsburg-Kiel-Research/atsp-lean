/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Circuit

/-! # Circuit rows in any supplied label order

Store the two endpoints, integral bounds, signed toll and fractional
witness together. A row is addressed by its label, so parallel wires
and loops cause no collisions.
-/

@[expose] public section
namespace ATSP.Runtime.Compile
open Network

variable {U E : Type*}

structure Row (U : Type*) where
  edge : U × U
  low : ℤ
  high : ℤ
  toll : ℚ
  mass : ℚ

variable [Fintype E] (C : Circuit U E)

def row (e : E) : Row U := ⟨C.edge e,C.low e,C.high e,C.toll e,C.mass e⟩

def table (L : List E) := L.map fun e => (e,row C e)

theorem table_length (L : List E) : (table C L).length = L.length := List.length_map _

variable [DecidableEq E] {L : List E} (full : ∀ e, e ∈ L)

theorem find_eq (e : E) (he : e ∈ L) :
    (table C L).find? (fun p => decide (p.1 = e)) = some (e,row C e) := by
  cases h : (table C L).find? (fun p => decide (p.1 = e)) with
  | none =>
    have hm : (e,row C e) ∈ table C L := List.mem_map.mpr ⟨e,he,rfl⟩
    exact ((List.find?_eq_none.mp h _ hm) (decide_eq_true rfl)).elim
  | some p =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have hf := List.find?_some h
    have hj : j = e := of_decide_eq_true hf
    rw [hj]

/-- On an empty label type no lookup is required. The table therefore
needs no default vertex or dummy edge. -/
def values : E → Row U :=
  let t := table C L
  fun e => ((t.find? (fun p => decide (p.1 = e))).get
    (by change ((table C L).find? _).isSome = true; rw [find_eq C e (full e)]; rfl)).2

theorem values_eq : values C full = row C := by
  funext e
  simp [values,find_eq C e (full e)]

def materialize : Circuit U E :=
  let v := values C full
  have he : v = row C := values_eq C full
  { edge := fun e => (v e).edge
    low := fun e => (v e).low
    high := fun e => (v e).high
    toll := fun e => (v e).toll
    mass := fun e => (v e).mass
    range := by rw [he]; exact C.range
    low_nn := by rw [he]; exact C.low_nn
    balanced := by rw [he]; exact C.balanced }

theorem materialize_eq : materialize C full = C := by
  simp only [materialize,values_eq]
  rfl

end ATSP.Runtime.Compile
