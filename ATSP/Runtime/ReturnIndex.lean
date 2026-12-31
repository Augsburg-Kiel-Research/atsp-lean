/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnClip
public import ATSP.Runtime.OrderedIndex

/-! # Enumerating every hub, wire and gate in the ordered open ledger -/

set_option synthInstance.maxSize 8192
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Network ATSP.Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
    {P : ReturnPlan hx R} {σ τ : ℚ} {vs : List V}

def enlarged (vs : List V) := none :: vs.map some

omit [DecidableEq V] [Fintype V] in
theorem enlarged_full (full : ∀ i, i ∈ vs) : ∀ a, a ∈ enlarged vs
  | none => List.mem_cons_self
  | some i => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,full i,rfl⟩)

def OrderedData (full : ∀ i, i ∈ vs) (B : Adjusted P Y σ τ) :=
  ordered (enlarged vs) (enlarged_full full) B.D = B.D

variable {full : ∀ i, i ∈ vs} {B : Adjusted P Y σ τ} (h : OrderedData full B)

include h in
theorem boundaries : (Strips.positions (enlarged vs) B.D).toFinset = B.D.positions := by
  rw [Ordered.positions_eq _ (enlarged_full full),show ordered _ _ B.D = B.D from h]

def cuts (h : OrderedData full B) : List B.D.positions :=
  (Strips.positions (enlarged vs) B.D).dedup.attachWith (· ∈ B.D.positions)
    (fun _ hm => by rw [← boundaries h]; exact List.mem_toFinset.mpr (List.mem_dedup.mp hm))

theorem cuts_full (h : OrderedData full B) (j : B.D.positions) : j ∈ cuts h := by
  rw [cuts,List.mem_attachWith,List.mem_dedup,← List.mem_toFinset,boundaries h]
  exact j.property

def packets (h : OrderedData full B) : List B.A :=
  (enlarged vs ×ˢ enlarged vs) ×ˢ cuts h

def wires (h : OrderedData full B) : List B.E := packets h ×ˢ List.finRange (B.n+B.n+1)

def keys (vs : List V) (B : Adjusted P Y σ τ) : List B.G :=
  List.finRange B.n ×ˢ Strips.order (enlarged vs)

def hubs (h : OrderedData full B) : List (Hub V B.U B.G) :=
  let places := either (enlarged vs) (packets h ×ˢ List.finRange (B.n+B.n))
  let ends := (enlarged vs ×ˢ enlarged vs) ×ˢ [false,true]
  either (either places (keys vs B ×ˢ [false,true])) ends

def joints (h : OrderedData full B) : List (Joint B.E B.G) :=
  either (wires h) (either (wires h) (keys vs B))

theorem packets_full (h : OrderedData full B) (a : B.A) : a ∈ packets h :=
  List.mem_product.mpr ⟨List.mem_product.mpr ⟨enlarged_full full _,enlarged_full full _⟩,
    cuts_full h _⟩

theorem wires_full (h : OrderedData full B) (a : B.E) : a ∈ wires h :=
  List.mem_product.mpr ⟨packets_full h _,List.mem_finRange _⟩

theorem keys_full (full : ∀ i, i ∈ vs) (B : Adjusted P Y σ τ) (a : B.G) : a ∈ keys vs B :=
  List.mem_product.mpr ⟨List.mem_finRange _,Strips.order_full (enlarged_full full) _⟩

theorem hubs_full (h : OrderedData full B) (a : Hub V B.U B.G) : a ∈ hubs h := by
  have hb : ∀ i : Bool, i ∈ [false,true] := by intro i; cases i <;> simp
  exact either_full (either_full (either_full (enlarged_full full)
    (fun _ => List.mem_product.mpr ⟨packets_full h _,List.mem_finRange _⟩))
    (fun _ => List.mem_product.mpr ⟨keys_full full B _,hb _⟩))
    (fun _ => List.mem_product.mpr ⟨List.mem_product.mpr
      ⟨enlarged_full full _,enlarged_full full _⟩,hb _⟩) a

theorem joints_full (h : OrderedData full B) (a : Joint B.E B.G) : a ∈ joints h :=
  either_full (wires_full h) (either_full (wires_full h) (keys_full full B)) a

end ATSP.Runtime.Return
