/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionCuts

/-! # Encodings and enumeration of the regional graph -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

abbrev PlaceID := Either ℕ WireID
abbrev PostID := Either PlaceID (ID × Bool)
abbrev HubID := Either PostID StationCode
abbrev JointID := Either WireID (Either WireID ID)
abbrev Entry := ArcRecord HubID JointID

namespace Task
variable (z : Task)
abbrev H := Hub (Fin z.n) z.U z.G
abbrev J := Joint z.E z.G
abbrev hubs := Return.hubs z.ord
abbrev joints := Return.joints z.ord
abbrev graph := Return.graph z.B

def place : z.U → PlaceID := eitherCode (vertex z.n) (fun p => (z.label p.1,p.2.val))
def post := eitherCode z.place (fun p : z.G × Bool => (key p.1,p.2))
def hub : z.H → HubID := eitherCode z.post stationCode
def joint : z.J → JointID := eitherCode z.wire (eitherCode z.wire key)
def entry (i : z.J) : Entry :=
  (z.joint i,z.hub (z.graph.edge i).1,z.hub (z.graph.edge i).2,
    z.graph.fixed i,z.graph.mass i,z.graph.cost i)

theorem label_inj : Function.Injective z.label := by
  rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  simp [label,(vertex z.n).injective.eq_iff]

theorem wire_inj : Function.Injective z.wire := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  simp [wire,z.label_inj.eq_iff,Fin.val_inj]

theorem hub_inj : Function.Injective z.hub := by
  refine either_inj (either_inj (either_inj (vertex z.n).injective ?_) ?_) ?_
  · rintro ⟨a,i⟩ ⟨b,j⟩
    simp [z.label_inj.eq_iff,Fin.val_inj]
  · rintro ⟨a,i⟩ ⟨b,j⟩
    simp
  · rintro ⟨⟨_|a,_|b⟩,i⟩ ⟨⟨_|c,_|d⟩,j⟩ <;> simp [stationCode,Fin.val_inj]

theorem joint_inj : Function.Injective z.joint :=
  either_inj z.wire_inj (either_inj z.wire_inj key.injective)

def A : z.H ↪ HubID := ⟨z.hub,z.hub_inj⟩
def C : z.J ↪ JointID := ⟨z.joint,z.joint_inj⟩
end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
theorem places (h : Readable e z) :
    Scan e (fun t => Return.either (z t).L ((Return.packets (z t).ord).product
      (List.finRange (z t).stages))) (fun t => (z t).place) := by
  apply either_time
  · exact h.order.map (fun t a => (z t).place (.inl a))
      ((some_time (Runs.item _ _ _)).pair (.const none))
  · have l := Scan.product (Scan.product h.order h.order) (cuts_time h)
    exact (l.product (GateTape.verts h.stages)).map (fun t a => (z t).place (.inr a))
      ((Runs.const none).pair (some_time (Runs.item _ _ _)))

theorem posts (h : Readable e z) :
    Scan e (fun t => Return.either (Return.either (z t).L
      ((Return.packets (z t).ord).product (List.finRange (z t).stages)))
      ((z t).keys.product [false,true])) (fun t => (z t).post) := by
  apply either_time
  · exact (places h).map (fun t a => (z t).post (.inl a))
      ((some_time (Runs.item _ _ _)).pair (.const none))
  · exact ((keys_time h.order h.count).product bool_time).map (fun t a => (z t).post (.inr a))
      ((Runs.const none).pair (some_time (Runs.item _ _ _)))

theorem optional_time {n : Ω → ℕ} {a : ∀ t, V (n t)}
    (ha : Runs e (fun t => vertex (n t) (a t))) :
    Runs e (fun t => (a t).map Fin.val) := by
  apply ((ha.equal (.const 0)).branch (.const none)
    (some_time (ha.subN (.const 1)))).congr
  intro t
  cases a t <;> simp

theorem hubs_time (h : Readable e z) : Scan e (fun t => (z t).hubs) (fun t => (z t).hub) := by
  apply either_time
  · exact (posts h).map (fun t a => (z t).hub (.inl a))
      ((some_time (Runs.item _ _ _)).pair (.const none))
  · have l := h.order.map (fun _ a => a.map Fin.val)
      (optional_time (Ω := Cursor (fun t => (z t).L)) (n := fun u => (z u.w).n) (a := fun u => u.item) (Runs.item _ _ _))
    exact ((l.product l).product bool_time).map (fun t a => (z t).hub (.inr a))
      ((Runs.const none).pair (some_time (Runs.item _ _ _)))

end Region

end ATSP.Runtime.ReturnTime
