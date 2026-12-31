/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionEntries
public import ATSP.Runtime.ReturnTimeRegionBounds

/-! # Constructing the graph inputs required for splicing -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}

theorem assembled (h : Readable e z)
    (hp : Ready e (fun t => (z t).q.P))
    (bound : ∀ t a, (z t).q.x a ≤ (Capacity.cap (Fintype.card (Fin (z t).n)) : ℚ))
    (hr : ∀ f : ∀ t, (z t).B.Z, Query e (fun t => (z t).joint) f →
      Scan e (fun t => (z t).joints) (fun t i =>
        partCode (Return.records (z t).B (z t).q.L (z t).wires (f t) i))) :
    Reach.HasOrder e (fun t => Return.compute (z t).q.full (z t).q.C (z t).q.T
      (z t).q.d (z t).q.rep (z t).q.hl (z t).ord) := by
  refine wiring_time (A := HubID) (B := JointID)
    (U := fun t => (z t).H) (E := fun t => (z t).J)
    (c := fun t => (z t).q.c) (P := fun t => (z t).q.P)
    (G := fun t => (z t).graph)
    (a := fun t => (z t).A) (b := fun t => (z t).C)
    (vs := fun t => (z t).hubs) (es := fun t => (z t).joints)
    (regional := fun t => Return.records (z t).B (z t).q.L (z t).wires)
    h.core h.roots hp (fun t => (z t).q.rep) (fun t => (z t).q.H)
    (fun t => (z t).q.hl) (fun t => (z t).q.hu) h.scale
    (fun t => Return.hubs_full (z t).ord) (fun t => Return.joints_full (z t).ord)
    (hubs_time h) (entries_time h) (fun t => (z t).mass_bound (bound t)) ?_ hr
  constructor
  intro Γ S _ g p i _ hi
  exact (Runs.const none).pair (some_time hi)

end Region

end ATSP.Runtime.ReturnTime
