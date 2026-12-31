/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerRecord
public import ATSP.Runtime.EulerTrim
public import ATSP.Runtime.EulerLocate
public import ATSP.Runtime.EulerPlacement

/-! # Exact decoding of wire and gate records from a scaled ledger -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerRecord
open EulerPaths EulerStack ATSP.Machine Scaled Deletion Network Placement
open Pricing (vertex)
open Prices.Compact (Point prices)

variable {J : Type} {n m : ℕ} {x : Amount (Fin n)} {B : Finset (Fin n)}
    {p : Point (Fin n)} {σ τ : ℚ} {f : Fin m → Node x (prices p B)}
    {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin m → Tariff (Fin n)} {es : List D.E}
    {C : Circuit (Vertex D) (Arc D)} {z : Arc D → ℚ}

def context (vs : List (Fin n)) (x : Amount (Fin n)) (p : Point (Fin n))
    (B : Finset (Fin n)) : NetworkData :=
  ((n,vs.map (vertex n)),Flat.vector x,Pricing.ledger p B)

def wire (key : Key (Fin n) m ↪ J) (C : Circuit (Vertex D) (Arc D))
    (z : Arc D → ℚ) (e : D.E) : Wire J :=
  (( (atGate key (unsplit (C.edge (.inl e)).1),atGate key (unsplit (C.edge (.inl e)).2)),
     z (.inl e)),((left D e).val,(right D e).val),decide (e.2 = Layout.center m))

def gate (key : Key (Fin n) m ↪ J) (f : Fin m → Node x (prices p B))
    (a : Fin m → Tariff (Fin n)) (z : Key (Fin n) m → ℚ) (k : Key (Fin n) m) : Gate J :=
  let v := f k.1
  ((key k,z k),(pack (vertex n) v.zone,v.i.val,v.j.val,v.l.map (vertex n)),
    (key (k.1,swing (Fin n)),key (k.1,core (Fin n))),(a k.1).move,z (k.1,swing (Fin n)))

theorem plain_eq (key : Key (Fin n) m ↪ J) (C : Circuit (Vertex D) (Arc D))
    (z : Arc D → ℚ) (gates : Key (Fin n) m → List (Fin n)) (e : D.E) :
    plain (wire key C z e) =
      label (vertex n) (z (.inl e),left D e,walks D gates (.inl e)) := by
  by_cases h : e.2 = Layout.center m <;>
    simp [plain,wire,label,walks,h,right,vertex]

variable [DecidableEq J]

theorem selected (key : Key (Fin n) m ↪ J) (f : Fin m → Node x (prices p B))
    (a : Fin m → Tariff (Fin n)) (z : Key (Fin n) m → ℚ) (k : Key (Fin n) m) :
    decide (key k = selectHost (gate key f a z k).2.2) =
      decide (k.2 = if (a k.1).move && decide (z (k.1,swing (Fin n)) ≠ 0)
        then swing (Fin n) else core (Fin n)) := by
  have aux (b : Bool) :
      decide (key k = if b then key (k.1,swing (Fin n)) else key (k.1,core (Fin n))) =
        decide (k.2 = if b then swing (Fin n) else core (Fin n)) := by
    rcases k with ⟨i,g⟩
    cases b <;> simp [key.injective.eq_iff]
  exact aux ((a k.1).move && decide (z (k.1,swing (Fin n)) ≠ 0))

theorem gate_eq (key : Key (Fin n) m ↪ J) (hc : C = D.program (ATSP.Path.toll (prices p B)) a)
    (hz : C.Rounding z) (r : Fin n) (full : ∀ i, i ∈ es)
    (vs : List (Fin n)) (k : Key (Fin n) m) :
    let loc := place hc hz r full
    render (context vs x p B) r.val ((es.map (wire key C z)).map into)
      ((es.map (wire key C z)).map out) (gate key f a (z ∘ Sum.inr) k) =
      label (vertex n) (z (.inr k),loc.start k,
        Expand.gateWalk vs (Sparse.edge p B) loc a k) := by
  let loc := place hc hz r full
  have hi : endpoint r.val (key k) ((es.map (wire key C z)).map into) =
      vertex n (loc.start k) := by
    rw [List.map_map]
    exact endpoint_eq (vertex n) key (fun e => unsplit (C.edge (.inl e)).2)
      (z ∘ Sum.inl) (right D) r es k
  have ho : endpoint r.val (key k) ((es.map (wire key C z)).map out) =
      vertex n (loc.stop k) := by
    rw [List.map_map]
    exact endpoint_eq (vertex n) key (fun e => unsplit (C.edge (.inl e)).1)
      (z ∘ Sum.inl) (left D) r es k
  let host := if (a k.1).move && decide (z (.inr (k.1,swing (Fin n))) ≠ 0)
    then swing (Fin n) else core (Fin n)
  have he := link_eq (f := vertex n) (x := x) (D := (f k.1).zone)
    (c := Sparse.edge p B) (grid_primal x) (packed_mem (vertex n) (f k.1).zone)
    (grid_toll p B) vs (f k.1).i (f k.1).j (f k.1).l (loc.start k) (loc.stop k)
    (decide (k.2 = host))
  rw [Fintype.card_fin] at he
  intro _
  unfold render
  dsimp only
  rw [show (gate key f a (z ∘ Sum.inr) k).1.1 = key k from rfl,hi,ho,selected]
  exact congrArg (fun l => (z (.inr k),vertex n (loc.start k),l)) he

end ATSP.Runtime.EulerRecord
