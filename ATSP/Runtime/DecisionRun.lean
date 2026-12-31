/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DecisionData

/-! # Special-walk selection directly from compact prices

A request contains the original local block, the two arc amounts,
a complete vertex order, and the hypotheses of the special branch.
The diameter, scale row, profiles, and both label systems are computed
inside the procedure. Only the list of support walks remains an input.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Path ATSP.Local Prices Deletion ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point)

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {p : Point V} {s : Scales.Row}

structure Request (x φ : Amount V) (p : Point V) (B S T : Finset V) where
  order : List V
  full : ∀ i, i ∈ order
  nodup : order.Nodup
  c : DirectedMetric V
  π : V → ℚ
  sys : System 0 (arcCost c) x (Prices.Compact.prices p B) π
  feasible : TourFeasible x
  block : Block x (Prices.Compact.prices p B) S T
  proper : T ≠ univ
  nn : ∀ e, 0 ≤ φ e
  le : ∀ e, φ e ≤ x e
  cmp : incoming φ T ≤ outgoing φ T

namespace Request
variable (q : Request x φ p B S T)

def pair : Option (V × V) := Paths.farthest q.order x T (Sparse.edge p B)

def distance (e : V × V) : ℚ := Paths.dist q.order x T (Sparse.edge p B) e

theorem pair_spec :
    ∃ a : V × V, q.pair = some a ∧ a.1 ∈ T ∧ a.2 ∈ T ∧
      Diameter x (Prices.Compact.prices p B) T a.1 a.2 (q.distance a) := by
  obtain ⟨i,j,h,hi,hj,hd⟩ := Paths.diameter_spec q.full q.sys.nonneg q.block
  exact ⟨(i,j),by rw [pair,Sparse.edge_eq,h],hi,hj,by rw [distance,Sparse.edge_eq]; exact hd⟩

theorem pair_present : q.pair.isSome := by
  obtain ⟨a,ha,_⟩ := q.pair_spec
  rw [ha]
  rfl

def endpoints : V × V := q.pair.get q.pair_present

def diameter := q.distance q.endpoints

theorem diameter_spec : q.endpoints.1 ∈ T ∧ q.endpoints.2 ∈ T ∧
    Diameter x (Prices.Compact.prices p B) T q.endpoints.1 q.endpoints.2 q.diameter := by
  obtain ⟨a,ha,h⟩ := q.pair_spec
  have he : q.endpoints = a := Option.some.inj ((Option.some_get q.pair_present).trans ha)
  rw [diameter,he]
  exact h

def probe : Option Scales.Row :=
  match Scale.rowFor (1/outgoing φ T) 2 Scales.rows with
  | none => none
  | some w =>
    if 0 < q.diameter ∧ 0 < incoming φ T ∧ outgoing φ T < 1/2 ∧
      117/200 + 1/100000000 < load w (incoming φ T) (outgoing φ T)
    then some w else none

theorem probe_iff :
    q.probe = some s ↔ Scale.rowFor (1/outgoing φ T) 2 Scales.rows = some s ∧
      0 < q.diameter ∧ 0 < incoming φ T ∧ outgoing φ T < 1/2 ∧
      117/200 + 1/100000000 < load s (incoming φ T) (outgoing φ T) := by
  unfold probe
  cases hr : Scale.rowFor (1/outgoing φ T) 2 Scales.rows with
  | none => simp
  | some w =>
    by_cases hw : w = s
    · subst w
      simp
    · simp [ite_eq_iff,hw]

theorem needed :
    (∃ w, q.probe = some w) ↔ Needs x φ (Prices.Compact.prices p B) T := by
  obtain ⟨hi,hj,hd⟩ := q.diameter_spec
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hr,hl,hp,he,hg⟩ := q.probe_iff.mp hw
    exact ⟨⟨_,hi,_,hj,_,hd,hl⟩,hp,he,w,hr,hg⟩
  · rintro ⟨⟨a,ha,b,hb,L,attain,hl⟩,hp,he,w,hr,hg⟩
    obtain ⟨l,hw,hc⟩ := hd.bounded _ ha _ hb
    exact ⟨w,q.probe_iff.mpr ⟨hr,hl.trans_le ((attain.attained _ hw).trans hc),hp,he,hg⟩⟩

def localData (hw : q.probe = some s) :
    Data x φ (Prices.Compact.prices p B) S T q.diameter s :=
  let d := q.diameter_spec
  let h := q.probe_iff.mp hw
  data q.order q.full (Sparse.edge p B) (Sparse.edge_eq p B) q.block q.sys q.feasible
    q.proper d.1 d.2.1 d.2.2 h.2.1 q.nn q.le h.2.2.1 q.cmp h.2.2.2.1 h.1 h.2.2.2.2

variable {C : List (Candidate x T)}

def onRow (hw : q.probe = some s) (hc : C.length ≤ budget (Fintype.card V) T.card) :=
  let h := q.probe_iff.mp hw
  build (q.localData hw) (Reach.active_spec p B).2 h.2.1 h.2.2.1 q.cmp h.2.2.2.1
    h.1 h.2.2.2.2 hc (vertices T q.order)

def run (C : List (Candidate x T)) (hc : C.length ≤ budget (Fintype.card V) T.card) :
    Option (Local.Decision x φ (Prices.Compact.prices p B) S T) :=
  match hw : q.probe with
  | none => none
  | some _ => q.onRow hw hc

theorem row_eq (hw : q.probe = some s)
    (hc : C.length ≤ budget (Fintype.card V) T.card) :
    q.run C hc = q.onRow hw hc := by
  unfold run
  split
  · next eq => rw [hw] at eq; contradiction
  · next w eq =>
    have : s = w := Option.some.inj (hw.symm.trans eq)
    subst w
    rfl

theorem run_spec (hw : q.probe = some s)
    (hc : C.length ≤ budget (Fintype.card V) T.card)
    (ok : ∃ H ∈ C, ∃ i j r k, (q.localData hw).succeeds H i j r k) :
    ∃ a, q.run C hc = some a ∧ a.H ∈ C ∧
      search (q.localData hw).toGenericData (Reach.active p B) C (vertices T q.order) =
        some ⟨a.H,a.x₀,a.y₀,a.r,a.k⟩ := by
  rw [q.row_eq hw hc]
  obtain ⟨hr,hl,hp,he,hg⟩ := q.probe_iff.mp hw
  exact build_spec _ (Reach.active_spec p B).2 hl hp q.cmp he hr hg hc
    (vertices_full q.full) ok

theorem size (hc : C.length ≤ budget (Fintype.card V) T.card) :
    (relevant (Reach.active p B) S T).card ≤ Fintype.card V ^ 2 ∧
      (trials C (vertices T q.order)).length ≤ limit (Fintype.card V) T.card :=
  ⟨(relevant_count _ _ _).trans (Reach.active_spec p B).1,
    trials_bound hc (vertices_nodup _ q.nodup)⟩

/-- On a special block the certificate guarantees that some bounded
candidate list makes the procedure finish with a validated decision. -/
theorem exists_input (hex : ∀ s ∈ Scales.rows, Table.Excluded s)
    (need : Needs x φ (Prices.Compact.prices p B) T) :
    ∃ (C : List (Candidate x T)) (hc : C.length ≤ budget (Fintype.card V) T.card),
      (trials C (vertices T q.order)).length ≤ limit (Fintype.card V) T.card ∧
      ∃ a, q.run C hc = some a ∧ a.H ∈ C := by
  obtain ⟨s,hw⟩ := q.needed.mpr need
  obtain ⟨D,hD,H,hH,i,j,r,k,ok⟩ := (q.localData hw).choose (hex s (q.localData hw).member)
  have hc : D.toList.length ≤ budget (Fintype.card V) T.card := by rwa [length_toList]
  obtain ⟨a,hs,hmem,_⟩ := q.run_spec hw hc ⟨H,mem_toList.mpr hH,i,j,r,k,ok⟩
  exact ⟨D.toList,hc,(q.size hc).2,a,hs,hmem⟩

end Request
end ATSP.Runtime.Decision
