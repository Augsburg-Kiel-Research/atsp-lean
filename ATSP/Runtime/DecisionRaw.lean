/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DecisionRun

/-! # A total evaluator for the adaptive picker

Actual deletion recursions also take inputs on which the local hypotheses
are unavailable. Check only the polynomial families of label and distance
bounds needed to construct the model. Correctness on legal requests follows
by identifying the computed structures with the validated ones.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point)

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {p : Point V} {s : Scales.Row} {i : V}

def checkPorts (x φ : Amount V) (T : Finset V) (i : T) (s : Scales.Row) :
    Option (Table.Labels (V × V) T s) :=
  let site (e : V × V) : T := if he : e.2 ∈ T then ⟨e.2,he⟩ else i
  let lo (e) := φ e * enters T e
  let up (e) := (x e - φ e) * enters T e
  if h : (∀ e, 0 ≤ up e) ∧ (∀ e, 0 ≤ lo e) ∧
      1 ≤ (∑ e, (up e + lo e)) ∧ 27/100 ≤ (∑ e, lo e) ∧ (∑ e, lo e) ≤ Table.rate s.e
  then some ⟨site,up,lo,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  else none

theorem checkPorts_eq (hx : TourFeasible x) (hi : i ∈ T) (proper : T ≠ univ)
    (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (large : 27/100 ≤ incoming φ T) (small : incoming φ T ≤ Table.rate s.e) :
    checkPorts x φ T ⟨i,hi⟩ s = some (ports (s := s) hx hi proper hn hle large small).table := by
  let P := (ports (s := s) hx hi proper hn hle large small).table
  unfold checkPorts
  dsimp only
  split
  · rfl
  · next bad => exact False.elim (bad ⟨P.up_nn,P.lo_nn,P.unit,P.large,P.small⟩)

def checkGeometry (order : List V) (full : ∀ i, i ∈ order) (T : Finset V) (d : T → T → ℚ) :
    Option (Table.Geometry T) :=
  if h : ∀ u v, 0 ≤ d u v ∧ d u v ≤ 1 then
    some (geometry (vertices T order) (vertices_full full) d h)
  else none

omit [Fintype V] in
theorem checkGeometry_eq (order : List V) (full : ∀ i, i ∈ order) (T : Finset V)
    (d : T → T → ℚ) (hd : ∀ u v, 0 ≤ d u v ∧ d u v ≤ 1) :
    checkGeometry order full T d = some (geometry (vertices T order) (vertices_full full) d hd) :=
  dite_eq_left hd

def raw (order : List V) (full : ∀ i, i ∈ order) (x φ : Amount V) (p : Point V)
    (B S T : Finset V) (C : List (Candidate x T)) : Option (Trial x T) :=
  match Paths.farthest order x T (Sparse.edge p B) with
  | none => none
  | some a =>
    if hi : a.1 ∈ T then
      match hr : Scale.rowFor (1/outgoing φ T) 2 Scales.rows with
      | none => none
      | some w =>
        if h : 0 < incoming φ T ∧ incoming φ T ≤ outgoing φ T ∧ outgoing φ T < 1/2 ∧
            117/200 + 1/100000000 < load w (incoming φ T) (outgoing φ T) then do
          let hs := (qualified h.1 h.2.1 h.2.2.1 hr h.2.2.2).1
          let L := Paths.dist order x T (Sparse.edge p B) a
          let G ← checkGeometry order full T (normalized order x T (Sparse.edge p B) L)
          let R ← checkPorts x φ T ⟨a.1,hi⟩ w
          let W ← checkPorts (rev x) (rev φ) T ⟨a.1,hi⟩ w
          let M := model (Table.bounds_of_mem hs) R W G
          let P := load w (incoming φ T) (outgoing φ T)
          let A := Reach.active p B
          (trials C (vertices T order)).find? fun u =>
            decide (2+P+1/100000000 - entry M P u.H.start u.H.stop u.x₀ u.y₀ u.r u.k ≤
              value A (Prices.Compact.prices p B) S L u.H)
        else none
    else none

namespace Request
variable (q : Request x φ p B S T)

theorem raw_eq (hw : q.probe = some s) (C : List (Candidate x T)) :
    raw q.order q.full x φ p B S T C =
      search (q.localData hw).toGenericData (Reach.active p B) C (vertices T q.order) := by
  obtain ⟨hi,hj,hd⟩ := q.diameter_spec
  obtain ⟨hr,hl,hp,he,hg⟩ := q.probe_iff.mp hw
  have farEq : Paths.farthest q.order x T (Sparse.edge p B) = some q.endpoints :=
    (Option.some_get q.pair_present).symm
  have h := qualified hp q.cmp he hr hg
  have spec := normalized_spec q.order q.full (Sparse.edge p B) (Sparse.edge_eq p B) q.block
    q.sys q.feasible q.proper hi hj hd hl
  have g := checkGeometry_eq q.order q.full T (normalized q.order x T (Sparse.edge p B)
    (Paths.dist q.order x T (Sparse.edge p B) q.endpoints))
    (fun u v => ⟨spec.1.length.nn u v,spec.1.length.le u v⟩)
  have f := checkPorts_eq (s := s) q.feasible hi q.proper q.nn q.le
    h.2.1 (q.cmp.trans h.2.2.1)
  have b := checkPorts_eq (s := s) (φ := rev φ) (rev_feasible q.feasible) hi q.proper
    (fun _ => q.nn _) (fun _ => q.le _) (h.2.1.trans q.cmp) h.2.2.1
  unfold raw
  rw [farEq]
  dsimp only
  rw [dite_eq_left hi]
  split
  · next eq => rw [hr] at eq; contradiction
  · next w eq =>
    have : w = s := Option.some.inj (eq.symm.trans hr)
    subst w
    rw [dite_eq_left ⟨hp,q.cmp,he,hg⟩]
    simp only [g,f,b,Option.bind_eq_bind,Option.bind_some]
    rfl

end Request
end ATSP.Runtime.Decision
