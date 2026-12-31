/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnPivot
public import ATSP.Runtime.ReturnOrder
public import ATSP.Runtime.DecisionPicker
public import ATSP.Path.GateSchedule
import Mathlib.Tactic.NormNum

/-! # Selecting the sharp walk and gate code

The walk is scored on the active shores alone. The code check uses two
marginals instead of enumerating all assignments of the four gate labels.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Certificate.Tour.Table (Code xAt yAt zAt)

variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {vs : List V} {shores : List (Finset V)} {edge : V → V → ℚ} {i j : V} {L : ℚ}
    {A : Finset (Finset V)} {solver : Optimize.Solver}

def model (full : ∀ i, i ∈ vs) (he : edge = toll Y) (ht : Block x Y S T)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (proper : T ≠ univ)
    (hi : i ∈ T) (hj : j ∈ T) (hd : Diameter x Y T i j L) (hl : 0 < L)
    (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (hp : 27/100 < incoming φ T) (cmp : incoming φ T ≤ outgoing φ T)
    (low : outgoing φ T < 1/2) : GenericData x φ Y S T L Short.row :=
  let spec := Decision.normalized_spec vs full edge he ht h hx proper hi hj hd hl
  let G := Decision.geometry (Decision.vertices T vs) (Decision.vertices_full full)
    (Decision.normalized vs x T edge L)
    (fun u v => ⟨spec.1.length.nn u v,spec.1.length.le u v⟩)
  let small := low.le.trans_eq Short.half.symm
  let R := Decision.ports (s := Short.row) hx hi proper hn hle hp.le (cmp.trans small)
  let W := Decision.ports (s := Short.row) (φ := rev φ) (rev_feasible hx) hi proper
    (fun _ => hn _) (fun _ => hle _) (hp.le.trans cmp) small
  let M := Decision.model Short.bounds R.table W.table G
  ⟨G,spec.1,spec.2,R.table,W.table,R.input,W.input,R.mass,W.mass,
    R.low,W.low,R.high,W.high,R.place,W.place,M⟩

variable (m : GenericData x φ Y S T L Short.row)

def board (full : ∀ i, i ∈ vs) (ha : Reach.Active shores.toFinset Y) :
    Pivot.Board x T (Local.prices Y S T) :=
  let As := shores.filter (fun R => decide (Disjoint R S ∧ R ⊆ T))
  have enum : As.toFinset = Local.prices Y S T := by
    rw [← Decision.relevant_eq ha]
    ext R
    simp only [As,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
      Decision.relevant,mem_filter]
  have cover (i) : i ∈ vs.dedup := List.mem_dedup.mpr (full i)
  have size := (Decision.vertices_nodup T (List.nodup_dedup vs)).length_le_card
  have bound : (Decision.vertices T vs.dedup).length ≤ T.card := by
    rwa [Fintype.card_coe] at size
  ⟨vs,full,As,enum,Decision.vertices T vs.dedup,Decision.vertices_full cover,bound,
    m.localInstance.shores,m.localInstance.strong⟩

def good (A : Finset (Finset V)) (H : Candidate x T) : Bool :=
  let w := Short.value (A := Decision.relevant A S T) H (fun R => rawPrice Y S R.val / L)
  decide (2 + Short.rate - Short.bonus m.model H.start H.stop ≤ w)

theorem good_iff (ha : Reach.Active A Y) (H : Candidate x T) :
    good m A H = true ↔ Short.succeeds H (localPrice Y S T L) (Short.bonus m.model) := by
  simp only [good,decide_eq_true_eq]
  rw [Decision.relevant_eq ha]
  rfl

def accepted (H : Candidate x T) (k : Code) :=
  let a := H.start
  let b := H.stop
  let i := m.model.value a b a
  let j := m.model.value a b b
  let z := Decision.point m.model a b
  decide (0 ≤ yAt i j k ∧ zAt i j k = 0 ∧
    Short.reduce m.model a b ≤ xAt z i j k + yAt i j k)

theorem accepted_iff (H : Candidate x T) (k : Code) :
    accepted m H k = true ↔ Short.Gives m.model H.start H.stop H.start H.stop k := by
  simp only [accepted,decide_eq_true_eq,Decision.charge_eq]
  rfl

theorem some_code (H : Candidate x T) : ∃ k, accepted m H k = true := by
  obtain ⟨k,hk⟩ := Short.code_exists m.model H.start H.stop H.start H.stop
  exact ⟨k,(accepted_iff m H k).mpr hk⟩

variable [BoxLP.Order V]

def action (full : ∀ i, i ∈ vs) (ha : Reach.Active shores.toFinset Y)
    (ok : Optimize.Correct solver) (hl : 0 < L) (hp : 27/100 < incoming φ T)
    (cmp : incoming φ T ≤ outgoing φ T) (low : outgoing φ T < 1/2) :
    Short.Action x φ Y S T := by
  let b := board m full ha
  let C := (trials solver b m.G.length).filterMap (Decision.certify x T)
  have spec := trials_spec b ok m.localInstance m.input m.output m.model Short.bounds
  have size : C.length ≤ budget (Fintype.card V) T.card :=
    (List.length_filterMap_le _ _).trans (spec.1.trans (Short.family_le _ _))
  have present : (C.find? (good m shores.toFinset)).isSome := by
    cases eq : C.find? (good m shores.toFinset) with
    | some _ => rfl
    | none =>
      obtain ⟨H,mem,valid⟩ := spec.2
      have hh : H ∈ C := List.mem_filterMap.mpr ⟨Decision.walk H,mem,Decision.certify_walk H⟩
      exact (List.find?_eq_none.mp eq H hh ((good_iff m ha H).mpr valid)).elim
  let H := (C.find? (good m shores.toFinset)).get present
  have found : C.find? (good m shores.toFinset) = some H := (Option.some_get present).symm
  let k := pick Decision.codes_full (accepted m H) (some_code m H)
  letI : DecidableEq (Candidate x T) := Decision.candidateEq
  have pos : 0 < incoming φ T := lt_trans (by norm_num : (0:ℚ) < 27/100) hp
  exact ⟨⟨L,hl,pos,cmp,low,Short.row,m,C.toFinset,(List.toFinset_card_le C).trans size,
    H,List.mem_toFinset.mpr (List.mem_of_find?_eq_some found),H.start,H.stop,.P,k⟩,
    rfl,(accepted_iff m H k).mp (pick_spec Decision.codes_full (some_code m H)),
    (good_iff m ha H).mp (List.find?_some found)⟩

end ATSP.Runtime.Return
