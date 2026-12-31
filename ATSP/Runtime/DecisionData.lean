/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DecisionBuild
public import ATSP.Runtime.DecisionModel
public import ATSP.Runtime.Diameter
public import ATSP.Runtime.Sparse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Constructing the local data for a special walk

The normalized distance uses the finite shortest-path algorithm. Each
extremal neighbour comes from a search over the restricted vertex list.
Original ordered pairs are retained as port names, giving both orientations
the same index set. All proof obligations are erased on execution.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour

variable {V : Type*}

def far (order : List V) (f : V → ℚ) (default : V) :=
  (Paths.choose (fun i => -f i) order).getD default

theorem far_spec {order : List V} (hv : ∀ v, v ∈ order) (f : V → ℚ) (i j : V) :
    f j ≤ f (far order f i) := by
  obtain ⟨v,hv,he⟩ := Paths.best (fun u => -f u) (hv j)
  rw [far,hv]
  exact neg_le_neg_iff.mp he

def geometry (order : List V) (hv : ∀ v, v ∈ order) (d : V → V → ℚ)
    (hd : ∀ u v, 0 ≤ d u v ∧ d u v ≤ 1) : Table.Geometry V :=
  ⟨d,hd,fun v => far order (fun i => d i v) v,fun v => far order (d v) v,
    fun i v => far_spec hv (fun u => d u v) v i,fun i v => far_spec hv (d v) v i⟩

variable [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {i j : V} {L : ℚ} {s : Scales.Row}

def normalized (order : List V) (x : Amount V) (T : Finset V) (edge : V → V → ℚ)
    (L : ℚ) (u v : T) := Paths.dist order x T edge (u.val,v.val) / L

theorem normalized_spec (order : List V) (hv : ∀ v, v ∈ order) (edge : V → V → ℚ)
    (hc : edge = toll Y) (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) (proper : T ≠ univ) (hi : i ∈ T) (hj : j ∈ T)
    (hd : Diameter x Y T i j L) (hl : 0 < L) :
    let d := normalized order x T edge L
    Instance x T (localPrice Y S T L) d ∧
      ∀ u v : T, ∃ l, Route x T u v l ∧ Network.charge (toll Y) u l = L * d u v := by
  subst edge
  obtain ⟨G,inst,attain⟩ := Local.geometry ht h hx proper hi hj hd hl
  have eq : normalized order x T (toll Y) L = G.length := by
    funext u v
    obtain ⟨⟨l,hp,hcost⟩,hmin⟩ := Paths.dist_spec hv h.nonneg ht.strong u.property v.property
    obtain ⟨r,hr,he⟩ := attain u v
    refine le_antisymm ((div_le_iff₀ hl).mpr ?_) ?_
    · rw [mul_comm]
      exact (hmin r hr).trans_eq he
    · have hh := inst.length.lower u v l hp
      rw [restrict_fare ht h hp,hcost] at hh
      exact hh
  rw [eq]
  exact ⟨inst,attain⟩

structure Ports (x φ : Amount V) (T : Finset V) (s : Scales.Row) where
  table : Table.Labels (V × V) T s
  input : Labels x T table.loc table.total
  mass : table.mass = incoming φ T
  low : ∀ e, table.lo e = φ e * enters T e
  high : ∀ e, table.up e = (x e - φ e) * enters T e
  place : ∀ e, e.2 ∈ T → (table.loc e).val = e.2

def ports (hx : TourFeasible x) (hi : i ∈ T) (proper : T ≠ univ)
    (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (large : 27/100 ≤ incoming φ T) (small : incoming φ T ≤ Table.rate s.e) :
    Ports x φ T s := by
  let site (e : V × V) : T := if he : e.2 ∈ T then ⟨e.2,he⟩ else ⟨i,hi⟩
  let lo (e) := φ e * enters T e
  let up (e) := (x e - φ e) * enters T e
  have nn (e) : 0 ≤ enters T e := by unfold enters; split <;> simp
  have add (e) : up e + lo e = x e * enters T e := by unfold up lo; ring
  have unit : 1 ≤ ∑ e, (up e + lo e) := by
    simp only [add,incoming_eq]
    exact hx.cut T ⟨i,hi⟩ proper
  let P : Table.Labels (V × V) T s :=
    ⟨site,up,lo,fun e => mul_nonneg (sub_nonneg.mpr (hle e)) (nn e),
      fun e => mul_nonneg (hn e) (nn e),unit,large.trans_eq (incoming_eq φ T).symm,
      (incoming_eq φ T).le.trans small⟩
  have place (e : V × V) (he : e.2 ∈ T) : (P.loc e).val = e.2 := by
    change (site e).val = _
    rw [show site e = ⟨e.2,he⟩ from dite_eq_left he]
  refine ⟨P,⟨id,fun e _ h _ => place e h,?_⟩,incoming_eq φ T,fun _ => rfl,fun _ => rfl,place⟩
  intro e
  rw [sum_eq_single e]
  · change (if e.1 ∉ T ∧ e.2 ∈ T ∧ e = e then x e else 0) ≤ up e + lo e
    rw [add]
    by_cases h₁ : e.1 ∈ T <;> by_cases h₂ : e.2 ∈ T <;> simp [enters,h₁,h₂]
  · intro j _ hj
    exact ite_eq_right (fun h => hj h.2.2)
  · simp

def data (order : List V) (hv : ∀ v, v ∈ order) (edge : V → V → ℚ)
    (hc : edge = toll Y) (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) (proper : T ≠ univ) (hi : i ∈ T) (hj : j ∈ T)
    (hd : Diameter x Y T i j L) (hl : 0 < L)
    (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (hp : 0 < incoming φ T) (cmp : incoming φ T ≤ outgoing φ T) (he : outgoing φ T < 1/2)
    (hr : Scale.rowFor (1/outgoing φ T) 2 Scales.rows = some s)
    (hg : 117/200 + 1/100000000 < load s (incoming φ T) (outgoing φ T)) :
    Data x φ Y S T L s :=
  let qual := qualified hp cmp he hr hg
  let spec := normalized_spec order hv edge hc ht h hx proper hi hj hd hl
  let G := geometry (vertices T order) (vertices_full hv) (normalized order x T edge L)
    (fun u v => ⟨spec.1.length.nn u v,spec.1.length.le u v⟩)
  let R := ports (s := s) hx hi proper hn hle qual.2.1 (cmp.trans qual.2.2.1)
  let W := ports (s := s) (φ := rev φ) (rev_feasible hx) hi proper (fun _ => hn _)
    (fun _ => hle _) (qual.2.1.trans cmp) qual.2.2.1
  let M := model (Table.bounds_of_mem qual.1) R.table W.table G
  ⟨⟨G,spec.1,spec.2,R.table,W.table,R.input,W.input,R.mass,W.mass,
    R.low,W.low,R.high,W.high,R.place,W.place,M⟩,qual.1,qual.2.2.2.1,qual.2.2.2.2⟩

end ATSP.Runtime.Decision
