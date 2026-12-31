/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateCache
public import ATSP.Runtime.OrderedTour
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Constructing the local plans in both orientations

Run one bounded search at every awake node. Each stopped node finds its
unique active low ancestor and obtains an independent plan using that
ancestor's reserved mass. No traversal of candidate ledgers is needed.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Gate
open Finset Prices Deletion Rank ATSP.Path Scaled Local

variable {V : Type} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {σ τ L W U : ℚ} {H : Node x Y}
    {edge : V → V → ℚ} {vs : List V} {C : ℚ} {z : Data V}

open OfferLP

variable {S : Finset V} {n : ℕ} {f : Fin n → Node x Y} {F : Control f S}
    {i j : Fin n} {P : Finset ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {r : Fin n → Line}

def chooseSite (o : Oracle V) (hz : Valid (f j) z) (v : ValidPattern F P σ τ)
    (hr : Oriented F j (r j))
    (u : ∀ i, Awake F (low F P) i → ActivePlan F i P σ τ (evalAt (r i) P σ)) :
    {t : Site (f j) σ τ (evalAt (r j) P σ) //
      (∀ ha : Awake F (low F P) j, t = (u j ha).site) ∧
        ∀ i, ∀ h : Shut F P i j, (u i h.1).respects t} := by
  if e : enabled F j P false = true then
    exact ⟨(u j (enabled_eq.mp e)).site,fun _ => rfl,
      fun i h => False.elim (h.sleep (enabled_eq.mp e))⟩
  else
    have off : ¬ Awake F (low F P) j := mt enabled_eq.mpr e
    letI : DecidablePred (fun i => Shut F P i j) := by
      intro i
      unfold Shut Awake Local.low
      infer_instance
    have hex : ∃ i ∈ List.finRange n, Shut F P i j := by
      obtain ⟨i,h⟩ := shut_exists off
      exact ⟨i,List.mem_finRange i,h⟩
    let a := first (fun i => Shut F P i j) _ hex
    have ha := a.property.2
    let t := (u a.val ha.1).stopped o hz v ha hr
    refine ⟨t.val,fun h => False.elim (off h),fun k hk => ?_⟩
    have eq := hk.unique ha
    subst k
    exact t.property

def factory (o : Oracle V) (full : ∀ u, u ∈ vs) (he : edge = ATSP.Path.toll Y)
    (sys : System 0 (arcCost c) x Y π) (rules : ∀ i, Oriented F i (r i)) :
    Ordered.Factory F r := by
  intro P σ τ v
  let z (i : Fin n) := data_spec full sys.nonneg he (f i)
  let pending := tabulate (fun i => prepare o (z i) v sys (rules i))
  let u (i : Fin n) (ha : Awake F (low F P) i) := (pending.read i).get ha
  let sites := tabulate (fun j => chooseSite o (z j) v (rules j) u)
  let a (j : Fin n) := sites.read j
  let t (j : Fin n) := (a j).val
  let D := Ordered.fromPlans (T := fun i => (f i).zone) vs full F.feasible v.pos v.unit
    (fun i => (t i).φ) (fun i => (t i).split) (fun i => (t i).p)
  refine ⟨D,fun i => (t i).a,?_,fun i => (t i).covers,fun i => (t i).cost⟩
  have act (i : Fin n) (h : Awake F (low F P) i) : t i = (u i h).site :=
    (a i).property.1 h
  constructor
  · intro i ha
    change (t i).φ = _
    rw [act i ha]
    rfl
  · intro i ha hi
    change (t i).p.Only _ _
    rw [act i ha]
    exact (u i ha).high hi
  · intro i ha hi
    refine ⟨(u i ha).b,?_,?_⟩
    · change Reservation (t i).p _ _
      rw [act i ha]
      exact (u i ha).res hi
    · intro j hj
      have hh := (a j).property.2 i ⟨ha,hi,hj⟩
      refine ⟨hh.1,hh.2.1,?_⟩
      intro e
      change (t j).p.selected _ ≤ _ - (t i).p.selected _
      rw [act i ha]
      exact hh.2.2 e

end ATSP.Runtime.Gate
