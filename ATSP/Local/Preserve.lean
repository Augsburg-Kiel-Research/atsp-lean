/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Forest
public import ATSP.Local.Choices

/-! # Preserving the choices under the subtree adjustments

The flow-dependent data of a decision involve only boundary
labels. The geometry and the optimizing measures on the original labels
remain the same. In particular no second choice of seed is required.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ ψ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {L : ℚ} {s : Scales.Row}

theorem Boundary.needs (h : Boundary T φ ψ) : Needs x φ Y T ↔ Needs x ψ Y T := by
  unfold Needs
  rw [h.enter,h.exit]

omit [Fintype V] in
theorem Boundary.wires (h : Boundary T φ ψ) (x : Amount V) (a : V × V) :
    φ a * enters T a = ψ a * enters T a ∧
    rev φ a * enters T a = rev ψ a * enters T a ∧
    (x a - φ a) * enters T a = (x a - ψ a) * enters T a ∧
    (rev x a - rev φ a) * enters T a = (rev x a - rev ψ a) * enters T a := by
  unfold enters
  split
  next ha =>
    have eq := h a (fun he => ha.2 (he.mpr ha.1))
    have eq' : rev φ a = rev ψ a := h (a.2,a.1) (fun he => ha.2 (he.mp ha.1))
    rw [eq,eq']
    exact ⟨rfl,rfl,rfl,rfl⟩
  next => simp

def GenericData.replace (m : GenericData x φ Y S T L s) (h : Boundary T φ ψ) : GenericData x ψ Y S T L s :=
  { m with
    mass_in := m.mass_in.trans h.enter
    mass_out := m.mass_out.trans h.exit
    low_in := fun e => (m.low_in e).trans (h.wires x e).1
    low_out := fun e => (m.low_out e).trans (h.wires x e).2.1
    high_in := fun e => (m.high_in e).trans (h.wires x e).2.2.1
    high_out := fun e => (m.high_out e).trans (h.wires x e).2.2.2 }

def GenericDecision.replace (a : GenericDecision x φ Y S T) (h : Boundary T φ ψ) : GenericDecision x ψ Y S T :=
  { a with
    dpos := a.dpos.trans_eq h.enter
    order := h.enter.symm.trans_le (a.order.trans_eq h.exit)
    low := h.exit.symm.trans_lt a.low
    m := a.m.replace h }

def Decision.replace (a : Decision x φ Y S T) (h : Boundary T φ ψ) : Decision x ψ Y S T :=
  { toGenericDecision := a.toGenericDecision.replace h
    row := by rw [← h.exit]; exact a.row
    large := by rw [← h.enter,← h.exit]; exact a.large
    good := by
      unfold GenericData.succeeds
      rw [← h.enter,← h.exit]
      exact a.good }

theorem Chosen.replace {p : Node x Y} {a b : Prop} (hp : Chosen p φ a) (eq : a ↔ b)
    (hb : a → Boundary p.zone φ ψ) : Chosen p ψ b := by
  rcases hp with ⟨ho,hn⟩|⟨ha,h⟩
  · refine .inl ⟨ho,fun h => ?_⟩
    have hc := eq.mpr h
    exact ⟨fun z => (hn hc).1 ((hb hc).needs.mpr z),
      fun z => (hn hc).2 (((hb hc).opposed x).needs.mpr z)⟩
  refine .inr ⟨eq.mp ha,?_⟩
  rcases h with ⟨d,hd⟩|⟨d,hd⟩
  · exact .inl ⟨d.replace (hb ha),hd⟩
  · exact .inr ⟨d.replace ((hb ha).opposed x),hd⟩

/-- Algorithm 1, Steps 2–4. This is a single schedule, with a single
adjusted family of splits used by both orientations at every scale. -/
theorem schedule (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x)
    (hex : ∀ s ∈ Scales.rows, Table.Excluded s) (hs : S.Nonempty) :
    ∃ (n : ℕ) (f : Fin n → Node x Y) (F : Control f S),
      Stable F ∧ (∀ i, Chosen (f i) (F.lower i) (Clear F i)) ∧
      (∑ i, (f i).A) = (∑ R, Y R) - paid Y S ∧ n + S.card ≤ Fintype.card V := by
  obtain ⟨n,f,F,chosen⟩ := choose_schedule h hx hex hs
  obtain ⟨G,_,stable,eq,hb⟩ := adjust F
  exact ⟨n,f,G,stable,fun i => (chosen i).replace (eq i) (hb i),
    G.schedule.identity,G.schedule.size⟩

end ATSP.Local
