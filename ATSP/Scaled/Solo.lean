/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Front
public import ATSP.Scaled.Ends
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Tracing the gate that carries a requested walk -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S W M : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512

variable {H : Fin n → Prop} {u v : V}
namespace Observation
variable (s : Observation F D M)

variable {b l : Bool} {g h : Local.G V} {e : D.E}
    {a : D.Label} {q : Local.Port V} {cap : Local.Port V → ℚ} {p : Local.Plan cap τ}

omit [DecidableEq V] in
theorem arrival (ha : 0 < p.arrive q g) : 0 < p.selected q :=
  ha.trans_le (single_le_sum (f := p.arrive q) (fun k _ => p.arrive_nn q k) (mem_univ g))

omit [DecidableEq V] in
theorem departure (ha : 0 < p.depart q g) : 0 < p.selected q :=
  (ha.trans_le (single_le_sum (f := p.depart q) (fun k _ => p.depart_nn q k)
    (mem_univ g))).trans_eq (p.ports q).symm

omit [DecidableEq V] in
theorem solo (h₁ : p.Only b l) (ha : 0 < p.depart q g) : g = core V := by
  by_contra hn
  have he := (ha.trans_le (single_le_sum (f := fun q => p.depart q g)
    (fun k _ => p.depart_nn k g) (mem_univ q))).trans_eq (p.gates g).symm
  exact he.not_ge (sum_nonpos fun q _ => le_of_not_gt fun ht => hn (h₁.gate q g ht))

theorem actual (h₁ : (D.p i).Only b l) : s.host i = core V := by
  obtain ⟨e,he,_⟩ := s.incoming _ (s.carries i)
  obtain ⟨q,_,ha⟩ := Ledger.right_port he
  exact h₁.gate q _ ha

theorem single {o : Bool} (h₁ : (D.p i).Only b l) (ha : D.chooseGate i o a = some (g,h)) :
    g = core V ∧ h = core V ∧ b = o ∧
      (if l then a.2.val ≤ (D.p i).selected (portAt o true a.1)
       else x a.1 - (D.p i).selected (portAt o false a.1) < a.2.val) := by
  obtain ⟨v,hg,hh,ht⟩ := Ledger.gate_range ha
  have he := h₁.side _ (arrival hg)
  have he' : v = l := he.2
  exact ⟨h₁.gate _ _ hg,solo h₁ hh,he.1.symm,he' ▸ ht⟩

theorem joined_ends {d : D.E} (he : (D.line.wire e).2 = .inr (i,g))
    (hd : (D.line.wire d).1 = .inr (i,g)) (hu : s.r e ≠ 0) (hv : s.l d ≠ 0) :
    D.right e ∈ M ↔ D.left d ∈ M := by
  obtain ⟨l,r,_,hc⟩ := s.joined _ _ _ he hd hu hv
  exact hc _ (List.mem_of_getLast? r.last)

theorem marked_in (he : (D.line.wire e).2 = .inr (i,s.host i)) (hu : s.r e ≠ 0) :
    D.right e ∈ M ↔ (f i).i ∈ M := by
  obtain ⟨d,hd,hv⟩ := s.outgoing _ (s.carries i)
  obtain ⟨l,_,ht,hc⟩ := s.joined _ _ _ he hd hu hv
  exact hc _ (List.mem_toFinset.mp (ht rfl (by simp)))

theorem marked_out (he : (D.line.wire e).1 = .inr (i,s.host i)) (hu : s.l e ≠ 0) :
    D.left e ∈ M ↔ (f i).i ∈ M := by
  obtain ⟨d,hd,hv⟩ := s.incoming _ (s.carries i)
  exact (s.joined_ends hd he hv hu).symm.trans (s.marked_in hd hv)

end Observation

end ATSP.Scaled
