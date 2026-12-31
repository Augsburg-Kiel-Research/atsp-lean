/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.FluxBoundary
public import ATSP.Scaled.Lower

/-! # Silence at a block with no marked entries -/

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

variable {b : Bool} {g : Local.G V} {e d : D.E}
    (no : ¬s.Entry i)

include no in
theorem no_out {a : D.Label} (hu : a.1.1 ∈ (f i).zone ∩ M)
    (hv : a.1.2 ∉ (f i).zone) : s.outs a i.castSucc = 0 := by
  apply s.no_output i _ a hu hv
  intro t ht hn
  obtain ⟨hz,hm⟩ := mem_inter.mp ht
  exact Classical.byContradiction fun h => no ⟨t,h,hm,hz,hn⟩

def Peripheral (D : Ledger x (fun i => (f i).zone) σ τ) (i : Fin n) (g : Local.G V) :=
  (∀ q, 0 < (D.p i).arrive q g → q.1 = true) ∨ (∀ q, 0 < (D.p i).depart q g → q.1 = false)

include no in
theorem quiet (h : Peripheral D i g)
    (he : (D.line.wire e).2 = .inr (i,g)) (hd : (D.line.wire d).1 = .inr (i,g))
    (hu : s.r e ≠ 0) (hv : s.l d ≠ 0) : D.right e ∉ M ∧ D.left d ∉ M := by
  have hc := s.joined_ends he hd hu hv
  rcases h with h|h
  · have hn : D.right e ∉ M := by
      intro hm
      obtain ⟨a,o,k,ha,eq,hw⟩ := Ledger.received he
      obtain ⟨l,hg,_⟩ := Ledger.gate_range ha
      obtain rfl : o = true := h _ hg
      rw [eq] at hm
      rw [hw rfl] at hu
      exact no ⟨a,hu,hm,Ledger.hits ha⟩
    exact ⟨hn,fun h => hn (hc.mpr h)⟩
  have hn : D.left d ∉ M := by
    intro hm
    obtain ⟨a,o,k,ha,eq,hw⟩ := Ledger.sent hd
    obtain ⟨l,_,hg,_⟩ := Ledger.gate_range ha
    obtain rfl : o = false := h _ hg
    rw [eq] at hm
    rw [hw rfl] at hv
    exact hv (s.no_out no (a := a) (mem_inter.mpr ⟨(Ledger.hits ha).1,hm⟩) (Ledger.hits ha).2)
  exact ⟨fun h => hn (hc.mp h),hn⟩

include no in
theorem unmarked (res : Local.Reservation (D.p i) b (F.d i)) : (f i).i ∉ M := by
  have hp : Peripheral D i (s.host i) := by
    rcases s.allowed i with h|h
    · rw [h]; exact res.boundary
    · rw [h]; exact .inl fun q hg => (res.from_head q (swing V) rfl hg).1
  obtain ⟨e,he,hu⟩ := s.incoming _ (s.carries i)
  obtain ⟨d,hd,hv⟩ := s.outgoing _ (s.carries i)
  exact fun h => (s.quiet no hp he hd hu hv).1 ((s.marked_in he hu).mpr h)

end Observation

end ATSP.Scaled
