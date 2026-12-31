/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Rendering
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Observing gate links and rounding the scaled instance -/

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

variable {a : Fin n → Tariff V} {z : D.E ⊕ Key V n → ℚ}
namespace Rendering
variable {p : D.Placement z} (w : Rendering p a)

def observe (F : Control f S) (hz : (D.program (Path.toll Y) a).Rounding z)
    (hm : ∀ e, z e ≠ 0 → ∀ i ∈ site p ((D.program (Path.toll Y) a).edge e).1 :: w.walks e,
      site p ((D.program (Path.toll Y) a).edge e).1 ∈ M ↔ i ∈ M) : Observation F D M where
  l e := z (.inl e)
  r e := z (.inl e)
  nonneg _ := ⟨hz.nn _,hz.nn _⟩
  agree _ _ := rfl
  valid e h := Gates.positive (A := D.gates) hz (e := e) (h.elim id id)
  bal := by
    have h : Circulation D.line.wire (fun e => z (.inl e)) := contract hz.conserved
    intro q
    simpa only [net,mul_sub,sum_sub_distrib,sub_eq_zero] using h q
  color := by
    intro u h i _ _
    have hc : ∀ k ∈ site p (Network.port true (D.line.wire (u,input 0)).1) :: D.leg (u,input 0),
        site p (Network.port true (D.line.wire (u,input 0)).1) ∈ M ↔ k ∈ M := hm _ h
    have he : input (0 : Fin (n+1)) = Layout.center n := by ext; simp [input,Layout.center]
    rw [left (e := (u,input 0)) h] at hc
    simp only [Ledger.left,Ledger.leg,he,Line.left,Line.leg,le_refl,ite_true] at hc
    exact hc (D.line.arc u).2 (by simp)
  host := carrier D z a
  used k := z (.inr k) ≠ 0
  required i := (Ledger.core_used hz i).trans_ne one_ne_zero
  carries := by
    intro i
    unfold carrier Tariff.host
    split
    next ht => exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
    exact (Ledger.core_used hz i).trans_ne one_ne_zero
  allowed i := by unfold carrier Tariff.host; split <;> simp
  incoming := by
    intro g hg
    have he := (Gates.labels (A := D.gates) hz g).2.1
    obtain ⟨e,hi,ho,_⟩ := used_label _ (fun e => hz.integral (.inl e))
      (he.trans_le (Gates.labels (A := D.gates) hz g).2.2.2)
      (((hz.nn _).lt_of_ne (Ne.symm hg)).trans_eq he.symm)
    exact ⟨e,hi,ho.trans_ne one_ne_zero⟩
  outgoing := by
    intro g hg
    have he := (Gates.labels (A := D.gates) hz g).2.2.1
    obtain ⟨e,hi,ho,_⟩ := used_label _ (fun e => hz.integral (.inl e))
      (he.trans_le (Gates.labels (A := D.gates) hz g).2.2.2)
      (((hz.nn _).lt_of_ne (Ne.symm hg)).trans_eq he.symm)
    exact ⟨e,hi,ho.trans_ne one_ne_zero⟩
  entered g e hi ho := ((label_for (d := fun e => (D.line.wire e).2)
      (x := fun e => z (.inl e)) (fun e => hz.integral (.inl e)) hi ho).trans_eq
      (Gates.labels (A := D.gates) hz g).2.1).ne'
  departed g e hi ho := ((label_for (d := fun e => (D.line.wire e).1)
      (x := fun e => z (.inl e)) (fun e => hz.integral (.inl e)) hi ho).trans_eq
      (Gates.labels (A := D.gates) hz g).2.2.1).ne'
  joined := by
    intro g e d he hd hu hv
    have hg : z (.inr g) ≠ 0 := ((label_for (d := fun e => (D.line.wire e).2)
      (x := fun e => z (.inl e)) (fun e => hz.integral (.inl e)) he hu).trans_eq
      (Gates.labels (A := D.gates) hz g).2.1).ne'
    rw [← p.into e g he hu,← p.fromGate d g hd hv]
    exact ⟨w.gates g,w.route g hg,w.visit g hg,hm (.inr g) hg⟩

end Rendering

open Attachment Cslib.Algorithms.Lean.TSP

theorem tour (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (F : Control f (u :: l).toFinset)
    (ht : ∀ i, (a i).Covers (D.p i) (f i))
    (hl : ∀ M, Observation F D M → Uniform M (u :: l).toFinset → Uniform M univ) :
    ∃ ys, Hamiltonian r r ys ∧ walkCost c.cost r ys r ≤
      charge c.cost u l + (σ * price (Path.toll Y) x + ∑ i, (a i).total (D.p i) σ) := by
  obtain ⟨z,hz,hb⟩ := Path.round_circuit (D.program (Path.toll Y) a)
  obtain ⟨p⟩ := Ledger.placement (D := D) hz r
  obtain ⟨w⟩ := render hz p ht
  obtain ⟨ys,hy,hw⟩ := seed_tour r sys hs hz (w.supported hz) (w.bill hz)
    (fun M hm he => hl M (w.observe F hz he) hm)
  exact ⟨ys,hy,hw.trans (add_le_add le_rfl (hb.trans_eq (D.cost _ _)))⟩

end ATSP.Scaled
