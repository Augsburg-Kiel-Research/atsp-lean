/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.RefundLine
public import ATSP.Scaled.Seeded
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The general seed estimate (Proposition 3, equation (22))

The fractional mass on the wires decreases by the lifted subcirculation.
All lower and upper bounds are kept, so every resulting integral rounding
is also a rounding of the original program. This preserves the placement,
rendering and connectivity proofs.
-/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion
open Cslib.Algorithms.Lean.TSP ATSP.Path ATSP.Path.Rooted

/-- Subtract a circulation while preserving the original interval constraints. -/
theorem round_reduced {U E : Type*} [Fintype U] [Fintype E] (N : Circuit U E)
    {w : E → ℚ} (hw : Circulation N.edge w) (hn : ∀ e, 0 ≤ w e)
    (hl : ∀ e, (N.low e : ℚ) ≤ N.mass e - w e) :
    ∃ z, N.Rounding z ∧ N.bill z ≤ N.bill N.mass - N.bill w := by
  let C : Circuit U E := { N with
    mass := N.mass - w
    range := fun e => ⟨hl e,(sub_le_self _ (hn e)).trans (N.range e).2⟩
    balanced := by
      intro p
      simp only [net,Pi.sub_apply,sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr ((N.balanced p).trans (hw p).symm) }
  obtain ⟨z,hz,hb⟩ := round_circuit C
  refine ⟨z,⟨hz.conserved,hz.range,hz.integral⟩,hb.trans_eq ?_⟩
  change N.bill (N.mass - w) = _
  simp only [Circuit.bill,Pi.sub_apply,mul_sub,sum_sub_distrib]

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x u : Amount V}
    {B S : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {σ τ μ β b : ℚ} {s : V} {l : List V}

set_option synthInstance.maxSize 512

theorem Ledger.round_refund {f : Fin n → Node x Y} (F : Control f S)
    (D : Ledger x (fun i => (f i).zone) σ τ) (a : Fin n → Tariff V)
    (hu : InternalFlow x u S) (d : V → V → ℚ) :
    ∃ z, (D.program d a).Rounding z ∧ (D.program d a).bill z ≤
      σ * (price d x - price d u) + ∑ i, (a i).total (D.p i) σ := by
  have ht (i : Fin n) : Disjoint (f i).zone S :=
    Disjoint.mono_right (F.schedule.subset i) (f i).block.disjoint
  have hn : ∀ e, 0 ≤ D.refund u e := by
    rintro (e|k)
    · exact (D.refund_bounds hu e).1
    · exact le_rfl
  have hl : ∀ e, ((D.program d a).low e : ℚ) ≤ (D.program d a).mass e - D.refund u e := by
    rintro (e|k)
    · change ((0 : ℤ) : ℚ) ≤ D.line.mass e - (D.refundLine u).mass e
      rw [Int.cast_zero]
      exact sub_nonneg.mpr (D.refund_bounds hu e).2
    · rw [show D.refund u (.inr k) = 0 from rfl,sub_zero]
      exact ((D.program d a).range _).1
  obtain ⟨z,hz,hb⟩ := round_reduced (D.program d a) (D.refund_balanced hu ht) hn hl
  rw [D.cost,D.refund_bill hu ht] at hb
  refine ⟨z,hz,hb.trans_eq ?_⟩
  rw [mul_sub,add_sub_right_comm]

theorem refund_selected (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hx : TourFeasible x) (h : SupportWalk x s s l) (hu : InternalFlow x u (s :: l).toFinset)
    (sel : Selected x Y (s :: l).toFinset σ b) :
    ∃ ys, Hamiltonian r r ys ∧ walkCost c.cost r ys r ≤
      charge c.cost s l + (σ * (price c.cost x - price c.cost u) + b) := by
  obtain ⟨n,f,F,τ,D,a,hc,hl,ha⟩ := sel
  obtain ⟨z,hz,hb⟩ := D.round_refund F a hu (Path.toll Y)
  obtain ⟨p⟩ := Ledger.placement (D := D) hz r
  obtain ⟨w⟩ := render hz p hc
  obtain ⟨ys,hy,hw⟩ := seed_tour r sys h.2 hz (w.supported hz) (w.bill hz)
    (fun M hm he => hl M (w.observe F hz he) hm)
  rw [toll_price hx sys,hu.toll_price sys] at hb
  exact ⟨ys,hy,hw.trans (add_le_add le_rfl (hb.trans (add_le_add le_rfl ha)))⟩

theorem refund_either (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hx : TourFeasible x) (h : SupportWalk x s s l) (hu : InternalFlow x u (s :: l).toFinset)
    (sel : Selected x Y (s :: l).toFinset σ b ∨
      Selected (Rank.rev x) Y (s :: l).toFinset σ b) :
    ∃ ys, Hamiltonian r r ys ∧ walkCost c.cost r ys r ≤
      charge c.cost s l + (σ * (price c.cost x - price c.cost u) + b) := by
  rcases sel with hs|hs
  · exact refund_selected r sys hx h hu hs
  have hr : Path.Route x univ s s l := ⟨h,fun _ _ => mem_univ _⟩
  obtain ⟨k,hk,eq,hc⟩ := turn_route Y hr
  have he : (s :: k).toFinset = (s :: l).toFinset := by rw [eq]; simp
  rw [← he] at hs hu
  have back := Local.reverse_system sys hx
  obtain ⟨ys,hy,hz⟩ := refund_selected r back (Rank.rev_feasible hx) hk.walk hu.reverse hs
  refine ⟨ys.reverse,reverse_hamiltonian hy,(Deletion.reverse_cost c r r ys).trans_le ?_⟩
  have hp (v : Amount V) : price (reverseMetric c).cost (Rank.rev v) = price c.cost v :=
    reverse_price _ _
  rw [hp,hp,walk_cost back hk.walk,add_sub_cancel_right,hc] at hz
  rwa [walk_cost sys h,add_sub_cancel_right]

/-- Proposition 3 (22) for every circulation under the seed. The argument
works for any coefficients certified by the common scale selector. -/
theorem seed_refund (sel : Path.Rooted.Select V μ β) (r : V)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π) (hx : TourFeasible x)
    (h : SupportWalk x s s l) (hu : InternalFlow x u (s :: l).toFinset) :
    ∃ ys, Hamiltonian r r ys ∧ walkCost c.cost r ys r ≤
      charge c.cost s l + μ * (price c.cost x - price c.cost u) +
        β * (price c.cost x - paid Y (s :: l).toFinset) := by
  obtain ⟨σ,b,_,hc,hb⟩ := sel (S := (s :: l).toFinset) sys hx ⟨s,by simp⟩ _
    (sub_nonneg.mpr (hu.price_le c))
  obtain ⟨ys,hy,hz⟩ := refund_either r sys hx h hu hc
  have total : ∑ R, Y R = price c.cost x := by
    simpa [Prices.value,Prices.arc_price] using sys.total
  rw [total] at hb
  refine ⟨ys,hy,?_⟩
  rw [add_assoc]
  exact hz.trans (add_le_add le_rfl hb)

end ATSP.Scaled
