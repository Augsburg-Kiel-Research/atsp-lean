/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Tour
public import ATSP.Path.Selected
public import ATSP.Deletion.Six
public import ATSP.Cover.Routes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The seed estimate from one selected scale and orientation -/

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

open Cslib.Algorithms.Lean.TSP ATSP.Path ATSP.Path.Rooted
variable {s : V} {l : List V} {b : ℚ}

theorem close_selected (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hx : TourFeasible x) (h : SupportWalk x s s l)
    (sel : Selected x Y (s :: l).toFinset σ b) :
    ∃ ys, Hamiltonian r r ys ∧ walkCost c.cost r ys r ≤
      charge c.cost s l + (σ * price c.cost x + b) := by
  obtain ⟨n,f,F,τ,D,a,hc,hu,hb⟩ := sel
  obtain ⟨ys,hy,hz⟩ := tour (D := D) (a := a) r sys h.2 F hc hu
  rw [toll_price hx sys] at hz
  exact ⟨ys,hy,hz.trans (add_le_add le_rfl (add_le_add le_rfl hb))⟩

theorem close_either (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hx : TourFeasible x) (h : SupportWalk x s s l)
    (sel : Selected x Y (s :: l).toFinset σ b ∨
      Selected (Rank.rev x) Y (s :: l).toFinset σ b) :
    ∃ ys, Hamiltonian r r ys ∧ walkCost c.cost r ys r ≤
      charge c.cost s l + (σ * price c.cost x + b) := by
  rcases sel with hs|hs
  · exact close_selected r sys hx h hs
  have hr : Path.Route x univ s s l := ⟨h,fun _ _ => mem_univ _⟩
  obtain ⟨k,hk,eq,hc⟩ := turn_route Y hr
  have he : (s :: k).toFinset = (s :: l).toFinset := by rw [eq]; simp
  rw [← he] at hs
  have back := Local.reverse_system sys hx
  obtain ⟨ys,hy,hz⟩ := close_selected r back (Rank.rev_feasible hx) hk.walk hs
  refine ⟨ys.reverse,reverse_hamiltonian hy,(Deletion.reverse_cost c r r ys).trans_le ?_⟩
  have hp : price (reverseMetric c).cost (Rank.rev x) = price c.cost x := reverse_price _ _
  rw [hp,walk_cost back hk.walk,add_sub_cancel_right,hc] at hz
  rwa [walk_cost sys h,add_sub_cancel_right]

def TourSelect (V : Type*) [Fintype V] [DecidableEq V] :=
  Select V (207907096/100000000) (717/200 + 4/100000000)

theorem seeded (sel : TourSelect V) (c : DirectedMetric V) (r : V) :
    Cover.Interval.SeedEstimate c r := by
  intro x Y π s l hx _ sys total h _
  obtain ⟨σ,b,_,hc,hb⟩ := sel (S := (s :: l).toFinset) sys hx ⟨s,by simp⟩ _ (Cover.nonnegative c hx.nonneg)
  obtain ⟨ys,hy,hz⟩ := close_either r sys hx h hc
  rw [total,paid] at hb
  refine ⟨ys,hy,?_⟩
  linarith only [hz,hb]

theorem finite_tour (sel : TourSelect V) (c : DirectedMetric V) (r : V)
    (hn : 2 ≤ Fintype.card V) :
    ∃ ys, Cover.Guarantee c r ys (Cover.coefficient (Fintype.card V)) :=
  Cover.Interval.of_seed_estimate c r hn fun _ => seeded sel c r

theorem general_tour (sel : TourSelect V) (c : DirectedMetric V) (r : V) :
    ∃ ys, Cover.Guarantee c r ys (5664071/1000000) := by
  rcases le_or_gt 2 (Fintype.card V) with hn|hn
  · obtain ⟨l,hl,h⟩ := finite_tour sel c r hn
    exact ⟨l,hl,fun x hx => (h x hx).trans
      (mul_le_mul_of_nonneg_right (Cover.coefficient_le _) (Cover.nonnegative _ hx.nonneg))⟩
  obtain ⟨l,hl,h⟩ := Cover.logarithmic c r
  have he : Nat.log 2 (Fintype.card V) = 0 := Nat.log_of_lt hn
  refine ⟨l,hl,fun x hx => (h x hx).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Cover.nonnegative _ hx.nonneg)
  rw [he]
  norm_num

end ATSP.Scaled
