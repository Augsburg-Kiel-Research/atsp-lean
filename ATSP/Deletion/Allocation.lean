/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Compile
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fractional selections at one scale-two node

The arguments d and e are the lower input and exit amounts. Use zero
for d once the optional gates have been disabled by a stopped ancestor.
-/

@[expose] public section
namespace ATSP.Deletion
open Finset Network.Portions

variable {V : Type*} [Fintype V] {n : ℕ} {x : Amount V} {T : Finset V} {d e : ℚ}

structure Allocation (x : Amount V) (T : Finset V) (d e : ℚ) where
  enter : Amount V
  leave : Amount V
  takeIn : Amount V
  takeOut : Amount V
  low : 0 ≤ d ∧ d ≤ e
  spaceIn : ∀ a, 0 ≤ enter a ∧ 0 ≤ takeIn a ∧ enter a + takeIn a ≤ x a
  spaceOut : ∀ a, 0 ≤ leave a ∧ 0 ≤ takeOut a ∧ leave a + takeOut a ≤ x a
  separate : ∀ a, leave a = 0 ∨ takeOut a = 0
  heads : ∀ a, 0 < enter a + takeIn a → a.2 ∈ T ∧ a.1 ∉ T
  tails : ∀ a, 0 < leave a + takeOut a → a.1 ∈ T ∧ a.2 ∉ T
  compulsory : (∑ a, enter a) + (∑ a, leave a) = 1/2
  outside : (∑ a, takeIn a) = if e < 1/2 then d else 0
  privateReturn : (∑ a, takeOut a) = if e < 1/2 then d else 0

namespace Allocation
variable (p : Allocation x T d e) (i : Fin n)

def headBand (a : V × V) : Bands (Gate n) :=
  ⟨p.takeIn a,p.enter a,((i,1),(i,2)),((i,0),(i,0))⟩

def tailBand (a : V × V) : Bands (Gate n) :=
  ⟨p.leave a + p.takeOut a,0,
   if p.takeOut a = 0 then ((i,0),(i,0)) else ((i,2),(i,1)),((i,0),(i,0))⟩

theorem head_fits (a : V × V) : (p.headBand i a).Fits (x a) :=
  ⟨(p.spaceIn a).2.1,(p.spaceIn a).1,(add_comm _ _).trans_le (p.spaceIn a).2.2⟩

theorem tail_fits (a : V × V) : (p.tailBand i a).Fits (x a) :=
  ⟨add_nonneg (p.spaceOut a).1 (p.spaceOut a).2.1,le_rfl,
    (add_zero _).trans_le (p.spaceOut a).2.2⟩

theorem head_eval (o : Bool) (w : Gate n → ℚ) (a : V × V) :
    (p.headBand i a).eval (select o w) =
      p.takeIn a * w (i,if o then 2 else 1) + p.enter a * w (i,0) := by
  cases o <;> rfl

theorem tail_eval (o : Bool) (w : Gate n → ℚ) (a : V × V) :
    (p.tailBand i a).eval (select o w) =
      p.takeOut a * w (i,if o then 1 else 2) + p.leave a * w (i,0) := by
  by_cases h : p.takeOut a = 0
  · cases o <;> simp [tailBand,Bands.eval,select,h]
  · have hl := (p.separate a).resolve_right h
    cases o <;> simp [tailBand,Bands.eval,select,h,hl]

theorem evaluate (o : Bool) (w : Gate n → ℚ) :
    (∑ a, 2 * (p.tailBand i a).eval (select o w)) +
      (∑ a, 2 * (p.headBand i a).eval (select o w)) =
       w (i,0) + (if e < 1/2 then 2*d else 0) * (w (i,1) + w (i,2)) := by
  simp only [tail_eval,head_eval,← mul_sum,sum_add_distrib,← sum_mul,p.outside,p.privateReturn]
  have hl := eq_sub_of_add_eq' p.compulsory
  rw [hl]
  cases o <;> split_ifs <;> ring

end Allocation

namespace Layout
variable [DecidableEq V] {B : Finset V} {Y : Prices.Shore B → ℚ}
    {f : Fin n → Node x Y} {a b : Fin n → ℚ}

def table (p : ∀ i, Allocation x (f i).zone (a i) (b i)) (u : V × V) :
    Fin (n+n) → Bands (Gate n) :=
  Fin.addCases (fun j => (p j.rev).tailBand j.rev u) (fun j => (p j).headBand j u)

omit [DecidableEq V] in
theorem fits (p : ∀ i, Allocation x (f i).zone (a i) (b i)) (u : V × V) (k : Fin (n+n)) :
    (table p u k).Fits (x u) := by
  cases k using Fin.addCases with
  | left j => simpa only [table,Fin.addCases_left] using (p j.rev).tail_fits j.rev u
  | right j => simpa only [table,Fin.addCases_right] using (p j).head_fits j u

omit [DecidableEq V] in
theorem loads (p : ∀ i, Allocation x (f i).zone (a i) (b i)) (o : Bool) (w : Gate n → ℚ) :
    ∑ k, ∑ u, 2 * (table p u k).eval (select o w) = ∑ g, gateLoad a b g * w g := by
  rw [Fin.sum_univ_add,Fintype.sum_prod_type]
  simp only [table,Fin.addCases_left,Fin.addCases_right]
  have he (F : Fin n → ℚ) : (∑ i : Fin n, F i.rev) = ∑ i, F i :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  rw [he (fun i => ∑ u, 2 * ((p i).tailBand i u).eval (select o w)),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [(p i).evaluate]
  simp [Fin.sum_univ_succ,gateLoad,mul_add]
  split <;> simp

end Layout
end ATSP.Deletion

namespace ATSP.Deletion.Layout
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {x : Amount V}
    {B : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {a b : Fin n → ℚ}
    (p : ∀ i, Allocation x (f i).zone (a i) (b i))

def center (n : ℕ) : Fin (n+n+1) := ⟨n,by omega⟩

abbrev Labels (p : ∀ i, Allocation x (f i).zone (a i) (b i)) :=
  Packet V (cuts x (table p))

omit [DecidableEq V] in
theorem sites (u : Labels p) (j : Fin (n+n)) (g g' : Gate n)
    (h : (lines x (table p)).action u j = some (g,g'))
    (hp : 0 < (lines x (table p)).amount u) :
    (lines x (table p)).right (center n) (u,j.castSucc) ∈ (f g.1).zone ∧
    (lines x (table p)).left (center n) (u,j.succ) ∈ (f g'.1).zone := by
  have act := active (pos_of_mul_pos_right hp (by decide))
  have use := Bands.used _ act.1 act.2
    (show (table p u.1 j).useAt (x u.1) u.2 = some (g,g') from h)
  rw [(lines x (table p)).site]
  cases j using Fin.addCases with
  | left i =>
    have le : (Fin.castAdd n i).castSucc < center n := i.isLt
    simp only [Line.right,ite_eq_left le,lines]
    simp only [table,Fin.addCases_left,Allocation.tailBand] at use
    obtain ⟨hu,he,_⟩ := use.resolve_right (fun h => (lt_irrefl _ h.1))
    have ht := ((p i.rev).tails u.1 hu).1
    split at he <;> cases he <;> exact ⟨ht,ht⟩
  | right i =>
    have hn : ¬(Fin.natAdd n i).castSucc < center n := not_lt.mpr (Nat.le_add_right _ _)
    simp only [Line.right,ite_eq_right hn,lines]
    simp only [table,Fin.addCases_right,Allocation.headBand] at use
    have hh := (p i).heads u.1
    obtain ⟨hl,hr,_⟩ := (p i).spaceIn u.1
    rcases use with ⟨hu,he,_⟩|⟨hu,he,_⟩
    · cases he
      exact ⟨(hh (by linarith)).1,(hh (by linarith)).1⟩
    · cases he
      exact ⟨(hh (by linarith)).1,(hh (by linarith)).1⟩

def route (hx : TourFeasible x) : Routing (Labels p) (n+n) f a b :=
  Network.Portions.compile hx (center n) (fits p) (loads p) (fun i => (p i).low) (sites p)

theorem plan (hx : TourFeasible x) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (r : V) {L : Fin n → ℚ}
    (diam : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i))
    {Z : Finset V} (links : Gates.Links ((route p hx).wires.geometry diam) Z) :
    ∃ Q : Plan V c, Q.price = 2 * price c.cost x +
      ∑ i, cap (f i).W (L i) (a i) (b i) := by
  obtain ⟨Q,hQ⟩ := (route p hx).plan r sys diam links
  have he := bill (b := table p) hx.nonneg (Path.toll Y)
  rw [toll_price hx sys] at he
  exact ⟨Q,hQ.trans (congrArg (· + _) he)⟩

end ATSP.Deletion.Layout
