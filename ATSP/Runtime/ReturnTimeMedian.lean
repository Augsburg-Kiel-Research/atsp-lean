/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeQueries

/-! # Exact mass quantiles, fractional allocations and the median objective -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Finset

variable {Ω : Type} {R A : Type} [Code R] [Code A] [DecidableEq A] {e : Ω → R}
    {I : Ω → Type} [∀ u, DecidableEq (I u)] {L : ∀ u, List (I u)} {a : ∀ u, I u → A}
    {q c : ∀ u, I u → ℚ} {b : Ω → ℚ}

theorem lo_time (hl : Scan e L a) (inj : ∀ u, Function.Injective (a u)) (hq : Query e a q)
    (hc : Query e a c) (hb : Runs e b) :
    Runs e (fun u => Return.measure (L u) (q u) (fun j => c u j < b u)) := by
  refine measure_time (p := fun u j => c u j < b u) hl inj hq ?_
  constructor
  intro Γ S _ g r i hg hi
  exact (hc.run r i hg hi).lt (hb.base (p := r) hg)

theorem hi_time (hl : Scan e L a) (inj : ∀ u, Function.Injective (a u)) (hq : Query e a q)
    (hc : Query e a c) (hb : Runs e b) :
    Runs e (fun u => Return.measure (L u) (q u) (fun j => c u j ≤ b u)) := by
  refine measure_time (p := fun u j => c u j ≤ b u) hl inj hq ?_
  constructor
  intro Γ S _ g r i hg hi
  exact (hc.run r i hg hi).le (hb.base (p := r) hg)

theorem median_time (hl : Scan e L a) (inj : ∀ u, Function.Injective (a u)) (hq : Query e a q)
    (hc : Query e a c) :
    Runs e (fun u => Return.median (L u) (q u) (c u)) := by
  let f := fun u => Return.testMedian (L u) (q u) (c u)
  have ht : Scan e (fun u => (L u).filter (f u)) a := by
    refine hl.filter f ?_
    have h : Scan (read L e a) (fun u => L u.w) (fun u => a u.w) := Runs.capture hl
    have low := lo_time h (fun u => inj u.w) (hq.capture L a) (hc.capture L a) (hc.item L)
    have high := hi_time h (fun u => inj u.w) (hq.capture L a) (hc.capture L a) (hc.item L)
    exact ((Runs.const (1/2)).le high).conj (low.lt (.const (1/2)))
  apply (((ht.map c (hc.item _)).atIndex (.const 0)).getD (.const 0)).congr
  intro u
  rw [← List.head?_eq_getElem?,List.head?_map,List.head?_filter]
  rfl

theorem portions_time (hl : Scan e L a) (inj : ∀ u, Function.Injective (a u))
    (hq : Query e a q) (hc : Query e a c) (hb : Runs e b) :
    Query e a (fun u => Return.portions (L u) (q u) (c u) (b u)) := by
  have low := lo_time hl inj hq hc hb
  have high := hi_time hl inj hq hc hb
  have ratio := ((Runs.const 1).sub ((Runs.const 2).mul low)).div (high.sub low)
  constructor
  intro Γ S _ g r i hg hi
  have h := ratio.base (p := r) hg
  have k := hb.base (p := r) hg
  have y := hq.run r i hg hi
  have z := hc.run r i hg hi
  exact (((Runs.const 2).sub h).mul ((z.lt k).branch y (.const 0))).add
    (h.mul ((z.le k).branch y (.const 0)))

theorem trialCost_time (hl : Scan e L a) (inj : ∀ u, Function.Injective (a u))
    (hq : Query e a q) (hc : Query e a c) (hb : Runs e b) :
    Runs e (fun u => Return.trialCost (L u) (q u) (c u) (b u)) := by
  refine hb.sub ((Runs.const 2).mul (sum_time (q := fun u j => q u j * max 0 (b u - c u j))
    hl inj ?_))
  constructor
  intro Γ S _ g r i hg hi
  exact (hq.run r i hg hi).mul ((Runs.const 0).max ((hb.base (p := r) hg).sub (hc.run r i hg hi)))

end ATSP.Runtime.ReturnTime
