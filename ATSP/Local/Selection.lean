/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Collection
public import ATSP.Scaled.Uniform
public import ATSP.Path.Selected
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The two orientations of the common endpoint trial

One rational endpoint supports the selections, tariffs and price
comparison for the entire schedule. The amount K pays for the physical
arcs. The initial seed has already collected its met prices.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V}
    {F : Control f S} {r : Fin n → Lines}

theorem price_generic {q : Scale.Test} (h : System 0 (arcCost c) x Y π)
    (rates : ∀ i, GenericPriced F i (r i)) (hq : q ∈ Scale.tests (thresholds F)) (o : Bool) :
    let b := ∑ i, evaluate (r i) (thresholds F) q o
    Rooted.Selected x Y S q.1 b ∨ Rooted.Selected (rev x) Y S q.1 b := by
  cases o
  · obtain ⟨D,a,hp,hc,le⟩ := collection (r := fun i Q => r i Q false)
      (valid_pattern hq) h (fun i => (rates i).direct)
    exact .inl ⟨n,f,F,_,D,a,hc,fun _ s hs => s.uniform hp h hs,sum_le_sum (fun i _ => le i)⟩
  · choose g m using fun i => mirror_node h F.feasible (f i)
    obtain ⟨D,a,hp,hc,le⟩ := collection (r := fun i Q => r i Q true)
      (rev_pattern m hq) (reverse_system h F.feasible) (fun i => (rates i).reverse m h)
    exact .inr ⟨n,g,reverseControl F m,_,D,a,hc,
      fun _ s hs => s.uniform hp (reverse_system h F.feasible) hs,sum_le_sum (fun i _ => le i)⟩

theorem price_orientation {q : Scale.Test} (h : System 0 (arcCost c) x Y π)
    (rates : ∀ i, Priced F i (r i)) (hq : q ∈ Scale.tests (thresholds F)) (o : Bool) :
    let b := ∑ i, evaluate (r i) (thresholds F) q o
    Rooted.Selected x Y S q.1 b ∨ Rooted.Selected (rev x) Y S q.1 b :=
  price_generic h (fun i => (rates i).generic) hq o

/-- The scan uses only the collected rational lines. At most
`2 + 4*n` endpoints are compared in each orientation. -/
def winner (Q : Finset ℚ) (r : Fin n → Lines) (K : ℚ) : Scale.Test × Bool :=
  Scale.search Q (fun p o => p.1*K + ∑ i, evaluate (r i) Q p o)

theorem scan_count (F : Control f S) :
    1 + (Scale.candidates (thresholds F)).length ≤ 2 + 4*n := by
  have hc : (thresholds F).card ≤ n*2 := by
    refine card_image_le.trans_eq ?_
    simp
  have := Scale.candidates_length (thresholds F)
  omega

theorem winner_spec {K C : ℚ} {q : Scale.Test} {o : Bool}
    (h : System 0 (arcCost c) x Y π) (rates : ∀ i, GenericPriced F i (r i))
    (hq : q ∈ Scale.tests (thresholds F))
    (cost : q.1*K + ∑ i, evaluate (r i) (thresholds F) q o ≤ C) :
    let w := winner (thresholds F) r K
    let b := ∑ i, evaluate (r i) (thresholds F) w.1 w.2
    2 ≤ w.1.1 ∧ (Rooted.Selected x Y S w.1.1 b ∨ Rooted.Selected (rev x) Y S w.1.1 b) ∧
      w.1.1*K + b ≤ C := by
  obtain ⟨hm,le⟩ := Scale.search_spec (thresholds F)
    (fun p o => p.1*K + ∑ i, evaluate (r i) (thresholds F) p o)
  exact ⟨(Scale.mem_tests hm).1,price_generic h rates hm _,(le q hq o).trans cost⟩

theorem selection (hex : ∀ s ∈ Scales.rows, Table.Excluded s) :
    Rooted.Select V (207907096/100000000) (717/200+4/100000000) := by
  intro A S x Y π c h hx hs K hK
  obtain ⟨n,f,F,stable,choices,_,_⟩ := schedule h hx hex hs
  choose g hg using fun i => exists_priced (F := F) (i := i) (choices i)
  obtain ⟨q,hq,o,le⟩ := select h stable hg hK
  exact ⟨_,_,winner_spec h (fun i => (hg i).generic) hq le⟩

end ATSP.Local
