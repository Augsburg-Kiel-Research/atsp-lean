/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Repair
public import ATSP.Runtime.Pivot
public import ATSP.Runtime.Decompose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Computing both lists of Lemma 6

The two lists share a feasibility query. The two decompositions and the
subsequent repairs use only the order of the vertices and the given
list of positive residual shores.
-/

@[expose] public section
namespace ATSP.Runtime.Pivot
open Finset ATSP.Path Rank Local

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {T : Finset V} {v : V}
    {x f : Amount V} {L : List V} {A : List (Finset V)}

def bundle (L : List V) (x f : Amount V) (T : Finset V) (v : V)
    (A : List (Finset V)) : Bundle V :=
  let P := Decompose.run L f T v 1
  ⟨P.length,fun i => Paths.fix L x T v A (Decompose.row P i),Decompose.weight P⟩

omit [BoxLP.Order V] in
theorem bundle_spec (full : ∀ i, i ∈ L) (hv : v ∈ T) (h : Supply x f T v)
    (hs : Shores x T A.toFinset) (ht : ∀ R ∈ A.toFinset, incoming x R = 1) :
    let P := bundle L x f T v A
    Valid x T v A.toFinset P ∧ ∀ M ∈ remote A.toFinset v, Outer (remote A.toFinset v) M →
      P.visit M ≤ incoming f M := by
  let P := Decompose.run L f T v 1
  let q := Decompose.row P
  let w := Decompose.weight P
  let z := fun i => Paths.fix L x T v A (q i)
  obtain ⟨sz,good,tot,cap⟩ := Decompose.decompose_spec full hv h.toDemand zero_lt_one
  have fix := fun i => Paths.fix_spec full h hs ht (good i).2
  have eq (i) : (z i).label = (q i).label := (fix i).2.2.1
  have le := fun i => (fix i).2.2.2.2
  refine ⟨⟨?_,fun i => (good i).1,tot,?_,fun i => (fix i).1,
    fun i => (fix i).2.1,fun i => (fix i).2.2.2.1⟩,?_⟩
  · have hh := card_le_univ (positive f)
    rw [Fintype.card_prod] at hh
    exact sz.trans (Nat.add_le_add_right hh _)
  · intro e
    refine le_trans ?_ ((cap e).trans (h.le e))
    change (∑ i, if (z i).label = e then w i else 0) ≤ _
    refine sum_le_sum fun i _ => ?_
    have hw := (good i).1.le
    rw [eq]
    split
    · rename_i he
      subst e
      exact le_mul_of_one_le_right hw (q i).used
    · exact mul_nonneg hw ((q i).nn e)
  · intro M hm ho
    refine le_trans ?_ (sum_incoming q w cap M)
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i M hm ho) (good i).1.le

def lists (solver : Optimize.Solver) (L : List V) (x : Amount V) (T : Finset V)
    (v : V) (A : List (Finset V)) : Option (Bundle V × Bundle V) :=
  (run solver x T v).map fun f =>
    (bundle L x f T v A,bundle L (rev x) (rev (x-f)) T v A)

theorem lists_spec {solver : Optimize.Solver} (ok : Optimize.Correct solver)
    (full : ∀ i, i ∈ L) (hx : TourFeasible x) (ht : T ≠ univ) (hv : v ∈ T)
    (hs : Shores x T A.toFinset) (he : ∀ R ∈ A.toFinset, incoming x R = 1) :
    ∃ P Q, lists solver L x T v A = some (P,Q) ∧ Valid x T v A.toFinset P ∧
      Valid (rev x) T v A.toFinset Q ∧
      ∀ R ∈ A.toFinset, v ∉ R → P.visit R + Q.visit R ≤ 1 := by
  obtain ⟨f,eq,hf,hg,balance⟩ := supplies ok hx ht hv
  obtain ⟨hP,hp⟩ := bundle_spec full hv hf hs he
  have tight (R) (hr : R ∈ A.toFinset) : incoming (rev x) R = 1 :=
    (cut_balance hx.balance R).trans (he R hr)
  obtain ⟨hQ,hq⟩ := bundle_spec full hv hg hs.reversed tight
  refine ⟨_,_,by rw [lists,eq]; rfl,hP,hQ,fun R hr hn => ?_⟩
  obtain ⟨M,hm,sub,ho⟩ := (hs.remote v).maximal (mem_filter.mpr ⟨hr,hn⟩)
  have heq := balance M (hs.inside M (mem_filter.mp hm).1) (mem_filter.mp hm).2
  exact ((add_le_add (hP.mono sub) (hQ.mono sub)).trans
    (add_le_add (hp _ hm ho) (hq _ hm ho))).trans_eq (heq.trans (he M (mem_filter.mp hm).1))

end ATSP.Runtime.Pivot
