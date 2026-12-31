/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Join
public import ATSP.Certificate.Tour.Failure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # The finite table, minimizing pair, and inequalities (12) and (13) -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Certificate.Tour Rank

variable {V : Type*} [DecidableEq V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {p ξ : ℚ} {d U : T → T → ℚ}

structure Candidate (x : Amount V) (T : Finset V) where
  start : T
  stop : T
  trail : List V
  path : Route x T start.val stop.val trail

def Candidate.value (H : Candidate x T) (Y : A → ℚ) : ℚ := score Y H.start H.trail

/-- Equation (11) in the normalization of the rational certificate. -/
def Candidate.Good (H : Candidate x T) (Y : A → ℚ) (U : T → T → ℚ) (p : ℚ) :=
  2 + p + 1/100000000 - U H.start H.stop ≤ H.value Y

/-- Distances needed by the table argument. -/
structure Lengths (x : Amount V) (T : Finset V) (Y : A → ℚ) (d : T → T → ℚ) : Prop where
  nn : ∀ i j, 0 ≤ d i j
  le : ∀ i j, d i j ≤ 1
  diameter : ∃ i j, d i j = 1
  lower : ∀ i j : T, ∀ l, Route x T i.val j.val l → d i j ≤ fare Y i l

theorem Lengths.reverse (h : Lengths x T Y d) : Lengths (rev x) T Y (fun i j => d j i) := by
  obtain ⟨i,j,hd⟩ := h.diameter
  refine ⟨fun i j => h.nn j i,fun i j => h.le j i,⟨j,i,hd⟩,fun i j l hp => ?_⟩
  obtain ⟨r,hr,_,he⟩ := reverse_cost Y hp
  exact (h.lower j i _ hr).trans_eq he

theorem Candidate.reverse (H : Candidate (rev x) T) (Y : A → ℚ) :
    ∃ G : Candidate x T, G.value Y = H.value Y ∧ G.start = H.stop ∧ G.stop = H.start := by
  obtain ⟨r,hr,he⟩ := reverse_score Y H.path
  exact ⟨⟨H.stop,H.start,r,hr⟩,he,rfl,rfl⟩

theorem table_candidates (hs : Shores x T A) (strong : Prices.Strong x T) :
    ∃ F : T × T → Candidate x T, ∀ e,
      (F e).start = e.1 ∧ (F e).stop = e.2 ∧ Legal x T e.2 A e.1 (F e).trail := by
  choose l hl using (fun e : T × T => table hs strong e.1.property e.2.property)
  exact ⟨fun e => ⟨e.1,e.2,l e,(hl e).route⟩,fun e => ⟨rfl,rfl,hl e⟩⟩

/-- The extra field gives (13) for every further candidate that fails. -/
structure Worst (x : Amount V) (T : Finset V) (Y : A → ℚ) (d U : T → T → ℚ)
    (p ξ : ℚ) (i j : T) : Prop where
  range : 0 ≤ ξ ∧ ξ ≤ p - Table.offset
  main : U i j = p - Table.offset - ξ
  least : ∀ s t, U i j ≤ U s t
  other : ∀ s t, U s t ≤ p - Table.offset + K*(1-d s t)
  failed : ∀ H : Candidate x T, ¬ H.Good Y U p → H.value Y ≤ K + ξ

theorem table_failure {F : T × T → Candidate x T}
    (hy : ∀ R, 0 ≤ Y R) (hd : Lengths x T Y d) (hu : ∀ i j, 0 ≤ U i j)
    (hf : ∀ e, (F e).start = e.1 ∧ (F e).stop = e.2 ∧ Legal x T e.2 A e.1 (F e).trail)
    (fail : ∀ e, ¬ (F e).Good Y U p) :
    ∃ i j ξ, Worst x T Y d U p ξ i j := by
  have other (s t) : U s t ≤ p - Table.offset + K*(1-d s t) := by
    obtain ⟨hs,ht,leg⟩ := hf (s,t)
    have bad := lt_of_not_ge (fail (s,t))
    rw [Candidate.value,hs,ht] at bad
    have low := hd.lower s t _ leg.route
    have le := leg.score_le hy
    unfold K at le
    unfold Table.offset B K
    linarith only [bad,le,low]
  obtain ⟨a,b,eq⟩ := hd.diameter
  obtain ⟨⟨i,j⟩,_,min⟩ := exists_min_image univ (fun e : T × T => U e.1 e.2)
    ⟨(a,b),mem_univ _⟩
  have least (s t) : U i j ≤ U s t := min (s,t) (mem_univ _)
  let ξ := p - Table.offset - U i j
  refine ⟨i,j,ξ,⟨?_,?_⟩,?_,least,other,?_⟩
  · have le := other a b
    rw [eq,sub_self,mul_zero,add_zero] at le
    exact sub_nonneg.mpr ((least a b).trans le)
  · exact sub_le_self _ (hu _ _)
  · unfold ξ
    ring
  · intro H hf
    have lt := lt_of_not_ge hf
    unfold ξ Table.offset B K
    linarith only [lt,least H.start H.stop]

end ATSP.Local
