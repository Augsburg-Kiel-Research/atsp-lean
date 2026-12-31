/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Repair
public import ATSP.Local.Criterion
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith

/-! # The common endpoint table and the lists at a pivot

For each direction the only extra path is from a vertex at maximum
directed distance. The choice is independent of the minimizing pair in
the failed table and of the proposed value of the remaining slack.
-/

@[expose] public section
namespace ATSP.Runtime.Pivot
open Finset ATSP.Path Scale.Ports Rank Local

variable {V : Type} [DecidableEq V] [Fintype V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {v : T} {P : Bundle V}

/-- Both orders are supplied, so taking a representative of a multiset
is unnecessary. -/
structure Board (x : Amount V) (T : Finset V) (A : Finset (Finset V)) where
  L : List V
  full : ∀ i, i ∈ L
  shores : List (Finset V)
  enum : shores.toFinset = A
  order : List T
  covers : ∀ i, i ∈ order
  size : order.length ≤ T.card
  hs : Shores x T A
  strong : Prices.Strong x T

structure Arm (x : Amount V) (T : Finset V) (A : Finset (Finset V)) (v : T) where
  start : V
  trail : List V
  legal : Legal x T v.val A start trail

def armOf (h : Valid x T v.val A P) (j : Fin P.n) : Arm x T A v :=
  ⟨(P.row j).start,(P.row j).tail,h.legal j⟩

namespace Board
variable (b : Board x T A)

def swap : Board (rev x) T A :=
  ⟨b.L,b.full,b.shores,b.enum,b.order,b.covers,b.size,b.hs.reversed,reversed_strong b.strong⟩

def trace (i j : T) :=
  Paths.normalize b.L x T b.shores i
    ((Paths.shortest b.L x T (fun _ _ => 0) i j).getD [])

theorem trace_spec (i j : T) : Legal x T j.val A i.val (b.trace i j) := by
  obtain ⟨l,eq,h,_⟩ := Paths.zero_path b.full b.strong i.property j.property
  have hs : Shores x T b.shores.toFinset := b.enum.symm ▸ b.hs
  obtain ⟨hr,nd,once,_⟩ := Paths.repair_spec b.full hs h
  rw [b.enum] at once
  simp only [trace,eq,Option.getD_some]
  exact ⟨hr,nd,once⟩

def entry (i j : T) : Arm x T A j := ⟨i,b.trace i j,b.trace_spec i j⟩

def table (e : T × T) : Candidate x T := ⟨e.1,e.2,b.trace e.1 e.2,(b.trace_spec _ _).route⟩

def farthest (d : T → T → ℚ) (v : T) : T :=
  (b.order.argmax (fun i => d i v)).getD v

omit [Fintype V] in
theorem greatest (d : T → T → ℚ) (v j : T) : d j v ≤ d (b.farthest d v) v := by
  unfold farthest
  cases h : b.order.argmax (fun i => d i v) with
  | none => exact (List.not_mem_nil (List.argmax_eq_none.mp h ▸ b.covers j)).elim
  | some i => exact List.le_of_mem_argmax (f := fun u => d u v) (b.covers j) h

def arms (d : T → T → ℚ) (h : Valid x T v.val A P) : List (Arm x T A v) :=
  b.entry (b.farthest d v) v :: List.ofFn (armOf h)

theorem arms_length (d : T → T → ℚ) (h : Valid x T v.val A P) :
    (b.arms d h).length = P.n + 1 := by simp [arms]

def contains {a F : ℚ} (ts : List (Arm x T A v)) (r : Side x T v.val Y P a F) : Prop :=
  ∀ s l, r.named s l → ∃ t ∈ ts, t.start = s ∧ t.trail = l

variable {I : Type*} [Fintype I] [DecidableEq I] {site : I → T} {cap : I → ℚ}
    {d : T → T → ℚ} {a F C : ℚ}

theorem side (hd : Lengths x T Y d)
    (valid : Valid x T v.val A P) (u : Labels x T site cap)
    (bound : ∀ i : T, d i v ≤ 1 - a) (far : ∃ i : T, d i v = 1 - a)
    (mh : Marginals cap (fun j => 1 - a - d (site j) v) F C) :
    ∃ r : Side x T v.val Y P a F, Portions P r.D F C ∧ contains (b.arms d valid) r := by
  let D (i : V) := if hi : i ∈ T then 1 - a - d ⟨i,hi⟩ v else 0
  have eq (i : T) : D i = 1 - a - d i v := by simp [D]
  have low (s l) (hl : Legal x T v.val A s l) : 1 - a - D s ≤ fare Y s l := by
    let i : T := ⟨s,hl.route.start⟩
    change 1 - a - D i ≤ _
    rw [eq]
    linarith only [hd.lower i v l hl.route]
  have nn (i) (hi : i ∈ T) : 0 ≤ D i := by
    rw [show D i = 1-a-d ⟨i,hi⟩ v from eq ⟨i,hi⟩]
    exact sub_nonneg.mpr (bound _)
  have link (j : I) : (1 - a - d (site j) v) = D (site j) := (eq _).symm
  have mean := mh.full _ (u.selection valid valid.self_selection)
  rw [u.collected_gain valid link] at mean
  let i := b.farthest d v
  have he : d i v = 1-a := by
    obtain ⟨j,hj⟩ := far
    exact le_antisymm (bound i) (hj.symm.le.trans (b.greatest d v j))
  let t := b.entry i v
  have zero : D i = 0 := by rw [eq,he,sub_self]
  refine ⟨⟨valid,D,nn,low,mean,i,t.trail,t.legal,zero⟩,⟨fun γ hγ z hz => ?_⟩,?_⟩
  swap
  · intro s l named
    rcases named with ⟨rfl,rfl⟩ | ⟨j,rfl,rfl⟩
    · exact ⟨t,List.mem_cons_self,rfl,rfl⟩
    exact ⟨armOf valid j,List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩),rfl,rfl⟩
  have cmp := mh.part γ hγ _ (u.selection valid hz)
  rw [u.collected_gain valid link] at cmp
  exact cmp

end Board
end ATSP.Runtime.Pivot
