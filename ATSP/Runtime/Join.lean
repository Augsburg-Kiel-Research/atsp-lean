/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Board
public import ATSP.Runtime.Generator
public import ATSP.Runtime.Additional
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Constructing and testing the two kinds of joined walk -/

@[expose] public section
namespace ATSP.Runtime.Pivot
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank Local
open Process (Walk)

variable {V : Type} [DecidableEq V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {v : T} {ξ : ℚ}

abbrev Segment (V : Type) := V × List V

def turn (w : Walk V) : Walk V := (w.2.1,w.1,(w.1 :: w.2.2).reverse.tail)

def link (p q : Segment V) : Walk V :=
  (p.1,q.1,p.2 ++ (q.1 :: q.2).reverse.tail)

def Low (x : Amount V) (T : Finset V) (Y : A → ℚ) (ξ : ℚ) (w : Walk V) : Prop :=
  Route x T w.1 w.2.1 w.2.2 → Local.score Y w.1 w.2.2 ≤ K + ξ

theorem low_turn {w : Walk V} (h : Low x T Y ξ (turn w)) :
    Low (rev x) T Y ξ w := by
  intro hp
  obtain ⟨m,hm,eq,hcost⟩ := reverse_cost Y hp
  unfold Low turn at h
  dsimp only at h
  rw [← eq,List.tail_cons] at h
  have he : see w.2.1 m = see w.1 w.2.2 := by
    funext R
    simp only [see,hit,eq,List.toFinset_reverse]
  rw [Local.score,← hcost,← he]
  exact h hm

theorem low_link {s t u : V} {l m : List V} (p : Route x T s u l)
    (q : Route (rev x) T t u m) (h : Low x T Y ξ (link (s,l) (t,m))) :
    joined Y (see s l) (see t m) (fare Y s l) (fare Y t m) ≤ K + ξ := by
  obtain ⟨r,hr,eq,hcost⟩ := reverse_cost Y q
  unfold Low link at h
  dsimp only at h
  rw [← eq,List.tail_cons] at h
  have he : see u r = see t m := by
    funext R
    simp only [see,hit,eq,List.toFinset_reverse]
  have hh := h (p.append hr)
  unfold Local.score fare at hh
  unfold joined fare
  unfold fare at hcost
  rw [path_union p,he,p.walk.charge_append,hcost] at hh
  exact hh

variable [Fintype V] {P Q : Bundle V} {a b F J : ℚ}

def segments (vs : List T) (L : List V) (As : List (Finset V)) (x : Amount V)
    (v : T) (d : T → T → ℚ) (P : Bundle V) : List (Segment V) :=
  let i := (vs.argmax (fun i => d i v)).getD v
  let l := Paths.normalize L x T As i ((Paths.shortest L x T (fun _ _ => 0) i v).getD [])
  (i.val,l) :: List.ofFn fun j => ((P.row j).start,(P.row j).tail)

theorem segments_size (vs : List T) (L : List V) (As : List (Finset V)) (x : Amount V)
    (v : T) (d : T → T → ℚ) (P : Bundle V) :
    (segments vs L As x v d P).length = P.n+1 := by simp [segments]

theorem member {board : Board x T A} {d : T → T → ℚ} {valid : Valid x T v.val A P}
    {p : Side x T v.val Y P a F} (hc : Board.contains (board.arms d valid) p)
    {s : V} {l : List V} (h : p.named s l) :
    (s,l) ∈ segments board.order board.L board.shores x v d P ∧ Legal x T v.val A s l := by
  obtain ⟨t,ht,rfl,rfl⟩ := hc s l h
  refine ⟨?_,t.legal⟩
  rcases List.mem_cons.mp ht with rfl|ht
  · exact List.mem_cons_self
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
  exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

def extra (L : List V) (As : List (Finset V)) (x : Amount V) (v : T)
    (Y : A → ℚ) (q : Segment V) (i : T) : Walk V :=
  link (i.val,Additional.route L As x T v.val (imageWeight Y (see q.1 q.2)) i.val) q

theorem tested (board : Board x T A) (hy : ∀ R, 0 ≤ Y R)
    {t : V} {m : List V} (q : Legal (rev x) T v.val A t m)
    (h : ∀ i ∈ board.order, Low x T Y ξ (extra board.L board.shores x v Y (t,m) i)) :
    Tested x T v.val Y (see t m) (fare Y t m) ξ := by
  have hn (R) : 0 ≤ see t m R := hit_nonneg _ _ _
  have hw := imageWeight_nn (v := v.val) hy hn
  refine ⟨Additional.distances board.full board.enum board.hs board.strong v.property hw,
    fun s hs => ?_⟩
  obtain ⟨leg,eq⟩ := Additional.witness board.full board.enum board.hs board.strong
    v.property hw hs
  exact ⟨_,leg,eq,low_link leg.route q.route (h ⟨s,hs⟩ (board.covers _))⟩

end ATSP.Runtime.Pivot
