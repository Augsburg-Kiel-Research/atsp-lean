/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Walks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # A common deletion order and the price identity (3)

Each step is chosen without reference to a scale or orientation. Every node
records the previous visits. This allows other choices of middle walks
with the same accounting identity. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Path Network

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

structure Node (x : Amount V) (Y : Prices.Shore B → ℚ) where
  prior : Finset V
  zone : Finset V
  block : Block x Y prior zone
  i : V
  j : V
  l : List V
  route : Route x zone i j l

namespace Node
def next (p : Node x Y) := p.prior ∪ (p.i :: p.l).toFinset
def A (p : Node x Y) := coverage (residual Y p.prior) p.i p.l
def W (p : Node x Y) := charge (Path.toll Y) p.i p.l

omit [Fintype V] in
theorem progress (p : Node x Y) : p.prior ⊂ p.next :=
  ⟨subset_union_left,fun h => disjoint_left.mp p.block.disjoint p.route.start
    (h (mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)))⟩

theorem gain (p : Node x Y) : paid Y p.next = paid Y p.prior + p.A :=
  paid_step _ _ _ _

theorem nonneg (p : Node x Y) (hy : ∀ R, 0 ≤ Y R) : 0 ≤ p.W :=
  charge_nonneg (toll_nonneg hy) _ _

structure Ordinary (p : Node x Y) : Prop where
  simple : (p.i :: p.l).Nodup
  once : ∀ R, 0 < residual Y p.prior R → Once R.val p.i p.l
  tollBound : p.W ≤ p.A
  farthest : ∃ L, Diameter x Y p.zone p.i p.j L

theorem Ordinary.arms {p : Node x Y} (h : Ordinary p) :
    ∀ a ∈ p.zone, ∀ b ∈ p.zone, ∃ l, Route x p.zone a b l ∧
      charge (Path.toll Y) a l ≤ p.A := by
  obtain ⟨L,hd⟩ := h.farthest
  intro a ha b hb
  obtain ⟨l,hl,hw⟩ := hd.bounded a ha b hb
  exact ⟨l,hl,hw.trans ((hd.attained _ p.route).trans h.tollBound)⟩

theorem exists_ordinary (h : Prices.System 0 (Prices.arcCost c) x Y π)
    (hs : S ≠ univ) : ∃ p : Node x Y, p.prior = S ∧ Ordinary p := by
  obtain ⟨T,ht⟩ := exists_block x Y hs
  obtain ⟨i,hi,j,hj,L,hd⟩ := diameter ht h.nonneg
  obtain ⟨l,hl,nd,ho,hw⟩ := interval ht h hi hj
  exact ⟨⟨S,T,ht,i,j,l,hl⟩,rfl,nd,ho,hw,_,hd⟩

end Node

inductive Schedule (x : Amount V) (Y : Prices.Shore B → ℚ) :
    Finset V → {n : ℕ} → (Fin n → Node x Y) → Prop
  | done (f : Fin 0 → Node x Y) : Schedule x Y univ f
  | step {n : ℕ} (p : Node x Y) {f : Fin n → Node x Y}
      (tail : Schedule x Y p.next f) : Schedule x Y p.prior (Fin.cons p f)

variable {n : ℕ} {f : Fin n → Node x Y}

theorem Schedule.identity (h : Schedule x Y S f) :
    ∑ i, (f i).A = (∑ R, Y R) - paid Y S := by
  induction h with
  | done => simp [paid_univ]
  | step p _ ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ih, p.gain]
    linarith

theorem Schedule.size (h : Schedule x Y S f) : n + S.card ≤ Fintype.card V := by
  induction h with
  | done => simp
  | step p _ ih =>
    have := card_lt_card p.progress
    omega

theorem ordinary (h : Prices.System 0 (Prices.arcCost c) x Y π) (S : Finset V) :
    ∃ (n : ℕ) (f : Fin n → Node x Y), Schedule x Y S f ∧ ∀ i, (f i).Ordinary := by
  by_cases hs : S = univ
  · subst S
    exact ⟨0,Fin.elim0,.done _,fun i => Fin.elim0 i⟩
  obtain ⟨p,rfl,hp⟩ := Node.exists_ordinary h hs
  have lt : Fintype.card V - p.next.card < Fintype.card V - p.prior.card := by
    have := card_lt_card p.progress
    have := card_le_univ p.next
    omega
  obtain ⟨n,f,hf,ho⟩ := ordinary h p.next
  refine ⟨n+1,_,.step p hf,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero]
  | succ i => simpa only [Fin.cons_succ] using ho i
termination_by Fintype.card V - S.card

end ATSP.Deletion
