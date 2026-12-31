/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.History

/-! # A common schedule with choices depending on previous deletions

At a block the rule sees the original lower flow of its region and
whether both orientations were high at every strict ancestor within
that same region. The proof does not assume that future blocks are
known when the split is chosen.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def Rule (P : Node x Y → Amount V → Prop → Prop) : Prop :=
  ∀ (S T : Finset V) (ht : Block x Y S T), T ≠ univ →
    ∀ (W : Finset V) (φ : Amount V), Split (level W) (W \ S) x φ → T ⊆ W \ S →
      ∀ a : Prop, ∃ i j l, ∃ r : Path.Route x T i j l, P ⟨S,T,ht,i,j,l,r⟩ φ a

namespace History

variable {φ : Finset V → Amount V} {P : Node x Y → Amount V → Prop → Prop}

theorem cascade (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (rule : Rule P)
    (S : Finset V) (hs : S.Nonempty) (φ : Finset V → Amount V) (hr : Ready x Y S φ)
    (allow : Finset V → Finset V → Prop) :
    ∃ (n : ℕ) (f : Fin n → Node x Y) (F : Control f S),
      (∀ W ∈ retained Y S, F.φ W = φ W) ∧
      ∀ i, P (f i) (F.lower i) (allow (F.W i) (f i).zone ∧ Clear F i) := by
  classical
  by_cases done : S = univ
  · subst S
    let f : Fin 0 → Node x Y := Fin.elim0
    have sc : Schedule x Y univ f := .done f
    obtain ⟨p,hp⟩ := sc.splits h hx
    let ψ (W) := if W ∈ retained Y univ then φ W else p W
    have sp (W) : Split (level W) (ActiveSet f W) x (ψ W) := by
      unfold ψ
      split
      next hw =>
        have q := hr W hw
        exact ⟨q.nonneg,q.le,q.increasing,q.decreasing,fun _ hv => by
          obtain ⟨_,i,_⟩ := mem_filter.mp hv
          exact Fin.elim0 i⟩
      next => exact (hp W).1
    exact ⟨0,f,⟨sc,hs,hx,Fin.elim0,fun i => Fin.elim0 i,ψ,sp⟩,
      fun _ hw => ite_eq_left hw,fun i => Fin.elim0 i⟩
  obtain ⟨T,ht⟩ := exists_block x Y done
  obtain ⟨W,ho⟩ := (ht.owner h).exists
  have proper : T ≠ univ := by
    obtain ⟨v,hv⟩ := hs
    exact fun eq => disjoint_left.mp ht.disjoint (eq.symm ▸ mem_univ v) hv
  have sub : T ⊆ W \ S := fun _ hv =>
    mem_sdiff.mpr ⟨ho.2.1 hv,disjoint_left.mp ht.disjoint hv⟩
  obtain ⟨i,j,l,r,ok⟩ := rule S T ht proper W (φ W) (hr W ho.1) sub (allow W T)
  let p : Node x Y := ⟨S,T,ht,i,j,l,r⟩
  have step : S ⊂ p.next := p.progress
  obtain ⟨ψ,hψ,ext⟩ := hr.extend h hx step.1
  let next (D U : Finset V) := allow D U ∧ (W = D → U ⊆ T → High x (φ W) T)
  have lt : Fintype.card V - p.next.card < Fintype.card V - S.card := by
    have := card_lt_card step
    have := card_le_univ p.next
    omega
  obtain ⟨n,f,F,earlier,all⟩ := cascade h hx rule p.next (hs.mono step.1) ψ hψ next
  have agree (D) (hd : D ∈ retained Y S) : F.φ D = φ D :=
    (earlier D (retained_mono Y step.1 hd)).trans (ext D hd)
  have hf : Ready x Y p.prior F.φ := by
    intro D hd
    rw [agree D hd]
    exact hr D hd
  refine ⟨n+1,_,prepend (p := p) hs ho F hf,agree,?_⟩
  intro k
  cases k using Fin.cases with
  | zero =>
    rw [and_iff_left (clear_zero (p := p) hs ho F hf)]
    simp only [Control.lower,prepend,Fin.cons_zero,agree W ho.1]
    exact ok
  | succ k =>
    rw [clear_succ (p := p) hs ho F hf k]
    simp only [Control.lower,prepend,Fin.cons_succ,agree W ho.1]
    simpa only [next,and_assoc,Control.lower] using all k
termination_by Fintype.card V - S.card

end History

theorem adaptive {P : Node x Y → Amount V → Prop → Prop}
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (rule : Rule P)
    (hs : S.Nonempty) :
    ∃ (n : ℕ) (f : Fin n → Node x Y) (F : Control f S),
      ∀ i, P (f i) (F.lower i) (Clear F i) := by
  obtain ⟨φ,hr⟩ := ready h hx S
  obtain ⟨n,f,F,_,all⟩ := History.cascade h hx rule S hs φ hr (fun _ _ => True)
  exact ⟨n,f,F,fun i => by simpa only [true_and] using all i⟩

end ATSP.Local
