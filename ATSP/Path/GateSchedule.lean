/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.GateCode
public import ATSP.Local.Priced
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One family of gates, unchanged at the boundary under adjustment -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open Prices Deletion ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def Needs (x φ : Amount V) (Y : Shore B → ℚ) (T : Finset V) : Prop :=
  (∃ i ∈ T, ∃ j ∈ T, ∃ L, Diameter x Y T i j L ∧ 0 < L) ∧
  27/100 < incoming φ T ∧ outgoing φ T < 1/2

structure Action (x φ : Amount V) (Y : Shore B → ℚ) (S T : Finset V) extends
    GenericDecision x φ Y S T where
  fixed : r = .P
  gives : Gives m.model x₀ y₀ H.start H.stop k
  good : succeeds H (localPrice Y S T L) (bonus m.model)

theorem decide_walk (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x)
    (ht : Deletion.Block x Y S T) (proper : T ≠ univ)
    {W : Finset V} (sp : Split (level W) (W \ S) x φ) (sub : T ⊆ W \ S)
    (need : Needs x φ Y T) : Nonempty (Action x φ Y S T) := by
  obtain ⟨⟨i,hi,j,hj,L,hd,hl⟩,hp,he⟩ := need
  have cmp := sp.input_le_exit sub
  have hn : 0 < incoming φ T := lt_trans (by norm_num) hp
  obtain ⟨m⟩ := generic_data ht h hx proper hi hj hd hl sp.nonneg sp.le cmp hp.le
    (he.le.trans_eq half.symm) bounds
  obtain ⟨C,hC,H,hH,ok⟩ := lemma23 bounds m.input m.output m.model m.localInstance
  obtain ⟨k,hk⟩ := code_exists m.model H.start H.stop H.start H.stop
  exact ⟨⟨⟨L,hl,hn,cmp,he,row,m,C,hC.trans (family_le _ _),H,hH,H.start,H.stop,.P,k⟩,
    rfl,hk,ok⟩⟩

def Chosen (p : Node x Y) (φ : Amount V) (clear : Prop) : Prop :=
  (p.Ordinary ∧ (clear → ¬Needs x φ Y p.zone ∧ ¬Needs (rev x) (rev (x-φ)) Y p.zone)) ∨
  (clear ∧
    ((∃ a : Action x φ Y p.prior p.zone,
        p.i = a.H.start.val ∧ p.j = a.H.stop.val ∧ p.l = a.H.trail) ∨
     (∃ a : Action (rev x) (rev (x-φ)) Y p.prior p.zone,
        p.i = a.H.stop.val ∧ p.j = a.H.start.val ∧
        p.i :: p.l = (a.H.start.val :: a.H.trail).reverse)))

theorem chosen_rule (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x)
    : Rule (Chosen (x := x) (Y := Y)) := by
  classical
  intro S T ht proper W φ sp sub clear
  by_cases fwd : clear ∧ Needs x φ Y T
  · obtain ⟨a⟩ := decide_walk h hx ht proper sp sub fwd.2
    exact ⟨_,_,_,a.H.path,.inr ⟨fwd.1,.inl ⟨a,rfl,rfl,rfl⟩⟩⟩
  by_cases revs : clear ∧ Needs (rev x) (rev (x-φ)) Y T
  · obtain ⟨a⟩ := decide_walk (reverse_system h hx) (rev_feasible hx) (reverse_block ht)
      proper (sp.reversed hx) sub revs.2
    obtain ⟨H,hs,he,eq,_⟩ := reverse_candidate a.H Y S
    exact ⟨_,_,_,H.path,.inr ⟨revs.1,.inr ⟨a,congrArg Subtype.val hs,congrArg Subtype.val he,eq⟩⟩⟩
  obtain ⟨i,hi,j,hj,L,hd⟩ := diameter ht h.nonneg
  obtain ⟨l,hl,nd,ho,hw⟩ := interval ht h hi hj
  exact ⟨_,_,_,hl,.inl ⟨⟨nd,ho,hw,L,hd⟩,fun hh =>
    ⟨fun z => fwd ⟨hh,z⟩,fun z => revs ⟨hh,z⟩⟩⟩⟩

variable {ψ : Amount V}

theorem needs_iff (h : Boundary T φ ψ) : Needs x φ Y T ↔ Needs x ψ Y T := by
  unfold Needs
  rw [h.enter,h.exit]

def Action.replace (a : Action x φ Y S T) (h : Boundary T φ ψ) : Action x ψ Y S T :=
  ⟨a.toGenericDecision.replace h,a.fixed,a.gives,a.good⟩

theorem Chosen.replace {p : Node x Y} {a b : Prop} (hp : Chosen p φ a) (eq : a ↔ b)
    (hb : a → Boundary p.zone φ ψ) : Chosen p ψ b := by
  rcases hp with ⟨ho,hn⟩|⟨ha,h⟩
  · refine .inl ⟨ho,fun h => ?_⟩
    have hc := eq.mpr h
    exact ⟨fun z => (hn hc).1 ((needs_iff (hb hc)).mpr z),
      fun z => (hn hc).2 ((needs_iff ((hb hc).opposed x)).mpr z)⟩
  refine .inr ⟨eq.mp ha,?_⟩
  rcases h with ⟨d,hd⟩|⟨d,hd⟩
  · exact .inl ⟨d.replace (hb ha),hd⟩
  · exact .inr ⟨d.replace ((hb ha).opposed x),hd⟩

/-- Algorithm 1, Steps 2–4. This is a single schedule, with a single
adjusted family of splits used by both orientations at every scale. -/
theorem schedule (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x)
    (hs : S.Nonempty) :
    ∃ (n : ℕ) (f : Fin n → Node x Y) (F : Control f S),
      Stable F ∧ (∀ i, Chosen (f i) (F.lower i) (Clear F i)) ∧
      (∑ i, (f i).A) = (∑ R, Y R) - paid Y S ∧ n + S.card ≤ Fintype.card V := by
  obtain ⟨n,f,F,chosen⟩ := adaptive h hx (chosen_rule h hx) hs
  obtain ⟨G,_,stable,eq,hb⟩ := adjust F
  exact ⟨n,f,G,stable,fun i => (chosen i).replace (eq i) (hb i),
    G.schedule.identity,G.schedule.size⟩

end ATSP.Path.Short
