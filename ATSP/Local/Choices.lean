/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Orientation
public import ATSP.Local.Adaptive

/-! # The common walk choices of Algorithm 1

A large reference load requires a nonordinary choice only at a first
potentially low node with positive diameter and positive lower input.
A choice in the complementary orientation is recorded as a reversed
support walk in the original order of deletion.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def Needs (x φ : Amount V) (Y : Shore B → ℚ) (T : Finset V) : Prop :=
  (∃ i ∈ T, ∃ j ∈ T, ∃ L, Diameter x Y T i j L ∧ 0 < L) ∧
  0 < incoming φ T ∧ outgoing φ T < 1/2 ∧
  ∃ s, Scale.rowFor (1/outgoing φ T) 2 Scales.rows = some s ∧
    117/200 + 1/100000000 < load s (incoming φ T) (outgoing φ T)

/-- All data required to use the first-gate bound are fixed at this step. -/
structure GenericDecision (x φ : Amount V) (Y : Shore B → ℚ) (S T : Finset V) where
  L : ℚ
  pos : 0 < L
  dpos : 0 < incoming φ T
  order : incoming φ T ≤ outgoing φ T
  low : outgoing φ T < 1/2
  s : Scales.Row
  m : GenericData x φ Y S T L s
  C : Finset (Candidate x T)
  size : C.card ≤ budget (Fintype.card V) T.card
  H : Candidate x T
  tested : H ∈ C
  x₀ : T
  y₀ : T
  r : Table.ArmChoice
  k : Table.Code

/-- A decision validated by the tour scale law. -/
structure Decision (x φ : Amount V) (Y : Shore B → ℚ) (S T : Finset V) extends
    GenericDecision x φ Y S T where
  row : Scale.rowFor (1/outgoing φ T) 2 Scales.rows = some s
  large : 117/200 + 1/100000000 < load s (incoming φ T) (outgoing φ T)
  good : m.succeeds H x₀ y₀ r k

theorem decide_walk (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x)
    (hex : ∀ s ∈ Scales.rows, Table.Excluded s) (ht : Block x Y S T) (proper : T ≠ univ)
    {W : Finset V} (sp : Split (level W) (W \ S) x φ) (sub : T ⊆ W \ S)
    (need : Needs x φ Y T) : Nonempty (Decision x φ Y S T) := by
  obtain ⟨⟨i,hi,j,hj,L,hd,hl⟩,hp,he,s,hr,hg⟩ := need
  have cmp := sp.input_le_exit sub
  obtain ⟨m⟩ := data ht h hx proper hi hj hd hl sp.nonneg sp.le hp cmp he hr hg
  obtain ⟨C,hC,H,hH,a,b,r,k,ok⟩ := m.choose (hex s m.member)
  exact ⟨⟨⟨L,hl,hp,cmp,he,s,m.toGenericData,C,hC,H,hH,a,b,r,k⟩,hr,hg,ok⟩⟩

def Chosen (p : Node x Y) (φ : Amount V) (clear : Prop) : Prop :=
  (p.Ordinary ∧ (clear → ¬Needs x φ Y p.zone ∧ ¬Needs (rev x) (rev (x-φ)) Y p.zone)) ∨
  (clear ∧
    ((∃ a : Decision x φ Y p.prior p.zone,
        p.i = a.H.start.val ∧ p.j = a.H.stop.val ∧ p.l = a.H.trail) ∨
     (∃ a : Decision (rev x) (rev (x-φ)) Y p.prior p.zone,
        p.i = a.H.stop.val ∧ p.j = a.H.start.val ∧
        p.i :: p.l = (a.H.start.val :: a.H.trail).reverse)))

theorem chosen_rule (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x)
    (hex : ∀ s ∈ Scales.rows, Table.Excluded s) : Rule (Chosen (x := x) (Y := Y)) := by
  classical
  intro S T ht proper W φ sp sub clear
  by_cases fwd : clear ∧ Needs x φ Y T
  · obtain ⟨a⟩ := decide_walk h hx hex ht proper sp sub fwd.2
    exact ⟨_,_,_,a.H.path,.inr ⟨fwd.1,.inl ⟨a,rfl,rfl,rfl⟩⟩⟩
  by_cases revs : clear ∧ Needs (rev x) (rev (x-φ)) Y T
  · obtain ⟨a⟩ := decide_walk (reverse_system h hx) (rev_feasible hx) hex (reverse_block ht)
      proper (sp.reversed hx) sub revs.2
    obtain ⟨H,hs,he,eq,_⟩ := reverse_candidate a.H Y S
    exact ⟨_,_,_,H.path,.inr ⟨revs.1,.inr ⟨a,congrArg Subtype.val hs,congrArg Subtype.val he,eq⟩⟩⟩
  obtain ⟨i,hi,j,hj,L,hd⟩ := diameter ht h.nonneg
  obtain ⟨l,hl,nd,ho,hw⟩ := interval ht h hi hj
  exact ⟨_,_,_,hl,.inl ⟨⟨nd,ho,hw,L,hd⟩,fun hh =>
    ⟨fun z => fwd ⟨hh,z⟩,fun z => revs ⟨hh,z⟩⟩⟩⟩

theorem choose_schedule (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x)
    (hex : ∀ s ∈ Scales.rows, Table.Excluded s) (hs : S.Nonempty) :
    ∃ (n : ℕ) (f : Fin n → Node x Y) (F : Control f S),
      ∀ i, Chosen (f i) (F.lower i) (Clear F i) :=
  adaptive h hx (chosen_rule h hx hex) hs

end ATSP.Local
