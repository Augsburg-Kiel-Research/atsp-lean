/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DecisionGenerator
public import ATSP.Local.Priced
public import ATSP.Local.Preserve

/-! # Saving the trial that determined the deletion walk

The signed result retains the walk in the orientation in which its
charge was tested. The deletion itself always uses the forward graph.
A successful search also returns the complete local model and its
decision, so later gate evaluations need no additional trial search.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Retain
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point prices)
open Process (Walk)
open ATSP.Runtime.Decision (Trial Source Request)

variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ ψ : Amount V} {p : Point V} {L : List V} {Y : Shore B → ℚ}
    {F R : Source V} {g : Node x Y} {a b : Prop}

structure Stamp (V : Type) where
  reversed : Bool
  original : Walk V
  x₀ : V
  y₀ : V
  arm : Table.ArmChoice
  code : Table.Code

def stamp (rev : Bool) (t : Trial x T) : Stamp V :=
  ⟨rev,Decision.walk t.H,t.x₀,t.y₀,t.r,t.k⟩

omit [DecidableEq V] [Fintype V] in
theorem stamp_injective (rev : Bool) :
    Function.Injective (stamp (T := T) (x := x) rev) := by
  rintro ⟨⟨i,j,l,hl⟩,u,v,r,k⟩ ⟨⟨i',j',l',hl'⟩,u',v',r',k'⟩
  simp [stamp,Decision.walk,and_assoc]

def trial (d : Local.Decision x φ Y S T) : Trial x T := ⟨d.H,d.x₀,d.y₀,d.r,d.k⟩

def reverseWalk (H : Candidate x T) : Walk V :=
  (H.stop,H.start,(H.start.val :: H.trail).reverse.tail)

def special (r : V) (L : List V) (full : ∀ i, i ∈ L) (x φ : Amount V)
    (p : Point V) (B S T : Finset V) (F R : Source V) : Walk V × Option (Stamp V) :=
  if Paths.needs L x φ T (Sparse.edge p B) then
    ((Decision.choose L full x φ p B S T F).map fun t =>
      (Decision.walk t.H, some (stamp false t))).getD ((r,r,[]),none)
  else
    ((Decision.choose L full (rev x) (rev (x-φ)) p B S T R).map fun t =>
      (reverseWalk t.H, some (stamp true t))).getD ((r,r,[]),none)

theorem special_eq (r : V) (full : ∀ i, i ∈ L) (x φ : Amount V)
    (p : Point V) (B S T : Finset V) (F R : Source V) (flag : Bool) :
    (special r L full x φ p B S T F R).1 =
      Decision.picker r L full x p B F R S T φ flag := by
  unfold special Decision.picker
  split
  · cases Decision.choose L full x φ p B S T F <;> rfl
  · cases Decision.choose L full (rev x) (rev (x-φ)) p B S T R <;> rfl

/-- Only the proof projects to the raw evaluator. The program itself
runs the typed search once and retains its full validated result. -/
def winner (q : Request x φ p B S T) (hf : Decision.Covers q.order x p B F)
    (hn : Needs x φ (prices p B) T) :
    {d : Local.Decision x φ (prices p B) S T //
      Decision.raw q.order q.full x φ p B S T ((F S T φ).filterMap (Decision.certify x T))
        = some (trial d)} := by
  let C := (F S T φ).filterMap (Decision.certify x T)
  have hc : C.length ≤ budget (Fintype.card V) T.card := by
    obtain ⟨_,hw⟩ := q.needed.mpr hn
    exact (List.length_filterMap_le _ _).trans (hf q rfl hw).1
  have good : ∃ d, q.run C hc = some d ∧
      Decision.raw q.order q.full x φ p B S T C = some (trial d) := by
    obtain ⟨_,hw⟩ := q.needed.mpr hn
    obtain ⟨_,H,mem,i,j,r,k,ok⟩ := hf q rfl hw
    have hh : H ∈ C := List.mem_filterMap.mpr ⟨Decision.walk H,mem,Decision.certify_walk H⟩
    obtain ⟨d,hd,_,eq⟩ := q.run_spec hw hc ⟨H,hh,i,j,r,k,ok⟩
    exact ⟨d,hd,(q.raw_eq hw C).trans eq⟩
  have pres : (q.run C hc).isSome := by
    obtain ⟨_,eq,_⟩ := good
    rw [eq]
    rfl
  refine ⟨(q.run C hc).get pres,?_⟩
  obtain ⟨d,eq,h⟩ := good
  rw [show (q.run C hc).get pres = d from Option.some.inj ((Option.some_get pres).trans eq)]
  exact h

/-- The gate data carried by one node before or after adjustment. -/
inductive Entry (g : Node x Y) (φ : Amount V) (clear : Prop) where
  | regular (D : ℚ) (hd : Diameter x Y g.zone g.i g.j D)
      (ho : Local.Routine g φ clear)
  | forward (hc : clear) (d : Local.Decision x φ Y g.prior g.zone)
      (hi : g.i = d.H.start.val) (hj : g.j = d.H.stop.val) (hl : g.l = d.H.trail)
  | backward (hc : clear) (d : Local.Decision (rev x) (rev (x-φ)) Y g.prior g.zone)
      (hi : g.i = d.H.stop.val) (hj : g.j = d.H.start.val)
      (hl : g.i :: g.l = (d.H.start.val :: d.H.trail).reverse)

def Entry.tag : Entry g φ a → Option (Stamp V)
  | .regular .. => none
  | .forward _ d .. => some (stamp false (trial d))
  | .backward _ d .. => some (stamp true (trial d))

theorem Entry.chosen (e : Entry g φ a) : Chosen g φ a := by
  cases e with
  | regular _ _ ho => exact .inl ho
  | forward hc d hi hj hl => exact .inr ⟨hc,.inl ⟨d,hi,hj,hl⟩⟩
  | backward hc d hi hj hl => exact .inr ⟨hc,.inr ⟨d,hi,hj,hl⟩⟩

/-- Only the proofs and boundary flow indices change in a special entry. -/
def Entry.replace (e : Entry g φ a) (eq : a ↔ b) (hb : a → Boundary g.zone φ ψ) :
    Entry g ψ b :=
  match e with
  | .regular D hd ho => .regular D hd ⟨ho.1,fun ok =>
      let hc := eq.mpr ok
      ⟨fun z => (ho.2 hc).1 ((hb hc).needs.mpr z),
        fun z => (ho.2 hc).2 (((hb hc).opposed x).needs.mpr z)⟩⟩
  | .forward hc d hi hj hl => .forward (eq.mp hc) (d.replace (hb hc)) hi hj hl
  | .backward hc d hi hj hl =>
      .backward (eq.mp hc) (d.replace ((hb hc).opposed x)) hi hj hl

theorem Entry.replace_tag (e : Entry g φ a) (eq : a ↔ b) (hb : a → Boundary g.zone φ ψ) :
    (e.replace eq hb).tag = e.tag := by cases e <;> rfl

end ATSP.Runtime.Retain
