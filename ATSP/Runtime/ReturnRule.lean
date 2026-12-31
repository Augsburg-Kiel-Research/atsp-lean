/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnAction
public import ATSP.Runtime.ReturnBaseline
public import ATSP.Runtime.RetainWalk
public import ATSP.Path.Regular

/-! # The common schedule for both orientations of the short path test -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Local Prices Deletion Rank

variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ ψ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {vs : List V} {shores : List (Finset V)} {edge : V → V → ℚ}
    {g : Node x Y} {a b : Prop} {solver : Optimize.Solver}

inductive Saved (g : Node x Y) (φ : Amount V) (clear : Prop) where
  | regular (ho : Short.Routine g φ clear)
  | forward (hc : clear) (d : Short.Action x φ Y g.prior g.zone)
      (hi : g.i = d.H.start.val) (hj : g.j = d.H.stop.val) (hl : g.l = d.H.trail)
  | backward (hc : clear) (d : Short.Action (rev x) (rev (x-φ)) Y g.prior g.zone)
      (hi : g.i = d.H.stop.val) (hj : g.j = d.H.start.val)
      (hl : g.i :: g.l = (d.H.start.val :: d.H.trail).reverse)

def Saved.replace (e : Saved g φ a) (eq : a ↔ b) (hb : a → Boundary g.zone φ ψ) :
    Saved g ψ b :=
  match e with
  | .regular ho => .regular ⟨ho.1,fun ok =>
      let hc := eq.mpr ok
      ⟨fun z => (ho.2 hc).1 ((Short.needs_iff (hb hc)).mpr z),
        fun z => (ho.2 hc).2 ((Short.needs_iff ((hb hc).opposed x)).mpr z)⟩⟩
  | .forward hc d hi hj hl => .forward (eq.mp hc) (d.replace (hb hc)) hi hj hl
  | .backward hc d hi hj hl =>
      .backward (eq.mp hc) (d.replace ((hb hc).opposed x)) hi hj hl

def large (vs : List V) (x φ : Amount V) (T : Finset V) (edge : V → V → ℚ) : Bool :=
  decide (0 < Paths.level vs x T edge ∧ 27/100 < incoming φ T ∧ outgoing φ T < 1/2)

theorem large_iff (full : ∀ i, i ∈ vs) (he : edge = toll Y)
    (hn : ∀ R, 0 ≤ Y R) (ht : Block x Y S T) :
    large vs x φ T edge = true ↔ Short.Needs x φ Y T := by
  rw [large,he,decide_eq_true_eq,Paths.level_spec full hn ht,Short.Needs]

variable [BoxLP.Order V]

def fromBlock (full : ∀ i, i ∈ vs) (ha : Reach.Active shores.toFinset Y)
    (he : edge = toll Y) (ok : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (ht : Block x Y S T)
    (proper : T ≠ univ) (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (cmp : incoming φ T ≤ outgoing φ T) (need : Short.Needs x φ Y T) :
    Short.Action x φ Y S T := by
  have present : (Paths.farthest vs x T edge).isSome := by
    obtain ⟨_,_,eq,_⟩ := Paths.diameter_spec full h.nonneg ht
    rw [he,eq]
    rfl
  let pair := (Paths.farthest vs x T edge).get present
  let L := Paths.level vs x T edge
  have endpoints : pair.1 ∈ T ∧ pair.2 ∈ T ∧ Diameter x Y T pair.1 pair.2 L := by
    have hh : Paths.farthest vs x T edge = some pair := (Option.some_get present).symm
    obtain ⟨i,j,eq,hi,hj,hd⟩ := Paths.diameter_spec full h.nonneg ht
    rw [he,eq] at hh
    rw [← Option.some.inj hh]
    refine ⟨hi,hj,?_⟩
    rw [show L = Paths.dist vs x T (toll Y) (i,j) by unfold L; rw [Paths.level,he,eq]]
    exact hd
  have hl : 0 < L := by
    unfold L
    rw [he]
    exact (Paths.level_spec full h.nonneg ht).mpr need.1
  let m := model full he ht h hx proper endpoints.1 endpoints.2.1 endpoints.2.2 hl
    hn hle need.2.1 cmp need.2.2
  exact action m full ha ok hl need.2.1 cmp need.2.2

def shortRule (full : ∀ i, i ∈ vs) (ha : Reach.Active shores.toFinset Y)
    (he : edge = toll Y) (ok : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (r : V) :
    Schedule.Rule (Saved (x := x) (Y := Y)) := by
  intro S T ht proper _ φ sp sub b
  have fwd := large_iff (φ := φ) full he h.nonneg ht
  by_cases hf : b = true ∧ large vs x φ T edge = true
  · let d := fromBlock full ha he ok h hx ht proper sp.nonneg sp.le
      (sp.input_le_exit sub) (fwd.mp hf.2)
    exact ⟨Decision.walk d.H,d.H.path,.forward hf.1 d rfl rfl rfl⟩
  have back := large_iff (φ := rev (x-φ)) full he h.nonneg (reverse_block ht)
  by_cases hb : b = true ∧ large vs (rev x) (rev (x-φ)) T edge = true
  · have sr := sp.reversed hx
    let d := fromBlock full ha he ok (reverse_system h hx) (rev_feasible hx)
      (reverse_block ht) proper sr.nonneg sr.le (sr.input_le_exit sub) (back.mp hb.2)
    have hw := Retain.backward_route d.H Y S
    exact ⟨Retain.reverseWalk d.H,hw.1,.backward hb.1 d rfl rfl hw.2⟩
  let spec := baseline_spec full ha he ht h r
  exact ⟨baseline vs x edge shores S T r,spec.choose,.regular ⟨spec.choose_spec,fun hc =>
    ⟨fun z => hf ⟨hc,fwd.mpr z⟩,fun z => hb ⟨hc,back.mpr z⟩⟩⟩⟩

end ATSP.Runtime.Return
