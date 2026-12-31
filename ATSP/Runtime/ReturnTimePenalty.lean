/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTags

/-! # Computing the zero-one penalties for both source slots -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices.Compact Finset

def arc (n : ℕ) (l : List ℚ) (L : Tags) (a b : Key) :=
  L.any fun i => L.any fun j =>
    decide (0 < val n l i.1 j.1 ∧ i.2 = a ∧ j.2 = b)

def depart (a : Key) (i : Slot) := if i.1 = none then i.2 else a

def penalty (n : ℕ) (l : List ℚ) (L : Tags) (a b : Key) (i j : Slot) : ℚ :=
  if (i.1 = none ∧ i = j) ∨
    (arc n l L (depart a i) (depart b j) = true ∧
      (j.1 = none → j.2 ≠ a ∧ j.2 ≠ b)) then 0 else 1

variable {m : ℕ} (x : Amount (Fin m)) (s t : Fin m) (p : Point (Fin m))

theorem arc_iff (a b : Block (Fin m)) :
    arc m (Flat.vector x) (tags s t p) (key a) (key b) = true ↔
      PathPack.Adj x (PathPack.tag s t p) a b := by
  simp only [arc,List.any_eq_true,decide_eq_true_eq,tags_iff]
  constructor
  · rintro ⟨_,⟨i,u,rfl⟩,_,⟨j,v,rfl⟩,h,r,q⟩
    rw [val_vector] at h
    exact ⟨i,j,u,v,h,key_inj r,key_inj q⟩
  · rintro ⟨i,j,u,v,h,r,q⟩
    exact ⟨_,⟨i,u,rfl⟩,_,⟨j,v,rfl⟩,by rw [val_vector]; exact h,
      congrArg key r,congrArg key q⟩

abbrev Nodes (s t : Fin m) (p : Point (Fin m)) := Twins.Node (PathPack.vertices s t p)

def charge (i j : Nodes s t p) :=
  Match.penalty (Twins.Allowed (PathPack.link x s t p)
    (PathPack.label s t p s) (PathPack.label s t p t)) i j

theorem penalty_eq (i j : Nodes s t p) :
    penalty m (Flat.vector x) (tags s t p) (key (PathPack.tag s t p s true))
      (key (PathPack.tag s t p t true)) (slot i) (slot j) = charge x s t p i j := by
  let a := PathPack.label s t p s
  let b := PathPack.label s t p t
  change penalty _ _ _ (key a.val) (key b.val) _ _ =
    Match.penalty (Twins.Allowed (PathPack.link x s t p) a b) i j
  cases i <;> cases j <;>
    simp [penalty,slot,depart,arc_iff,Match.penalty,Twins.Allowed,Twins.start,Twins.stop,
      PathPack.link,key_inj.eq_iff]
  simp only [eq_comm]

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {l : Ω → List ℚ} {L : Ω → Tags} {a b : Ω → Key} {i j : Ω → Slot}

theorem assignmentArc_time (hn : Runs e n) (hl : Runs e l) (hL : Runs e L)
    (ha : Runs e a) (hb : Runs e b) :
    Runs e (fun x => arc (n x) (l x) (L x) (a x) (b x)) := by
  refine hL.records.any (fun x i => (L x).any fun j =>
    decide (0 < val (n x) (l x) i.1 j.1 ∧ i.2 = a x ∧ j.2 = b x)) ?_
  have hi := Runs.slot (u := L) (e := e)
  have more : Runs (read L e (fun _ q => q)) (fun v => L v.w) := hL.capture
  refine more.records.any (fun v j =>
    decide (0 < val (n v.w) (l v.w) v.item.1 j.1 ∧ v.item.2 = a v.w ∧ j.2 = b v.w)) ?_
  exact ((Runs.const 0).lt (val_time hn.capture.capture hl.capture.capture hi.fst.capture
    Runs.slot.fst)).conj ((hi.snd.capture.equal ha.capture.capture).conj
      (Runs.slot.snd.equal hb.capture.capture))

theorem depart_time (ha : Runs e a) (hi : Runs e i) :
    Runs e (fun x => depart (a x) (i x)) :=
  (hi.fst.equal (.const none)).branch hi.snd ha

theorem penalty_time (hn : Runs e n) (hl : Runs e l) (hL : Runs e L)
    (ha : Runs e a) (hb : Runs e b) (hi : Runs e i) (hj : Runs e j) :
    Runs e (fun x => penalty (n x) (l x) (L x) (a x) (b x) (i x) (j x)) := by
  have main := (assignmentArc_time hn hl hL (depart_time ha hi) (depart_time hb hj)).test
  have side := (hj.fst.equal (.const none)).imp
    ((hj.snd.equal ha).compl.conj (hj.snd.equal hb).compl)
  exact (((hi.fst.equal (.const none)).conj (hi.equal hj)).disj
    (main.conj side)).branch (.const 0) (.const 1)

end ATSP.Runtime.ReturnTime
