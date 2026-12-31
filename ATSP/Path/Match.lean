/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.BoundaryOrder
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Matched labels on consecutive component boundaries -/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {v w : V} {hx : PathFeasible s t x}

def Match (a : Exits hx v) (b : Entrances hx w) : Prop :=
  (a.val.2 = none ∧ b.val.2 = none ∧ a.val.1.val = t ∧ b.val.1.val = s) ∨
    (a.val.2 = some b.val.1.val ∧ b.val.2 = some a.val.1.val)

theorem Match.unique {a : Exits hx v} {b b' : Entrances hx w}
    (h : Match a b) (h' : Match a b') : b = b' := by
  apply Subtype.ext
  rcases h with ⟨ha,hb,_,h₁⟩|⟨ha,hb⟩ <;> rcases h' with ⟨ha',hb',_,h₂⟩|⟨ha',hb'⟩
  · exact Prod.ext (Subtype.ext (h₁.trans h₂.symm)) (hb.trans hb'.symm)
  · exact (Option.not_mem_none _ (ha.symm.trans ha')).elim
  · exact (Option.not_mem_none _ (ha'.symm.trans ha)).elim
  · exact Prod.ext (Subtype.ext (Option.some.inj (ha.symm.trans ha'))) (hb.trans hb'.symm)

theorem Match.inj {a a' : Exits hx v} {b : Entrances hx w}
    (h : Match a b) (h' : Match a' b) : a = a' := by
  apply Subtype.ext
  rcases h with ⟨ha,hb,h₁,_⟩|⟨ha,hb⟩ <;> rcases h' with ⟨ha',hb',h₂,_⟩|⟨ha',hb'⟩
  · exact Prod.ext (Subtype.ext (h₁.trans h₂.symm)) (ha.trans ha'.symm)
  · exact (Option.not_mem_none _ (hb.symm.trans hb')).elim
  · exact (Option.not_mem_none _ (hb'.symm.trans hb)).elim
  · exact Prod.ext (Subtype.ext (Option.some.inj (hb.symm.trans hb'))) (ha.trans ha'.symm)

theorem Match.mass {a : Exits hx v} {b : Entrances hx w} (h : Match a b) :
    (exitPorts hx v).trim.mass a = (entryPorts hx w).trim.mass b := by
  obtain ⟨⟨i,p⟩,hi⟩ := a
  obtain ⟨⟨j,q⟩,hj⟩ := b
  simp only [Match] at h
  rcases h with ⟨rfl,rfl,ht,hs⟩|⟨rfl,rfl⟩
  · change (if i.val = t then (1:ℚ) else 0) = (if j.val = s then 1 else 0)
    rw [ite_eq_left ht,ite_eq_left hs]
  · change 0 < (if j.val ∈ component x v then 0 else x (i.val,j.val)) at hi
    change 0 < (if i.val ∈ component x w then 0 else x (i.val,j.val)) at hj
    change (if j.val ∈ component x v then 0 else x (i.val,j.val)) =
      (if i.val ∈ component x w then 0 else x (i.val,j.val))
    split at hi
    · exact (lt_irrefl _ hi).elim
    · next hn =>
      split at hj
      · exact (lt_irrefl _ hj).elim
      · next hm => rw [ite_eq_right hn,ite_eq_right hm]

theorem Step.match_forward (hx : PathFeasible s t x) (h : Step x s t v w) (a : Exits hx v) :
    ∃ b : Entrances hx w, Match a b := by
  rcases exit_cases hx v a with ⟨ht,ha⟩|⟨j,ha,hj,he⟩
  · have hs := (h.ends hx).mp (ht ▸ a.val.1.property)
    let p : Labels (component x w) := (⟨s,hs⟩,none)
    have hp : 0 < (entryPorts hx w).mass p := by
      change 0 < (if s = s then (1:ℚ) else 0)
      simp
    exact ⟨⟨p,hp⟩,Or.inl ⟨ha,rfl,ht,rfl⟩⟩
  · obtain ⟨hw,hn⟩ := h.right hx a.val.1.property hj he
    let p : Labels (component x w) := (⟨j,hw⟩,some a.val.1.val)
    have hp : 0 < (entryPorts hx w).mass p := by
      change 0 < (if a.val.1.val ∈ component x w then 0 else x (a.val.1.val,j))
      rwa [ite_eq_right hn]
    exact ⟨⟨p,hp⟩,Or.inr ⟨ha,rfl⟩⟩

theorem Step.match_backward (hx : PathFeasible s t x) (hr : Representatives x R)
    (v w : R) (h : Step x s t v.val w.val) (b : Entrances hx w.val) :
    ∃ a : Exits hx v.val, Match a b := by
  rcases entrance_cases hx w.val b with ⟨hs,hb⟩|⟨i,hb,hi,he⟩
  · have ht := (h.ends hx).mpr (hs ▸ b.val.1.property)
    let p : Labels (component x v.val) := (⟨t,ht⟩,none)
    have hp : 0 < (exitPorts hx v.val).mass p := by
      change 0 < (if t = t then (1:ℚ) else 0)
      simp
    exact ⟨⟨p,hp⟩,Or.inl ⟨rfl,hb,rfl,hs⟩⟩
  · obtain ⟨hv,hn⟩ := h.left hx hr v w hi b.val.1.property he
    let p : Labels (component x v.val) := (⟨i,hv⟩,some b.val.1.val)
    have hp : 0 < (exitPorts hx v.val).mass p := by
      change 0 < (if b.val.1.val ∈ component x v.val then 0 else x (i,b.val.1.val))
      rwa [ite_eq_right hn]
    exact ⟨⟨p,hp⟩,Or.inr ⟨rfl,hb⟩⟩

theorem Step.pairing (hx : PathFeasible s t x) (hr : Representatives x R)
    (v w : R) (h : Step x s t v.val w.val) :
    ∃ f : Exits hx v.val ≃ Entrances hx w.val, ∀ a, Match a (f a) := by
  choose f hf using h.match_forward hx
  have inj : Function.Injective f := by
    intro a b hab
    exact (hf a).inj (hab.symm ▸ hf b)
  have sur : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := h.match_backward hx hr v w b
    exact ⟨a,(hf a).unique ha⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

end ATSP.Path
