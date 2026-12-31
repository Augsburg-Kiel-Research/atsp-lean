/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ScaledRoute
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extracting the scaled observation from the rounded open graph -/

set_option synthInstance.maxSize 1024

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion ATSP.Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

variable {σ τ : ℚ}

namespace Adjusted
open Network.Stages
open scoped Classical
variable {B : Adjusted P Y σ τ} {z : B.Z}

theorem intact (B : Adjusted P Y σ τ) (e : B.E) (i : Fin B.n)
    (hu : e.1.1.1 ∈ B.F.W i) (hv : e.1.1.2 ∈ B.F.W i) : ¬B.clip.cut e := by
  intro hc
  have hr := ((B.cut _).mp hc).2
  have h (o : Bool) (a : Arc V) (w : V) (hu : a.1 ∈ embed (component x w))
      (hv : a.2 ∈ embed (component x w)) : ¬ outer x (orient o a) := by
    rcases a with ⟨_|u,_|v⟩
    · exact (none_out hu).elim
    · exact (none_out hu).elim
    · exact (none_out hv).elim
    have hu' := some_mem.mp hu
    have hv' := some_mem.mp hv
    cases o with
    | false =>
      change ¬ v ∉ component x u
      rw [component_eq hu']; exact not_not.mpr hv'
    | true =>
      change ¬ u ∉ component x v
      rw [component_eq hv']; exact not_not.mpr hu'
  exact h B.o e.1.1 _ (B.inside i hu) (B.inside i hv) hr

namespace Placement
variable (D : Placement B z)
variable {S : Finset V}

structure Color (D : Placement B z) (S : Finset V) : Prop where
  wire : ∀ i, Clip.left z i ≠ 0 → ¬ B.clip.cut i →
    ((B.line.left B.center i).getD t ∈ S ↔ (B.line.right B.center i).getD t ∈ S)
  gate : ∀ g, Clip.gateFlow z g ≠ 0 →
    ∃ l, Route (directed B.o hx) (B.f g.1).zone (D.a g) (D.b g) l ∧
      D.requested g l ∧
      ∀ k ∈ D.a g :: l, (D.a g).getD t ∈ S ↔ k.getD t ∈ S

theorem color (D : Placement B z) :
    ∃ path : Joint B.E B.G → List V, (∀ e, z e ≠ 0 → D.length e (path e)) ∧
    ∀ S : Finset V, (∀ e, z e ≠ 0 → ∀ u ∈ D.site (B.graph.edge e).1 :: path e,
      D.site (B.graph.edge e).1 ∈ S ↔ u ∈ S) → D.Color S := by
  have h₁ (i : B.E) : ∃ m, Clip.left z i ≠ 0 → D.length (.inl i) m := by
    by_cases h : Clip.left z i = 0
    · exact ⟨[],fun hn => (hn h).elim⟩
    obtain ⟨m,hm⟩ := D.physical i h
    exact ⟨m,fun _ => hm⟩
  have h₂ (g : B.G) : ∃ m, Clip.gateFlow z g ≠ 0 →
      D.length (.inr (.inr g)) m ∧
      ∃ l, Route (directed B.o hx) (B.f g.1).zone (D.a g) (D.b g) l ∧
        D.requested g l ∧
        ∀ k ∈ D.a g :: l, k.getD t ∈ D.site (B.graph.edge (.inr (.inr g))).1 :: m := by
    by_cases h : Clip.gateFlow z g = 0
    · exact ⟨[],fun hn => (hn h).elim⟩
    obtain ⟨m,hm⟩ := D.gate g h
    exact ⟨m,fun _ => hm⟩
  choose p hp using h₁
  choose q hq using h₂
  let path : Joint B.E B.G → List V := Sum.elim p (Sum.elim (fun _ => []) q)
  refine ⟨path,?_,fun S hs => ⟨?_,?_⟩⟩
  · rintro (e|e|g) h
    · exact hp e h
    · exact D.vertical _ (D.post _ h) rfl
    · exact (hq g h).1
  · intro i hi hu
    have hc := hs (.inl i) hi _ (Cover.Interval.last_mem (hp i hi).1)
    have hg := D.geometry (.inl i)
    obtain ⟨h₁,h₂⟩ := D.wire i hi
    rw [h₁,h₂,ite_eq_right hu] at hg
    rw [(Prod.mk.inj hg).1,(Prod.mk.inj hg).2] at hc
    have cmp (o : Bool) (a b : V) : ((orient o (a,b)).1 ∈ S ↔ (orient o (a,b)).2 ∈ S) →
        (a ∈ S ↔ b ∈ S) := by cases o; exact id; exact Iff.symm
    exact cmp B.o _ _ hc
  · intro g hg
    obtain ⟨l,hl,hd,hv⟩ := (hq g hg).2
    exact ⟨l,hl,hd,fun k hk =>
      (hs _ hg _ (hv _ List.mem_cons_self)).symm.trans (hs _ hg _ (hv k hk))⟩

namespace Color
variable {D} (hc : D.Color S)

include hc in
theorem marked_wire (hr : Representatives x R) (a : B.A)
    (h : B.clip.right z (a,Network.Stages.input 0) ≠ 0)
    (i : Fin B.n) (hu : a.1.1 ∈ B.F.W i) (hv : a.1.2 ∈ B.F.W i) :
    a.1.1 ∈ marks P S ↔ a.1.2 ∈ marks P S := by
  have he := B.intact (a,Network.Stages.input 0) i hu hv
  have hp := hc.wire _ ((same _ he).trans_ne h) he
  have eq : Network.Stages.input (0 : Fin (B.n+1)) = B.center := by ext; simp [Network.Stages.input,center,Layout.center]
  simp only [eq,Line.left,Line.right,le_refl,lt_self_iff_false,ite_false,ite_true] at hp
  exact transfer_marks hr P (B.owner i) (B.inside _ hu) (B.inside _ hv) hp

def observation (hr : Representatives x R) (hc : D.Color S) : Observation B.F B.D (marks P S) where
  l := Clip.left z
  r := B.clip.right z
  nonneg e := by
    obtain ⟨j,hj⟩ := Clip.left_int D.free e
    obtain ⟨k,hk⟩ := Clip.right_int D.free e
    exact ⟨(Nat.cast_nonneg j).trans_eq hj.symm,(Nat.cast_nonneg k).trans_eq hk.symm⟩
  agree := by
    intro e h
    apply same
    rcases h with hn|⟨i,hu,hv⟩
    · exact fun h => hn (((B.cut e).mp h).1)
    · exact B.intact e i hu hv
  valid e h := h.elim (fun h => Clip.left_pos D.free h) (fun h => Clip.right_pos D.free h)
  bal := Clip.free_bal D.free
  color := hc.marked_wire hr
  host := Adjusted.host (B := B) z
  used g := Clip.gateFlow z g ≠ 0
  required i := (D.required i).trans_ne one_ne_zero
  carries := D.carries
  allowed i := by unfold Adjusted.host Tariff.host; split <;> simp
  incoming g hg := (D.witness g hg).1
  outgoing g hg := (D.witness g hg).2
  entered := Clip.entered D.free
  departed := Clip.departed D.free
  joined := by
    intro g i j hi hj hi' hj'
    have h₁ : D.a g = B.D.right i := D.input i g hi hi'
    have h₂ : D.b g = B.D.left j := D.output j g hj hj'
    rw [← h₁,← h₂]
    obtain ⟨l,hl,hd,hk⟩ := hc.gate g (Clip.entered D.free _ _ hi hi')
    have hu (k) (hv : k ∈ D.a g :: l) : D.a g ∈ marks P S ↔ k ∈ marks P S :=
      transfer_marks hr P (B.owner g.1) (B.located g.1 hl.start)
        (B.located g.1 (hl.stays k hv)) (hk k hv)
    exact ⟨l,hl,hd,hu⟩

end Color
end Placement

open Attachment

def Connected (B : Adjusted P Y σ τ) :=
  ∀ M, Observation B.F B.D M → Uniform M (seed P) → Uniform M univ

theorem outside (hr : Representatives x R) (h : B.Connected) :
    B.graph.Outside P Y := by
  intro z hz
  obtain ⟨D⟩ := placement (B := B) hz
  obtain ⟨p,hp,hc⟩ := D.color
  refine ⟨D.site,p,D.rate,D.bill,fun _ => rfl,hp,fun S conf hu v => ?_⟩
  have hm := h _ ((hc S conf).observation hr) (uniform_seed hr hu)
  exact component_expansion (uniform_component hr hm v)
    ⟨_,List.mem_toFinset.mpr List.mem_cons_self⟩ (visits_inside _)

theorem priced (hr : Representatives x R) (h : B.Connected) :
    Priced P Y σ B.total :=
  ⟨_,_,inferInstance,inferInstance,B.graph,outside hr h,B.price_graph.le⟩

end Adjusted
end ATSP.Path.Rooted
