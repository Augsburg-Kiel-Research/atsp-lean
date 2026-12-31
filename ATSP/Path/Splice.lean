/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ReturnBill
public import ATSP.Path.ReturnWalks
public import ATSP.Path.Conditional
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Splicing the regional network and the component returns

A regional network leaves the actual crossing labels exposed as pairs
of stations. Only conservation away from these stations is needed in
the integral connectivity proof. The return network closes all stations.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable (C : Chain hx R) (P : ReturnPlan hx R) (T : Table x Y) (d : Metrics x) {σ : ℚ}

structure Part (U E : Type*) where
  edge : E → U × U
  mass : E → ℚ
  cost : E → ℚ
  fixed : E → Bool
  nn : ∀ i, 0 ≤ mass i
  unit : ∀ i, fixed i → mass i = 1

variable {U E : Type*} [Fintype E]

namespace Part

def Bounds (A : Part U E) (z : E → ℚ) : Prop :=
  (∀ i, ∃ k : ℕ, z i = k) ∧ (∀ i, A.fixed i → z i = 1) ∧
  (∀ i, z i ≠ 0 → 0 < A.mass i) ∧ (∀ i, A.mass i ≤ 1 → z i ≤ 1)

def low (A : Part U E) (e : E) : ℤ := if A.fixed e then 1 else 0
def high (A : Part U E) (e : E) : ℤ := ⌈A.mass e⌉

omit [Fintype E] in
theorem range (A : Part U E) (e : E) :
    (A.low e : ℚ) ≤ A.mass e ∧ A.mass e ≤ (A.high e : ℚ) := by
  refine ⟨?_,Int.le_ceil _⟩
  by_cases h : A.fixed e
  · simp [low,h,A.unit e h]
  · simp [low,h,A.nn e]

omit [Fintype E] in
theorem bounds_of (A : Part U E) (z : E → ℚ)
    (hi : ∀ i, ∃ k : ℕ, z i = k)
    (hb : ∀ i, (A.low i : ℚ) ≤ z i ∧ z i ≤ (A.high i : ℚ)) :
    A.Bounds z := by
  refine ⟨hi,fun i h => ?_,fun i h => ?_,fun i h => ?_⟩
  · have hh := hb i
    simp only [low,high,h,ite_true,Int.cast_one,A.unit i h,Int.ceil_one] at hh
    exact le_antisymm hh.2 hh.1
  · rcases (A.nn i).eq_or_lt with h0|hp
    · have hh := (hb i).2
      simp only [high,← h0,Int.ceil_zero,Int.cast_zero] at hh
      obtain ⟨k,hk⟩ := hi i
      exact (h (le_antisymm hh (hk.symm ▸ Nat.cast_nonneg k))).elim
    · exact hp
  · have hh : ⌈A.mass i⌉ ≤ 1 := Int.ceil_le.mpr (by simpa)
    exact (hb i).2.trans (by unfold high; exact_mod_cast hh)

end Part

structure RegionGraph (U E : Type*) [Fintype E] (hx : PathFeasible s t x) (σ : ℚ)
    extends Part U E where
  station : Station V → U
  flux : ∀ p : U → ℚ, net edge mass p =
    -(σ * ∑ e, weighted x s t (fun a => p (station (a,false)) - p (station (a,true))) e)

namespace RegionGraph
variable (G : RegionGraph U E hx σ)

def Free (G : RegionGraph U E hx σ) (z : E → ℚ) : Prop :=
  G.Bounds z ∧ ∀ p : U → ℚ, (∀ a, p (G.station a) = 0) → net G.edge z p = 0

def Outside (G : RegionGraph U E hx σ) (P : ReturnPlan hx R) (Y : Shore {s,t} → ℚ) : Prop :=
  ∀ z, G.Free z → ∃ (site : U → V) (path : E → List V) (bill : E → ℚ),
    (∑ e, bill e * z e) = ∑ e, G.cost e * z e ∧
    (∀ a, site (G.station a) = locate t a) ∧
    (∀ e, z e ≠ 0 → SupportWalk x (site (G.edge e).1) (site (G.edge e).2) (path e) ∧
      Network.charge (toll Y) (site (G.edge e).1) (path e) ≤ bill e) ∧
    ∀ S : Finset V, (∀ e, z e ≠ 0 → ∀ u ∈ site (G.edge e).1 :: path e,
      site (G.edge e).1 ∈ S ↔ u ∈ S) → (∀ v, Attachment.Uniform S (P.middle v).visits) →
      ∀ v, Attachment.Expansion S (component x v.val) (P.middle v).visits

def bring (G : RegionGraph U E hx σ) : Place R → U ⊕ R × Bool :=
  Sum.elim (Sum.inl ∘ G.station) Sum.inr

def splice (hr : Representatives x R) (hl : 2 ≤ σ) :
    Circuit (U ⊕ R × Bool) (E ⊕ Ticket C) where
  edge := Sum.elim (fun i => Prod.map Sum.inl Sum.inl (G.edge i))
    (fun j => Prod.map G.bring G.bring (ticket C j))
  low := Sum.elim G.low (fun e => if force C e then 1 else 0)
  high := Sum.elim G.high (fun e => ⌈amount C P σ e⌉)
  toll := Sum.elim G.cost (receipt C P T d)
  mass := Sum.elim G.mass (amount C P σ)
  range := by
    rintro (e|e)
    · exact G.range e
    · refine ⟨?_,Int.le_ceil _⟩
      simp only [Sum.elim_inr]
      split
      · next h => simp [amount_one C P σ e h]
      · simpa only [Int.cast_zero] using amount_nn C P hl e
  low_nn := by
    rintro (e|e) <;> simp only [Sum.elim_inl,Sum.elim_inr,Part.low] <;> split <;> decide
  balanced := by
    intro w
    rw [net,Fintype.sum_sum_type]
    change net G.edge G.mass (w ∘ Sum.inl) + net (ticket C) (amount C P σ) (w ∘ G.bring) = 0
    rw [G.flux,balance C P hr]
    exact neg_add_cancel _


variable {C P T d G} {hr : Representatives x R} {hl : 2 ≤ σ}
variable {z : E ⊕ Ticket C → ℚ}

theorem free (h : (G.splice C P T d hr hl).Rounding z) :
    G.Free (z ∘ Sum.inl) := by
  refine ⟨G.toPart.bounds_of _ (fun i => h.integral (.inl i))
    (fun i => h.range (.inl i)),fun p hp => ?_⟩
  let w : U ⊕ R × Bool → ℚ := Sum.elim p (fun _ => 0)
  have he (a : Place R) : w (G.bring a) = 0 := by
    cases a with
    | inl a => exact hp a
    | inr _ => rfl
  have hh := h.conserved w
  rw [net,Fintype.sum_sum_type] at hh
  have hz (e : Ticket C) :
      z (.inr e) * (w (G.bring (ticket C e).1) - w (G.bring (ticket C e).2)) = 0 := by
    rw [he,he,sub_self,mul_zero]
  change net G.edge (z ∘ Sum.inl) p + (∑ e : Ticket C,
    z (.inr e) * (w (G.bring (ticket C e).1) - w (G.bring (ticket C e).2))) = 0 at hh
  simpa only [hz,sum_const_zero,add_zero] using hh

theorem forced (h : (G.splice C P T d hr hl).Rounding z) (e : Ticket C)
    (hf : force C e) : z (.inr e) = 1 := by
  have hh : ((if force C e then 1 else 0 : ℤ) : ℚ) ≤ z (.inr e) ∧
      z (.inr e) ≤ (⌈amount C P σ e⌉ : ℤ) := h.range (.inr e)
  simp only [hf,ite_true,Int.cast_one,amount_one C P σ e hf,Int.ceil_one] at hh
  exact le_antisymm hh.2 hh.1

open scoped Classical
theorem decoder [DecidableEq E] (good : G.Outside P Y) (hd : Internal Y d)
    (hy : ∀ A, 0 ≤ Y A) (h : (G.splice C P T d hr hl).Rounding z) :
    Nonempty (Drawing (G.splice C P T d hr hl) x Y (fun v => (P.middle v).visits) z) := by
  obtain ⟨s₀,p,bill,hbill,hsite,hp,hconn⟩ := good _ (free h)
  let site : U ⊕ R × Bool → V := Sum.elim s₀ (fun a => address P (.inr a))
  have hs (a : Place R) : site (G.bring a) = address P a := by
    cases a with
    | inl a => exact hsite a
    | inr _ => rfl
  obtain ⟨r,hclose⟩ := closing_label hx hr
  let b : Ticket C := .inl (some r)
  have hb : force C b := decide_eq_true hclose
  have dec (e : Ticket C) : ∃ l, e ≠ b →
      SupportWalk x (site (G.bring (ticket C e).1)) (site (G.bring (ticket C e).2)) l ∧
      Network.charge (toll Y) (site (G.bring (ticket C e).1)) l ≤ receipt C P T d e ∧
      demand C P e ⊆ (site (G.bring (ticket C e).1) :: l).toFinset := by
    rw [hs,hs]
    by_cases he : e = b
    · exact ⟨[],fun hn => (hn he).elim⟩
    obtain ⟨l,h⟩ := realize C P T d hr hd hy r hclose e he
    exact ⟨l,fun _ => h⟩
  choose q hq using dec
  let N := G.splice C P T d hr hl
  let legs := Sum.elim p q
  let rate := Sum.elim bill (receipt C P T d)
  have heq : ∑ i, rate i * z i = N.bill z := by
    conv_lhs => rw [Fintype.sum_sum_type]
    conv_rhs => rw [Circuit.bill,Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hbill rfl
  have each (e) (hn : e ≠ .inr b) (hu : z e ≠ 0) :
      SupportWalk x (site (N.edge e).1) (site (N.edge e).2) (legs e) ∧
        Network.charge (toll Y) (site (N.edge e).1) (legs e) ≤ rate e := by
    cases e with
    | inl i => exact hp i hu
    | inr i =>
      have hh := hq i (fun hi => hn (congrArg Sum.inr hi))
      exact ⟨hh.1,hh.2.1⟩
  obtain ⟨ht,hs'⟩ := closing_address C P r hclose
  refine ⟨.inr b,site,legs,forced h b hb,(hs _).trans ht,(hs _).trans hs',
    fun e hn hu => (each e hn hu).1,?_,?_⟩
  · rw [← heq]
    refine sum_le_sum fun e _ => ?_
    unfold omitClosing
    split
    · next he =>
      subst e
      have hz : rate (.inr b) = 0 := by
        change tollAt Y (dep (some r)) = _
        rw [last_dep r hclose]
        rfl
      rw [mul_zero,hz,zero_mul]
    · next hn =>
      by_cases hu : z e = 0
      · rw [hu,mul_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (each e hn hu).2 (h.nn _)
  · intro S closed
    have seed (v : R) : Attachment.Uniform S (P.middle v).visits := by
      let g : Ticket C := .inr (.inr (.inr (.inl v)))
      have hg := closed (.inr g) (by simp [g]) ((forced h g rfl).trans_ne one_ne_zero)
      have hd : (P.middle v).visits ⊆ (site (G.bring (ticket C g).1) :: q g).toFinset :=
        (hq g (by simp [g,b])).2.2
      intro i hi j hj
      exact (hg _ (List.mem_toFinset.mp (hd hj))).mp ∘ (hg _ (List.mem_toFinset.mp (hd hi))).mpr
    exact fun v => ⟨seed v,hconn S (fun e he => closed (.inl e) (by simp) he) seed v⟩

end RegionGraph
end ATSP.Path.Rooted
