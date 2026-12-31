/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnLeg
public import ATSP.Path.Splice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Decoding a spliced path circulation

The regional decoder supplies only the actual source and list of
destinations of each regional label. Positions of unused gates, internal
billing transfers and connectivity certificates need not be computed.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Path.Rooted Prices Network

variable {V U E : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
    {vs : List V} {edge : V → V → ℚ} {σ : ℚ}
    {C : Chain hx R} {P : ReturnPlan hx R} {T : Path.Table x Y} {d : Metrics x}

/-- A record stores the initial vertex and all subsequent destinations. -/
abbrev Record (V : Type*) := V × List V

/-- Semantic obligations on the regional part of the computed records.
The auxiliary site and bill occur only in this proposition. -/
def Regional [Fintype E] (G : RegionGraph U E hx σ) (P : ReturnPlan hx R)
    (Y : Shore {s,t} → ℚ) (z : E → ℚ) (p : E → Record V) : Prop :=
  ∃ (site : U → V) (bill : E → ℚ),
    (∑ e, bill e * z e) = ∑ e, G.cost e * z e ∧
    (∀ a, site (G.station a) = locate t a) ∧
    (∀ e, z e ≠ 0 → (p e).1 = site (G.edge e).1 ∧
      SupportWalk x (site (G.edge e).1) (site (G.edge e).2) (p e).2 ∧
      Network.charge (toll Y) (site (G.edge e).1) (p e).2 ≤ bill e) ∧
    ∀ S : Finset V, (∀ e, z e ≠ 0 → ∀ u ∈ site (G.edge e).1 :: (p e).2,
      site (G.edge e).1 ∈ S ↔ u ∈ S) → (∀ v, Attachment.Uniform S (P.middle v).visits) →
      ∀ v, Attachment.Expansion S (component x v.val) (P.middle v).visits

def read (C : Chain hx R) (P : ReturnPlan hx R) (vs : List V) (edge : V → V → ℚ)
    (p : E → Record V) : E ⊕ Ticket C → Record V :=
  Sum.elim p (fun e => ((endpoints C P e).1, leg C P vs edge e))

def closing (C : Chain hx R) (xs : List (Crossing hx R)) : E ⊕ Ticket C :=
  .inr (.inl (close xs))

def expand [DecidableEq E] (labels : List E) (r : E) (z : E → ℚ)
    (parts : E → Record V) : Amount V :=
  fun a => ∑ e ∈ labels.toFinset, omitClosing z r e * visits (parts e).1 (parts e).2 a

def decode [DecidableEq E] (C : Chain hx R) (P : ReturnPlan hx R)
    (vs : List V) (edge : V → V → ℚ) (xs : List (Crossing hx R))
    (labels : List (E ⊕ Ticket C)) (z : E ⊕ Ticket C → ℚ) (p : E → Record V) :=
  expand labels (closing C xs) z (read C P vs edge p)

variable [Fintype E] [DecidableEq E]

theorem expand_eq {labels : List E} (complete : ∀ i, i ∈ labels)
    {N : Circuit U E} {seed : R → Finset V} {z : E → ℚ}
    (D : Drawing N x Y seed z) {p : E → Record V}
    (hs : ∀ i, i ≠ D.r → z i ≠ 0 → (p i).1 = D.site (N.edge i).1)
    (hl : ∀ i, (p i).2 = D.leg i) :
    expand labels D.r z p = D.expanded := by
  have he : labels.toFinset = univ := eq_univ_of_forall (fun i => List.mem_toFinset.mpr (complete i))
  funext a
  rw [expand,he,Drawing.expanded,Circuit.result]
  refine sum_congr rfl fun i _ => ?_
  by_cases hz : omitClosing z D.r i = 0
  · rw [hz,zero_mul,zero_mul]
  obtain ⟨hne,hn⟩ := D.nonzero hz
  rw [hs i hne hn,hl]

variable {G : RegionGraph U E hx σ} {hr : Representatives x R} {hl : 2 ≤ σ}
    {z : E ⊕ Ticket C → ℚ} {p : E → Record V} {xs : List (Crossing hx R)}
    {labels : List (E ⊕ Ticket C)}

theorem decode_spec (full : ∀ i, i ∈ vs) (he : edge = toll Y)
    (crossings : ∀ a, a ∈ xs) (complete : ∀ i, i ∈ labels)
    (good : Regional G P Y (z ∘ Sum.inl) p)
    (hd : Internal Y d) (hy : ∀ A, 0 ≤ Y A) (h : (G.splice C P T d hr hl).Rounding z) :
    let y := decode C P vs edge xs labels z p
    Joined x y s t R (fun v => (P.middle v).visits) ∧
      price (toll Y) y ≤ (G.splice C P T d hr hl).bill z := by
  obtain ⟨s₀,bill,hbill,hsite,hp,hconn⟩ := good
  let site : U ⊕ R × Bool → V := Sum.elim s₀ (fun a => address P (.inr a))
  have hs (a : Place R) : site (G.bring a) = address P a := by
    cases a with
    | inl a => exact hsite a
    | inr _ => rfl
  obtain ⟨r,hfound,hclose⟩ := close_spec hr crossings
  let b : Ticket C := .inl (some r)
  have hb : force C b := decide_eq_true hclose
  let N := G.splice C P T d hr hl
  let recs := read C P vs edge p
  let legs (e) := (recs e).2
  let rate := Sum.elim bill (receipt C P T d)
  have heq : ∑ i, rate i * z i = N.bill z := by
    conv_lhs => rw [Fintype.sum_sum_type]
    conv_rhs => rw [Circuit.bill,Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hbill rfl
  have each (e) (hn : e ≠ .inr b) (hu : z e ≠ 0) :
      (recs e).1 = site (N.edge e).1 ∧
      SupportWalk x (site (N.edge e).1) (site (N.edge e).2) (legs e) ∧
        Network.charge (toll Y) (site (N.edge e).1) (legs e) ≤ rate e := by
    cases e with
    | inl i => exact hp i hu
    | inr i =>
      change (endpoints C P i).1 = site (G.bring (ticket C i).1) ∧
        SupportWalk x (site (G.bring (ticket C i).1)) (site (G.bring (ticket C i).2)) _ ∧
        Network.charge (toll Y) (site (G.bring (ticket C i).1)) _ ≤ _
      rw [hs,hs,endpoints_eq]
      have hh := leg_spec (C := C) (P := P) (T := T) full he hr hd hy hclose i
        (fun hi => hn (congrArg Sum.inr hi))
      exact ⟨rfl,hh.1,hh.2.1⟩
  obtain ⟨ht,hs'⟩ := closing_address C P r hclose
  have cost : (∑ e, Network.charge (toll Y) (site (N.edge e).1) (legs e) *
      omitClosing z (.inr b) e) ≤ N.bill z := by
    rw [← heq]
    refine sum_le_sum fun e _ => ?_
    unfold omitClosing
    split
    · next eq =>
      subst e
      have hz : rate (.inr b) = 0 := by
        change tollAt Y (dep (some r)) = _
        rw [last_dep r hclose]
        rfl
      rw [mul_zero,hz,zero_mul]
    · next hn =>
      by_cases hu : z e = 0
      · rw [hu,mul_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (each e hn hu).2.2 (h.nn _)
  let D : Drawing N x Y (fun v : R => (P.middle v).visits) z :=
    ⟨.inr b,site,legs,RegionGraph.forced h b hb,(hs _).trans ht,(hs _).trans hs',
      fun e hn hu => (each e hn hu).2.1,cost,by
        intro S closed
        have seed (v : R) : Attachment.Uniform S (P.middle v).visits := by
          let g : Ticket C := .inr (.inr (.inr (.inl v)))
          have hg := closed (.inr g) (by simp [g,b])
            ((RegionGraph.forced h g rfl).trans_ne one_ne_zero)
          have sub : (P.middle v).visits ⊆ (site (G.bring (ticket C g).1) :: legs (.inr g)).toFinset :=
            Subset.rfl
          intro i hi j hj
          exact (hg _ (List.mem_toFinset.mp (sub hj))).mp ∘ (hg _ (List.mem_toFinset.mp (sub hi))).mpr
        exact fun v => ⟨seed v,hconn S (fun e hn => closed (.inl e) (by simp) hn) seed v⟩⟩
  have eq : decode C P vs edge xs labels z p = D.expanded := by
    rw [decode,closing,hfound]
    exact expand_eq complete D (p := recs) (fun i hn hu => (each i hn hu).1) (fun _ => rfl)
  dsimp only
  rw [eq]
  exact ⟨D.joined h,D.tolls⟩

end ATSP.Runtime.Return
