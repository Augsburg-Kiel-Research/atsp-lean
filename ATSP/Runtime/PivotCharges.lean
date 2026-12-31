/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PivotImages
public import ATSP.Local.Block

/-! # Computing the prices for additional routes without a powerset scan -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Pivot
open ATSP.Machine Pricing Reach ATSP.Local Prices.Compact Finset

structure Rates (n : ℕ) where
  p : Point (Fin n)
  B : Finset (Fin n)
  S : Finset (Fin n)
  d : ℚ

namespace Rates
variable {n : ℕ} (a : Rates n)

def data := ((n,heights a.p),pack (vertex n) a.B,pack (vertex n) a.S,a.d)

def fee (R : Finset (Fin n)) :=
  rawPrice (Prices.Compact.prices a.p a.B) a.S R / a.d

def volume (A : Finset (Finset (Fin n))) (U M : Finset (Fin n)) :=
  ∑ R ∈ A, if R ⊆ M then fee a R * (if Disjoint U R then 0 else 1) else 0

def cost (A : Finset (Finset (Fin n))) (v : Fin n) (U : Finset (Fin n)) (i j : Fin n) :=
  ∑ M ∈ images A v, volume a A U M * Prices.enters M (i,j)

theorem volume_eq (A : Finset (Finset (Fin n))) (v s : Fin n) (l : List (Fin n))
    (M : Image A v) :
    volume a A (s :: l).toFinset M.val =
      imageWeight (fun R : A => fee a R.val) (see s l) M := by
  unfold volume imageWeight
  exact (Finset.sum_attach A (fun R => if R ⊆ M.val then
    fee a R * (if Disjoint (s :: l).toFinset R then 0 else 1) else 0)).symm

theorem cost_eq (A : Finset (Finset (Fin n))) (v s : Fin n) (l : List (Fin n)) :
    cost a A v (s :: l).toFinset =
      Additional.edge (imageWeight (v := v) (fun R : A => fee a R.val) (see s l)) := by
  funext i j
  unfold cost Additional.edge
  rw [← Finset.sum_attach]
  exact sum_congr rfl fun M _ => congrArg (· * Prices.enters M.val (i,j))
    (volume_eq a A v s l M)

end Rates

abbrev HasRates {Ω : Type} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (a : ∀ t, Rates (n t)) := Runs e (fun t => (a t).data)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {a : ∀ t, Rates (n t)} {A : ∀ t, Finset (Finset (Fin (n t)))}
    {v i j : ∀ t, Fin (n t)} {U M S : ∀ t, Finset (Fin (n t))}

theorem fee_time (ha : HasRates e a) (hs : HasVertices e S) :
    Runs e (fun t => (a t).fee (S t)) := by
  have hp : HasHeights e (fun t => (a t).p) := ha.fst
  have hb : HasVertices e (fun t => (a t).B) := ha.snd.fst
  have hu : HasVertices e (fun t => (a t).S) := ha.snd.snd.fst
  have q := (HasHeights.usable hs hb).branch
    ((disjoint_time hs hu).branch (hp.value hs) (.const 0)) (.const 0)
  apply (q.div ha.snd.snd.snd).congr
  intro t
  by_cases h : (S t).Nonempty ∧ Disjoint (S t) (a t).B
  · simp only [Rates.fee,rawPrice,dite_eq_left h,ite_eq_left h,Deletion.residual,Rates.data]
    rfl
  · simp [Rates.fee,rawPrice,h,Rates.data]

theorem volume_time (ha : HasRates e a) (hh : HasFamily e A)
    (hu : HasVertices e U) (hm : HasVertices e M) :
    Runs e (fun t => (a t).volume (A t) (U t) (M t)) := by
  refine hh.sum (fun t S => if S ⊆ M t then (a t).fee S *
    (if Disjoint (U t) S then 0 else 1) else 0) ?_
  let z := setRead A e (fun t => pack (vertex (n t)))
  have h : HasVertices z (fun t => t.item) := HasSet.item
  have h₁ : HasVertices z (fun t => M t.w) := hm.capture
  have h₂ : HasVertices z (fun t => U t.w) := hu.capture
  have q := fee_time (e := z) (a := fun t => a t.w) ha.capture h
  exact (h.subset h₁).branch (q.mul ((disjoint_time h₂ h).branch (.const 0) (.const 1))) (.const 0)

theorem edge_time (ha : HasRates e a) (hh : HasFamily e A)
    (hv : Runs e (fun t => (v t).val)) (hu : HasVertices e U)
    (hi : Runs e (fun t => (i t).val)) (hj : Runs e (fun t => (j t).val)) :
    Runs e (fun t => (a t).cost (A t) (v t) (U t) (i t) (j t)) := by
  refine (images_time hh hv).sum
    (fun t M => (a t).volume (A t) (U t) M * Prices.enters M (i t,j t)) ?_
  let z := setRead (fun t => images (A t) (v t)) e (fun t => pack (vertex (n t)))
  have h : HasVertices z (fun t => t.item) := HasSet.item
  have q := volume_time (e := z) (a := fun t => a t.w) (A := fun t => A t.w)
    (U := fun t => U t.w) ha.capture hh.capture hu.capture h
  exact q.mul (((h.mem (i := fun u => j u.w) hj.capture).conj
    (h.mem (i := fun u => i u.w) hi.capture).compl).branch (.const 1) (.const 0))

theorem cost_time (ha : HasRates e a) (hh : HasFamily e A)
    (hv : Runs e (fun t => (v t).val)) (hu : HasVertices e U) :
    HasGraph e (fun t i => (a t).cost (A t) (v t) (U t) i.1 i.2) := by
  let ys := fun u => (List.finRange (n u)).product (List.finRange (n u))
  let z := ATSP.Machine.read ys e (fun _ => EulerPaths.arc)
  have i := Runs.item ys e (fun _ => EulerPaths.arc)
  have h := edge_time (e := z) (a := fun u => a u.w) (A := fun u => A u.w)
    (U := fun u => U u.w) (v := fun u => v u.w) (i := fun u => u.item.1) (j := fun u => u.item.2)
    ha.capture hh.capture hv.capture hu.capture i.fst i.snd
  have hn : Runs e n := ha.fst.fst
  exact hn.pair ((EulerPaths.all_pairs_time (EulerPaths.fin_order hn)).map
    (fun t i => (a t).cost (A t) (v t) (U t) i.1 i.2) h)

end ATSP.Runtime.Pivot
