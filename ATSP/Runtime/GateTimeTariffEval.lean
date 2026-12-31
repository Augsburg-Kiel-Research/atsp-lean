/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeTariffs

/-! # The eleven measurements of the affine special tariff -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact ATSP.Certificate.Tour Process.Journal
open scoped Classical

variable {s : Scales.Row}

def tariff {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)}
    (hs : Table.Bounds s) (L W : Table.Labels (Fin m × Fin m) T s)
    (G : Table.Geometry T) (p : Point (Fin m)) (B S : Finset (Fin m)) (d : ℚ)
    (φ : Amount (Fin m)) (Q : Finset ℚ) (o : Bool) (w : Trial x T) : ℚ × ℚ :=
  let M := model hs L W G
  let i := M.value w.x₀ w.y₀ w.H.start
  let j := M.value w.x₀ w.y₀ w.H.stop
  let z := point M w.x₀ w.y₀
  let A := relevant (active p B) S T
  let cost := Local.fare (A := A) (fun R => Local.rawPrice (prices p B) S R.val / d)
    w.H.start w.H.trail
  Local.quoted d cost (incoming φ T) (outgoing φ T) i.a j.b (Table.armAt i j w.r)
    (i.k+j.g) (Table.xAt z i j w.k) (Table.yAt i j w.k) (Table.zAt i j w.k) Q o

theorem active_fare {n : ℕ} (p : Point (Fin n)) (d : ℚ)
    (B S T : Finset (Fin n)) (i : Fin n) (l : List (Fin n)) :
    let U := relevant (active p B) S T
    Local.fare (A := U) (fun j => Local.rawPrice (prices p B) S j.val / d) i l =
      Local.fare (A := U) (fun j => rate p j.val / d) i l := by
  intro U
  have h : (fun j : U => Local.rawPrice (prices p B) S j.val / d) =
      fun j : U => rate p j.val / d := by
    funext j
    obtain ⟨hi,hd,_⟩ := Finset.mem_filter.mp j.property
    obtain ⟨R,hr,_⟩ := ((active_spec _ _).2 j.val).mp hi
    rw [← hr,Local.raw_eq,Deletion.residual,ite_eq_left (hr.symm ▸ hd)]
    rfl
  exact congrArg (fun y => Local.fare y i l) h

variable {Ω : Type} {R : Type} [ATSP.Machine.Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (Fin (n t))} {B S T : ∀ t, Finset (Fin (n t))}
    {p : ∀ t, Point (Fin (n t))} {Q : Ω → Finset ℚ}
    {w : ∀ t, Trial (x t) (T t)} {d : Ω → ℚ}
    {L W : ∀ t, Table.Labels (Fin (n t) × Fin (n t)) (T t) s}
    {G : ∀ t, Table.Geometry (T t)}

open ATSP.Certificate.Tour.Table in
private theorem tariff_point {a b : Ω → Table.Profile}
    (ha : HasProfile e a) (hb : HasProfile e b) (k : ℕ) :
    Runs e (fun t => assign 0 0 (fun loc => match loc with
      | .centre .u => a t
      | .centre .t => b t
      | _ => ⟨0⟩) k) := by
  simp only [assign]
  by_cases h : k = 0
  · simp only [h,ite_true]
    exact .const 1
  by_cases j : k = 1
  · simp only [j,ite_true,one_ne_zero,ite_false]
    exact .const 0
  by_cases l : k = 2
  · simp only [ite_eq_right h,ite_eq_right j,ite_eq_left l]
    exact .const 0
  simp only [ite_eq_right h,ite_eq_right j,ite_eq_right l]
  cases Table.locate ((k-3)/17) with
  | before _ | after _ => exact .const 0
  | centre n => cases n <;> first | exact ha _ | exact hb _ | exact .const 0

theorem tariff_time (hs : Table.Bounds s)
    (hL : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) L)
    (hW : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) W)
    (hG : HasGeometry e (fun t => regionKey (T t)) G) (hφ : HasGraph e φ)
    (hp : HasHeights e p) (hb : HasVertices e B) (hS : HasVertices e S)
    (ht : HasVertices e T) (hd : Runs e d) (hq : HasSet e (fun _ => number) Q)
    (o : Bool) (hw : Runs e (fun t => trialCode (w t))) :
    Runs e (fun t => tariff hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (φ t) (Q t) o (w t)) := by
  let M := fun t => model hs (L t) (W t) (G t)
  let a := fun t => (M t).value (w t).x₀ (w t).y₀ (w t).H.start
  let b := fun t => (M t).value (w t).x₀ (w t).y₀ (w t).H.stop
  let z := fun t => point (M t) (w t).x₀ (w t).y₀
  have hx : Runs e (fun t => regionKey (T t) (w t).x₀) := hw.snd.fst
  have hy : Runs e (fun t => regionKey (T t) (w t).y₀) := hw.snd.snd.fst
  have ha : HasProfile e a := profile_time (x := fun t => (w t).x₀) (y := fun t => (w t).y₀)
    (i := fun t => (w t).H.start) hs hL hW hG hx hy hw.fst.fst
  have hb' : HasProfile e b := profile_time (x := fun t => (w t).x₀) (y := fun t => (w t).y₀)
    (i := fun t => (w t).H.stop) hs hL hW hG hx hy hw.fst.snd.fst
  have hz : ∀ k, Runs e (fun t => z t k) :=
    tariff_point (mean_time hs hL hW hG hx hy hL) (mean_time hs hL hW hG hx hy hW)
  have hc := choice_time (k := fun t => ((w t).r,(w t).k)) hw.snd.snd.snd
  have fare := fare_time (v := fun t => (w t).H.start.val) (l := fun t => (w t).H.trail)
    hp (relevant_time (active_time hp hb) hS ht) hd hw.fst.fst hw.fst.snd.snd
  exact GateTape.quoted_time hd (fare.congr fun t =>
    (active_fare (p t) (d t) (B t) (S t) (T t) (w t).H.start (w t).H.trail).symm)
    (EulerPaths.incoming_time hφ ht) (EulerPaths.outgoing_time hφ ht) (ha 0) (hb' 1)
    (hc (fun t k => Table.armAt (a t) (b t) k.1) (fun k => arm_time ha hb' k.1))
    ((ha 8).add (hb' 9))
    (hc (fun t k => Table.xAt (z t) (a t) (b t) k.2) (fun k => x_time hz ha hb' k.2))
    (hc (fun t k => Table.yAt (a t) (b t) k.2) (fun k => y_time ha hb' k.2))
    (hc (fun t k => Table.zAt (a t) (b t) k.2) (fun k => z_time ha hb' k.2)) hq o

end ATSP.Runtime.Decision
