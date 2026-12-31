/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Setting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # The named averages as actual arm savings at the arc labels -/

@[expose] public section
namespace ATSP.Local.GenericDecision
open Finset Prices Rank Scale.Ports ATSP.Certificate.Tour.Table

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} (a : GenericDecision x φ Y S T)

def labels (b : Bool) := if b then a.m.R else a.m.W

theorem upper_eq (b : Bool) (e : V × V) :
    (a.labels b).up e = capacity x φ T (b,false,e) := by
  cases b
  · exact a.m.high_out e
  · exact a.m.high_in e

theorem lower_eq (b : Bool) (e : V × V) :
    (a.labels b).lo e = capacity x φ T (b,true,e) := by
  cases b
  · exact a.m.low_out e
  · exact a.m.low_in e

theorem true_loc (b : Bool) (e : V × V) (he : e.2 ∈ T) :
    site a.H.start e.2 = (a.labels b).loc e := by
  apply Subtype.ext
  rw [site,dite_eq_left he]
  cases b
  · exact (a.m.out_place _ he).symm
  · exact (a.m.in_place _ he).symm

def Placed (b : Bool) (z : Amount V) : Prop :=
  ∀ e, z e ≠ 0 → site a.H.start e.2 = (a.labels b).loc e

theorem lower_placed (b : Bool) : a.Placed b (a.labels b).lower := by
  intro e he
  apply a.true_loc
  by_contra hn
  apply he
  rw [ATSP.Certificate.Tour.Table.Labels.lower,Scale.Ports.normalize,a.lower_eq]
  simp [capacity,enters,hn]

theorem upper_placed (b : Bool) {z : Amount V} (hz : Selection (a.labels b).up (1/2) z) :
    a.Placed b (fun e => 2*z e) := by
  intro e he
  apply a.true_loc
  have pos : 0 < z e := (hz.range e).1.lt_of_ne (by intro eq; apply he; simp [← eq])
  have le := pos.trans_le (hz.range e).2
  rw [a.upper_eq] at le
  exact (capacity_loc _ le).1

theorem r_eq (b l : Bool) {z : Amount V} (hz : a.Placed b z) :
    a.metric.r (embed b l z) = avg z ((a.labels b).arm (a.m.G.r a.H.start)) := by
  unfold Saving.r
  simp only [metric,distance,site_eq]
  exact location_avg b l z a.H.start (a.labels b).loc hz (a.m.G.r a.H.start)

theorem t_eq (b l : Bool) {z : Amount V} (hz : a.Placed b z) :
    a.metric.t (embed b l z) = avg z ((a.labels b).arm (a.m.G.t a.H.stop)) := by
  unfold Saving.t
  simp only [metric,distance,site_eq]
  exact location_avg b l z a.H.start (a.labels b).loc hz (a.m.G.t a.H.stop)

theorem high_r (b : Bool) {z : Amount V} (hz : Selection (a.labels b).up (1/2) z) :
    a.metric.r (embed b false (fun e => 2*z e)) =
      (a.labels b).highGain (a.m.G.r a.H.start) z :=
  (a.r_eq b false (a.upper_placed b hz)).trans ((a.labels b).high_eq _ _)

theorem high_t (b : Bool) {z : Amount V} (hz : Selection (a.labels b).up (1/2) z) :
    a.metric.t (embed b false (fun e => 2*z e)) =
      (a.labels b).highGain (a.m.G.t a.H.stop) z :=
  (a.t_eq b false (a.upper_placed b hz)).trans ((a.labels b).high_eq _ _)

def hPorts := embed true true a.m.R.lower
def tPorts := embed false true a.m.W.lower

theorem low_r_in : a.metric.r a.hPorts = a.first.f := a.r_eq true true (a.lower_placed true)
theorem low_t_in : a.metric.t a.hPorts = a.last.l := a.t_eq true true (a.lower_placed true)
theorem low_r_out : a.metric.r a.tPorts = a.first.k := a.r_eq false true (a.lower_placed false)
theorem low_t_out : a.metric.t a.tPorts = a.last.g := a.t_eq false true (a.lower_placed false)

theorem r_nn (b : Bool) {z : Amount V} (hz : Selection (a.labels b).up (1/2) z) :
    0 ≤ a.metric.r (embed b false (fun e => 2*z e)) :=
  by rw [a.high_r b hz]; exact ((a.labels b).high_range (a.m.G.r_range _) hz).1

theorem t_nn (b : Bool) {z : Amount V} (hz : Selection (a.labels b).up (1/2) z) :
    0 ≤ a.metric.t (embed b false (fun e => 2*z e)) :=
  by rw [a.high_t b hz]; exact ((a.labels b).high_range (a.m.G.t_range _) hz).1

end ATSP.Local.GenericDecision
