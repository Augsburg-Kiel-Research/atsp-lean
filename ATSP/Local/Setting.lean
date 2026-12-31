/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Bill
public import ATSP.Local.Endpoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Putting the gate measurements on the true vertices -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled Scale.Ports ATSP.Certificate.Tour
open ATSP.Certificate.Tour.Table

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def site (i : T) (v : V) : T := if hv : v ∈ T then ⟨v,hv⟩ else i

omit [Fintype V] in
theorem site_eq (i u : T) : site i u.val = u := by rw [site,dite_eq_left u.property]

omit [DecidableEq V] in
theorem embed_avg (b l : Bool) (z : Amount V) (f : Local.Port V → ℚ) :
    avg (embed b l z) f = avg z (fun a => f (b,l,a)) :=
  embed_sum b l z f

theorem location_avg (b l : Bool) (z : Amount V) (i : T) (loc : V × V → T)
    (h : ∀ a, z a ≠ 0 → site i a.2 = loc a) (f : T → ℚ) :
    avg (embed b l z) (fun q => f (site i q.2.2.2)) = avg z (fun a => f (loc a)) := by
  rw [embed_avg]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : z a = 0
  · simp [ha]
  · dsimp only
    rw [h a ha]

def Saving.transpose (a : Saving V) : Saving V := ⟨fun i j => a.D j i,a.j,a.i,a.O,a.I⟩

namespace GenericDecision
variable (a : GenericDecision x φ Y S T)

def cost := fare (localPrice Y S T a.L) a.H.start a.H.trail

def distance (v w : V) := a.m.G.length (site a.H.start v) (site a.H.start w)

def metric : Saving V :=
  ⟨a.distance,a.H.start.val,a.H.stop.val,a.m.G.inMax a.H.start,a.m.G.outMax a.H.stop⟩

def U := a.metric.I + a.metric.O

def first := a.m.model.value a.x₀ a.y₀ a.H.start
def last := a.m.model.value a.x₀ a.y₀ a.H.stop
def point := (a.m.model.names a.x₀ a.y₀).point 0 0

def Direct (p : Node x Y) :=
  p.zone = T ∧ p.i = a.H.start.val ∧ p.j = a.H.stop.val ∧ p.l = a.H.trail

def Back (p : Node (rev x) Y) :=
  p.zone = T ∧ p.i = a.H.stop.val ∧ p.j = a.H.start.val ∧
    p.i :: p.l = (a.H.start.val :: a.H.trail).reverse

theorem U_eq : a.U = 2-a.first.a-a.last.b := by
  change a.metric.I + a.metric.O = 2-(1-a.metric.I)-(1-a.metric.O)
  ring

theorem walk (h : System 0 (arcCost c) x Y π) (ht : Block x Y S T) :
    Network.charge (ATSP.Path.toll Y) a.H.start a.H.trail = a.L*a.cost := by
  rw [cost,restrict_fare ht h a.H.path,mul_div_cancel₀ _ a.pos.ne']

theorem short (v : V) (hv : v ∈ T) (w : V) (hw : w ∈ T) :
    ∃ l, Route x T v w l ∧ Network.charge (ATSP.Path.toll Y) v l ≤ a.L*a.distance v w := by
  obtain ⟨l,hl,e⟩ := a.m.attain ⟨v,hv⟩ ⟨w,hw⟩
  refine ⟨l,hl,?_⟩
  rw [distance,site,site,dite_eq_left hv,dite_eq_left hw]
  exact e.le

theorem arm_max (v w : V) :
    a.L*a.distance v a.H.start + a.L*a.distance a.H.stop w ≤ a.L*a.U := by
  rw [← mul_add,distance,distance,site_eq,site_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add (a.m.G.incoming _ _) (a.m.G.outgoing _ _)) a.pos.le

theorem direct_venue {p : Node x Y} (hp : a.Direct p)
    (h : System 0 (arcCost c) x Y π) (ht : Block x Y S T) :
    Venue p a.L a.cost a.U a.distance := by
  obtain ⟨eq,hi,hj,hl⟩ := hp
  constructor
  · rw [Node.W,hi,hl,a.walk h ht]
  · rw [eq]
    exact a.short
  · exact fun _ _ _ _ => mul_le_of_le_one_right a.pos.le (a.m.G.range _ _).2
  · rw [hi,hj]
    exact fun v _ w _ => a.arm_max v w

theorem back_venue {p : Node (rev x) Y} (hp : a.Back p)
    (h : System 0 (arcCost c) x Y π) (ht : Block x Y S T) (hx : TourFeasible x) :
    Venue p a.L a.cost a.U a.metric.transpose.D := by
  obtain ⟨eq,hi,hj,hl⟩ := hp
  constructor
  · obtain ⟨m,hm,rev_eq,price⟩ := reverse_cost (x := rev x) (localPrice Y S T a.L) a.H.path
    rw [← rev_eq] at hl
    have e := (List.cons.inj hl).2
    rw [restrict_fare (reverse_block ht) (reverse_system h hx) hm] at price
    rw [Node.W,hi,e]
    exact (div_eq_iff a.pos.ne').mp price |>.trans (mul_comm _ _)
  · rw [eq]
    intro v hv w hw
    obtain ⟨l,hl,le⟩ := a.short w hw v hv
    obtain ⟨r,hr,cost⟩ := reverse_toll (reverse_system h hx) (rev_feasible hx) (reverse_block ht) hl
    exact ⟨r,hr,cost.trans_le le⟩
  · exact fun _ _ _ _ => mul_le_of_le_one_right a.pos.le (a.m.G.range _ _).2
  · rw [hi,hj]
    exact fun v _ w _ => (add_comm _ _).trans_le (a.arm_max w v)

end GenericDecision
end ATSP.Local
