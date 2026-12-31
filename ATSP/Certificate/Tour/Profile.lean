/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Averages

/-!
# Realizing all 308 coordinates from named averages

The table keeps the average of each realized product H or G.
There is no multiplication of marginal averages.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports

/-- The seventeen scalar fields of a realized vertex, in the order of the table. -/
structure Profile where
  data : Fin 17 → ℚ

namespace Profile

def a (v : Profile) : ℚ := v.data 0
def b (v : Profile) : ℚ := v.data 1
def F (v : Profile) : ℚ := v.data 2
def J (v : Profile) : ℚ := v.data 3
def P (v : Profile) : ℚ := v.data 4
def Q (v : Profile) : ℚ := v.data 5
def S (v : Profile) : ℚ := v.data 6
def f (v : Profile) : ℚ := v.data 7
def k (v : Profile) : ℚ := v.data 8
def g (v : Profile) : ℚ := v.data 9
def l (v : Profile) : ℚ := v.data 10
def c (v : Profile) : ℚ := v.data 11
def d (v : Profile) : ℚ := v.data 12
def o (v : Profile) : ℚ := v.data 13
def r (v : Profile) : ℚ := v.data 14
def H (v : Profile) : ℚ := v.data 15
def G (v : Profile) : ℚ := v.data 16

variable {α : Type*} [Fintype α] {μ : α → ℚ}

def mean (μ : α → ℚ) (v : α → Profile) : Profile :=
  ⟨fun i => avg μ fun x => (v x).data i⟩

def Box (v : Profile) : Prop := ∀ i, 0 ≤ v.data i ∧ v.data i ≤ 1

theorem mean_box (h : Probability μ) {v : α → Profile} (hv : ∀ x, (v x).Box) :
    (mean μ v).Box := fun i => avg_range h fun x => hv x i

def arms (s : Scales.Row) (ξ : ℚ) (v : Profile) (rev : Bool) : Arms :=
  if rev then ⟨v.b,v.a,v.J,v.F,v.Q/2 + rate s.e*v.G,ξ⟩
  else ⟨v.a,v.b,v.F,v.J,v.P/2 + rate s.e*v.H,ξ⟩

theorem arms_mean (h : Probability μ) (v : α → Profile) (s : Scales.Row) (ξ : ℚ) (rev : Bool) :
    (mean μ v).arms s ξ rev = meanArms μ (fun x => (v x).arms s ξ rev) := by
  cases rev <;>
    simp only [meanArms,arms,Bool.false_eq_true,↓reduceIte,avg_const h,avg_add,avg_div,avg_mul]
  all_goals rfl

structure Laws (s : Scales.Row) (v : Profile) : Prop where
  c : v.c ≤ v.P
  d : v.d ≤ v.S
  r : v.r ≤ v.Q
  H : v.H ≤ v.f
  G : v.G ≤ v.g
  F : v.F ≤ v.P + rate s.e * v.H
  J : v.J ≤ v.Q + rate s.e * v.G
  meanF : v.P/2 + 27/100 * v.f ≤ v.F
  meanJ : v.Q/2 + 27/100 * v.g ≤ v.J

theorem laws_mean (h : Probability μ) {s : Scales.Row} {v : α → Profile}
    (hv : ∀ x, Laws s (v x)) : Laws s (mean μ v) := by
  refine ⟨avg_mono h (fun x => (hv x).c),avg_mono h (fun x => (hv x).d),
    avg_mono h (fun x => (hv x).r),avg_mono h (fun x => (hv x).H),
    avg_mono h (fun x => (hv x).G),?_,?_,?_,?_⟩
  · have hh := avg_mono h (fun x => (hv x).F)
    rw [avg_add,avg_mul] at hh
    exact hh
  · have hh := avg_mono h (fun x => (hv x).J)
    rw [avg_add,avg_mul] at hh
    exact hh
  · have hh := avg_mono h (fun x => (hv x).meanF)
    rw [avg_add,avg_div,avg_mul] at hh
    exact hh
  · have hh := avg_mono h (fun x => (hv x).meanJ)
    rw [avg_add,avg_div,avg_mul] at hh
    exact hh

end Profile

def profile (z : ℕ → ℚ) (v : Location) : Profile :=
  ⟨fun i => (v.cell i).eval z⟩

def byId : ℕ → Base
  | 0 => .x | 1 => .y | 2 => .u | 3 => .t | 4 => .z | _ => .w

def locate (i : ℕ) : Location :=
  if i < 6 then .centre (byId i)
  else if i < 12 then .before (byId (i-6))
  else .after (byId (i-12))

private theorem locate_id (v : Location) : locate v.id = v := by
  cases v with
  | centre n | before n | after n => cases n <;> rfl

def assign (ξ δ : ℚ) (v : Location → Profile) (k : ℕ) : ℚ :=
  if k = 0 then 1 else if k = 1 then ξ else if k = 2 then δ else
    (v (locate ((k-3)/17))).data ⟨(k-3)%17,Nat.mod_lt _ (by decide)⟩

theorem assign_box {ξ δ : ℚ} {v : Location → Profile} (hx : 0 ≤ ξ ∧ ξ ≤ 1)
    (hd : 0 ≤ δ ∧ δ ≤ 1) (hv : ∀ i, (v i).Box) (k : ℕ) :
    0 ≤ assign ξ δ v k ∧ assign ξ δ v k ≤ 1 := by
  unfold assign
  split
  · exact ⟨zero_le_one,le_rfl⟩
  split
  · exact hx
  split
  · exact hd
  exact hv _ _

theorem assigned (ξ δ : ℚ) (v : Location → Profile) (i : Location) :
    profile (assign ξ δ v) i = v i := by
  unfold profile
  suffices hh : (fun k : Fin 17 => (i.cell k).eval (assign ξ δ v)) = (v i).data by rw [hh]
  funext k
  change assign ξ δ v (3 + 17*i.id + k.val) = _
  unfold assign
  simp only [show 3 + 17*i.id + k.val ≠ 0 by omega, show 3 + 17*i.id + k.val ≠ 1 by omega,
    show 3 + 17*i.id + k.val ≠ 2 by omega,↓reduceIte,show (3 + 17*i.id + k.val - 3)/17 = i.id by omega,
    locate_id]
  exact congrArg (v i).data (Fin.ext (by dsimp; omega))

theorem laws_to_rows {s : Scales.Row} {z : ℕ → ℚ} {i : Location}
    (h : Profile.Laws s (profile z i)) : VertexRows s z i :=
  ⟨h.c,h.d,h.r,h.H,h.G,h.F,h.J,h.meanF,h.meanJ⟩

theorem arms_to_pivot (s : Case) (z : ℕ → ℚ) (i : Location) (rev : Bool) :
    (profile z i).arms s.row (xi.eval z) rev = pivotInput s z i rev := by
  cases rev <;> simp only [Profile.arms,pivotInput,readArms,rate,Int.cast_natCast,
    Bool.false_eq_true,↓reduceIte] <;> rfl

end ATSP.Certificate.Tour.Table
