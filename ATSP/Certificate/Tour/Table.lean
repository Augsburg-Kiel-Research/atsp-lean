/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Data
public import ATSP.Certificate.Tour.Packed
public import ATSP.Certificate.Tour.Scales

/-!
# The 308-coordinate system of Appendix D

An inequality is a signed integer linear expression with upper bound zero.
All rows use the same positive denominator 400·10¹⁰·common·10⁹·l, where l is
the numerator of the current lambda in units of 10⁻¹⁰. The slack coordinate
is delta itself. Index zero is the constant and indexes 1–308 form the box.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

inductive Base where
  | x | y | u | t | z | w

inductive Location where
  | centre (v : Base)
  | before (v : Base)
  | after (v : Base)

inductive Port where
  | u | t | z | w

inductive Single where
  | c | d | r | H | G | F | J | meanF | meanJ

inductive Threshold where
  | branch | trim | top | join

inductive Pair where
  | main
  | pred (v : Base)
  | succ (v : Base)
  | incoming (p : Port) (v : Location)
  | outgoing (v : Location) (p : Port)

inductive ArmChoice where
  | P | S | Z

inductive Code where
  | P | Q | v | w | r | s | h | b | m | a | c

inductive Key where
  | single (v : Location) (s : Single)
  | fixZ | fixW
  | xBand (k : Threshold)
  | yBand (k : Threshold)
  | distance (i j : Port) (positive : Bool)
  | pair (ij : Pair) (r : ArmChoice) (k : Code)
  | pivot (v : Location) (rev : Bool) (w : CheckedPivot)

def Base.id : Base → ℕ
  | .x => 0 | .y => 1 | .u => 2 | .t => 3 | .z => 4 | .w => 5

def Location.id : Location → ℕ
  | .centre v => v.id
  | .before v => v.id + 6
  | .after v => v.id + 12

def Port.atVertex : Port → Location
  | .u => .centre .u | .t => .centre .t | .z => .centre .z | .w => .centre .w

def xi : Expr := .var 1
def slack : Expr := .var 2

namespace Location

def cell (v : Location) (k : ℕ) : Expr := .var (3 + 17*v.id + k)
def a (v : Location) : Expr := v.cell 0
def b (v : Location) : Expr := v.cell 1
def F (v : Location) : Expr := v.cell 2
def J (v : Location) : Expr := v.cell 3
def P (v : Location) : Expr := v.cell 4
def Q (v : Location) : Expr := v.cell 5
def S (v : Location) : Expr := v.cell 6
def f (v : Location) : Expr := v.cell 7
def k (v : Location) : Expr := v.cell 8
def g (v : Location) : Expr := v.cell 9
def l (v : Location) : Expr := v.cell 10
def c (v : Location) : Expr := v.cell 11
def d (v : Location) : Expr := v.cell 12
def o (v : Location) : Expr := v.cell 13
def r (v : Location) : Expr := v.cell 14
def H (v : Location) : Expr := v.cell 15
def G (v : Location) : Expr := v.cell 16

def into (v : Location) (p : Port) : Expr :=
  v.a + match p with
    | .u => v.f | .t => v.k | .z => v.c | .w => v.o

def outOf (v : Location) (p : Port) : Expr :=
  v.b + match p with
    | .u => v.l | .t => v.g | .z => v.d | .w => v.r

end Location

def x : Location := .centre .x
def y : Location := .centre .y
def u : Location := .centre .u
def t : Location := .centre .t

def D1 : Expr := t.a + t.f
def D2 : Expr := u.a + u.k
def Vz : Expr := t.b + t.d
def Vw : Expr := u.a + u.o
def Vs : Expr := t.b + t.S

def Pair.arguments : Pair → Location × Location × Option Expr
  | .main => (x,y,none)
  | .pred v => (.before v,.centre v,some (Location.centre v).a)
  | .succ v => (.centre v,.after v,some (Location.centre v).b)
  | .incoming p v => (p.atVertex,v,some (v.into p))
  | .outgoing v p => (v,p.atVertex,some (v.outOf p))

def ArmChoice.term (i j : Location) : ArmChoice → Expr
  | .P => i.P | .S => j.S | .Z => i.c + j.d

/-- Each triple is X, Y, and the factor of alpha-lambda in Z. -/
def Code.entries (i j : Location) : Code → Expr × Expr × Expr
  | .P => (D1+D2,i.P,0)
  | .Q => (D1+D2,j.Q,0)
  | .v => (D1+D2,i.c+j.d,0)
  | .w => (D1+D2,i.o+j.r,0)
  | .r => (D1+j.l+t.b,i.P,0)
  | .s => (D1+i.k+u.a,j.Q,0)
  | .h => (D1+j.l+Vz,i.c,j.d)
  | .b => (D1+i.k+Vw,j.r,i.o)
  | .m => (i.f+j.g+D2,0,0)
  | .a => (i.f+j.g+Vs,0,0)
  | .c => (i.f+j.g+Vw,0,0)

structure Case where
  row : Scales.Row
  xb : Fin 5
  yb : Fin 5

def U : ℤ := Scales.unit
def M : ℤ := common
def omega : ℤ := 5849999900

def xRange (index : Fin 5) : ℤ × ℤ :=
  match index.val with
  | 0 => (0,24) | 1 => (24,29) | 2 => (29,33) | 3 => (33,37) | _ => (37,100)

def yRange (index : Fin 5) : ℤ × ℤ :=
  match index.val with
  | 0 => (0,16) | 1 => (16,21) | 2 => (21,25) | 3 => (25,29) | _ => (29,100)

/-- Single-name and threshold rows in units of 1/(200·U). -/
def single (E : ℤ) (v : Location) : Single → Expr
  | .c => (200*U) • (v.c-v.P)
  | .d => (200*U) • (v.d-v.S)
  | .r => (200*U) • (v.r-v.Q)
  | .H => (200*U) • (v.H-v.f)
  | .G => (200*U) • (v.G-v.g)
  | .F => (200:ℤ) • (U • (v.F-v.P) - E • v.H)
  | .J => (200:ℤ) • (U • (v.J-v.Q) - E • v.G)
  | .meanF => U • ((100:ℤ) • v.P + (54:ℤ) • v.f - (200:ℤ) • v.F)
  | .meanJ => U • ((100:ℤ) • v.Q + (54:ℤ) • v.g - (200:ℤ) • v.J)

def band (E : ℤ) (range : ℤ × ℤ) (a c v h : Expr) : Threshold → Expr
  | .branch => (2*U) • (range.1 • (1:Expr) - (100:ℤ) • c)
  | .trim => (2*U) • ((100:ℤ) • h - (100-range.1) • v)
  | .top => (100*U) • ((2:ℤ) • a - c) - (U*range.2) • (1:Expr) -
      (2*E*(100-range.2)) • v
  | .join => (200*U) • ((2:ℤ) • a - c) + (200*(U-2*E)) • h -
      (2*U) • (range.2 • (1:Expr) + (100-range.2) • v)

/-- Equations (20) and (21) in units of 1/(2·U·l). The term K is 517/200. -/
def pair (s : Scales.Row) (ij : Pair) (r : ArmChoice) (code : Code) : Expr :=
  let (i,j,d) := ij.arguments
  let (X,Y,Z) := code.entries i j
  let l : ℤ := s.l
  let a : ℤ := s.a
  let b : ℤ := s.b
  let commonPart := (2*U) • (i.a + j.b) + U • (r.term i j) + l • X + a • Y +
    (a-l) • Z + (U-b) • (i.k+j.g) - (2*(l-omega)) • (1:Expr)
  match d with
  | none => l • (commonPart + (2*U) • xi) + (2*U*omega) • slack
  | some dist => l • (commonPart - (51700000000:ℤ) • dist) + (2*U*(omega-l)) • slack

/-- The factor 2·U·M times c·D₀ in (16), with C2 equal to 2·U times C. -/
def scaledBound (v : Term) (F C2 : Expr) : Expr :=
  let k : ℤ := (common/v.t : ℕ)
  match v.kind with
  | .full => (1000*U*k) • F
  | .half => (500*k) • C2
  | .third => (1000*k-M) • C2 - (2*U*(500*k-M)) • F

def pivotPart (E : ℤ) (a b F J P H : Expr) (w : Pivot) : Expr :=
  let C2 := U • P + (2*E) • H
  let base := (w.u:ℤ) • (1-a-F) + (w.v:ℤ) • (1-b-J) +
    (w.i:ℤ) • (1-b) + (w.j:ℤ) • (1-a)
  let pairs : ℤ := w.pq + w.pi + w.jq + w.ji
  let fixed := (400*U*M) • base - pairs • ((1034*U*M) • (1:Expr) + (400*U*M) • xi)
  fixed - w.terms.foldr (fun v acc =>
    (v.weight:ℤ) • ((1034*U*M) • a + (400*U*M) • xi +
      (517:ℤ) • (scaledBound v F C2)) + acc) 0

def denominator (s : Scales.Row) : ℤ := 400*U*M*1000000000*s.l

def expression (s : Case) : Key → Expr
  | .single v k => (2*M*1000000000*s.row.l) • single s.row.e v k
  | .fixZ => denominator s.row • (y.P-y.c)
  | .fixW => denominator s.row • (x.Q-x.r)
  | .xBand k => (2*M*1000000000*s.row.l) • band s.row.e (xRange s.xb) x.J x.Q x.g x.G k
  | .yBand k => (2*M*1000000000*s.row.l) • band s.row.e (yRange s.yb) y.F y.P y.f y.H k
  | .distance i j pos =>
    let e := j.atVertex.into i - i.atVertex.outOf j
    denominator s.row • (if pos then e else -e)
  | .pair ij r code => (200*M*1000000000) • pair s.row ij r code
  | .pivot v rev w =>
    (s.row.l:ℤ) • (if rev then pivotPart s.row.e v.b v.a v.J v.F v.Q v.G w.row
      else pivotPart s.row.e v.a v.b v.F v.J v.P v.H w.row)

def Feasible (s : Case) (z : ℕ → ℚ) : Prop :=
  z 0 = 1 ∧ (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ ∀ k, (expression s k).eval z ≤ 0

def combination (s : Case) : List (Key × ℕ) → Expr
  | [] => 0
  | (key,n)::rest => (n:ℤ) • expression s key + combination s rest

def verify (s : Case) (multipliers : List (Key × ℕ)) : Bool :=
  (combination s multipliers).test 308

/-- The kernel computes a lower bound with cleared denominators. -/
theorem incompatible {s : Case} {w : List (Key × ℕ)} (h : verify s w = true) :
    ¬ ∃ z, Feasible s z := by
  rintro ⟨z,h0,hz,hk⟩
  have nonpos (ws : List (Key × ℕ)) : (combination s ws).eval z ≤ 0 := by
    induction ws with
    | nil => simp [combination]
    | cons hd tl ih =>
      rcases hd with ⟨k,n⟩
      rw [combination,Expr.eval_add,Expr.eval_mul,Int.cast_natCast]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hk k)) ih
  exact (Expr.positive h h0 hz).not_ge (nonpos w)

end ATSP.Certificate.Tour.Table
