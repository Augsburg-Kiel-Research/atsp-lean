/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerFare

/-! # Testing the first successful short candidate -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)
section
variable {m : ℕ} {S T : Finset (V m)} {x φ : Amount (V m)}
    {Y : Prices.Shore ({none} : Finset (V m)) → ℚ} {L : List (V m)}
    {edge : V m → V m → ℚ} {As : List (Finset (V m))} {book : Pricing.Ledger}
variable (W Z : Table.Labels (V m × V m) T Short.row)
    (G : Table.Geometry T) (book : Pricing.Ledger) (A : Finset (Finset (V m)))
    (d : ℚ) (φ : Amount (V m)) (Q : Finset ℚ) (o : Bool)

def good (H : Local.Candidate x T) : Bool :=
  let w := Short.value (A := A) H (fun U => rate book d U.val)
  decide (2 + Short.rate - Short.bonus (model Short.bounds W Z G) H.start H.stop ≤ w)

def accepted (H : Local.Candidate x T) (k : Table.Code) : Bool :=
  let M := model Short.bounds W Z G
  let i := M.value H.start H.stop H.start
  let j := M.value H.start H.stop H.stop
  let z := point M H.start H.stop
  decide (0 ≤ Table.yAt i j k ∧ Table.zAt i j k = 0 ∧
    Short.reduce M H.start H.stop ≤ Table.xAt z i j k + Table.yAt i j k)

def affine (H : Local.Candidate x T) (k : Table.Code) :=
  let M := model Short.bounds W Z G
  let i := M.value H.start H.stop H.start
  let j := M.value H.start H.stop H.stop
  let z := point M H.start H.stop
  let w := Local.fare (A := A) (fun U => rate book d U.val) H.start H.trail
  Local.quoted d w (incoming φ T) (outgoing φ T) i.a j.b (Table.armAt i j .P)
    (i.k+j.g) (Table.xAt z i j k) (Table.yAt i j k) (Table.zAt i j k) Q o

def visit (H : Local.Candidate x T) :=
  (Decision.walk H, ((Decision.codes.find? (accepted W Z G H)).map
    (affine W Z G book A d φ Q o H)).getD (0,0))

def select (C : List (Local.Candidate x T)) :=
  (C.find? (good W Z G book A d)).map (visit W Z G book A d φ Q o)

end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (V (n t))} {S T : ∀ t, Finset (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {d : Ω → ℚ} {v : ∀ t, V (n t)} {l L : ∀ t, List (V (n t))}
    {edge : ∀ t, V (n t) → V (n t) → ℚ} {book : Ω → Pricing.Ledger}
    {Q : Ω → Finset ℚ} {H : ∀ t, Local.Candidate (x t) (T t)}
    {W Z : ∀ t, Table.Labels (V (n t) × V (n t)) (T t) Short.row}
    {G : ∀ t, Table.Geometry (T t)}
theorem good_time (hW : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) W)
    (hZ : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) Z)
    (hG : HasGeometry e (fun t => regionKey (T t)) G)
    (hn : Runs e n) (hb : Runs e book) (ha : HasFamily e A) (hd : Runs e d)
    (hh : Runs e (fun t => candidateCode (H t))) :
    Runs e (fun t => good (W t) (Z t) (G t) (book t) (A t) (d t) (H t)) := by
  have hv : Runs e (fun t => vertex (n t) (H t).start.val) := hh.fst
  have hl : HasOrder e (fun t => (H t).trail) := hh.snd.snd
  have w := weighted_time (v := fun t => (H t).start.val) hb ha hd hv hl
  have f := fare_time (v := fun t => (H t).start.val) hn hb ha hd hv hl
  have b := bonus_time (i := fun t => (H t).start) (j := fun t => (H t).stop)
    Short.bounds hW hZ hG hh.fst hh.snd.fst
  exact ((Runs.const (2 + Short.rate)).sub b).le (((Runs.const Short.B).mul w).sub f)

end ATSP.Runtime.OptionTape.ShortPick
