/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerProgram
public import ATSP.Runtime.EulerTape

/-!
# An end-to-end machine from rendered flow rows to a tour or path

Only the vertex order, terminals, seed and rendered rows are read. In
particular, the multiplicity bound is computed from the input order.
Rational multiplicities are encoded in binary. An invalid row cannot cause
the machine to expand a binary number into exponentially many copies.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack
open Machine Turing.MultiTapeTM

section
variable {Ω : Type*} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {order : Ω → List A} {s t u : Ω → A} {l : Ω → List A} {cap : Ω → ℕ}
    {entries : Ω → List (Row A)}

theorem copies_time {q : Ω → ℚ} (hk : Runs e cap) (hq : Runs e q) :
    Runs e (fun x => copies (cap x) (q x)) := by
  apply Runs.count
  exact hk.range.keep (fun x i => decide ((i : ℚ) < q x))
    (Runs.slot.cast.lt hq.capture)

theorem arcs_time (hu : Runs e u) (hl : Runs e l) :
    Runs e (fun x => arcs (u x) (l x)) :=
  (hu.cons hl).zip hl

theorem emit_time {p : Ω → Row A} (hk : Runs e cap) (hp : Runs e p) :
    Runs e (fun x => emit (cap x) (p x)) :=
  ((copies_time hk hp.fst).replicate (arcs_time hp.snd.fst hp.snd.snd)).join

theorem pool_time (hu : Runs e u) (hl : Runs e l) (hk : Runs e cap)
    (hr : Runs e entries) : Runs e (fun x => pool (cap x) (u x) (l x) (entries x)) :=
  (arcs_time hu hl).append (hr.selectMany (fun x => emit (cap x))
    (emit_time hk.capture .slot))

variable [DecidableEq A]

theorem shortcut_time (hs : Runs e s) (ht : Runs e t) (hl : Runs e l) :
    Runs e (fun x => shortcut (s x) (t x) (l x)) :=
  (hl.keep (fun x v => decide (v ≠ s x ∧ v ≠ t x))
    ((Runs.slot.equal hs.capture).compl.conj (Runs.slot.equal ht.capture).compl)).dedup

theorem program_time (ho : Runs e order) (hs : Runs e s) (ht : Runs e t)
    (hu : Runs e u) (hl : Runs e l) (hk : Runs e cap) (hr : Runs e entries) :
    Runs e (fun x => program (order x) (s x) (t x) (u x) (l x) (cap x) (entries x)) :=
  shortcut_time hs ht (run_time ho hs (pool_time hu hl hk hr))

theorem execute_time :
    ComputableInPolyTime (execute (A := A)) code code := by
  have h := Runs.input (fun p : Input A => p)
  have n := h.fst.count
  have hk := ((Runs.const 3).times ((n.times n).plus n)).plus (.const 1)
  exact (program_time h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd.fst
    h.snd.snd.snd.snd.fst hk h.snd.snd.snd.snd.snd).realize

end

end ATSP.Runtime.EulerStack
