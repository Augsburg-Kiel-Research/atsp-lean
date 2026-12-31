/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.VisitHistory
public import ATSP.Runtime.OwnerTime

/-! # The live deletion state uses polynomially many bits

All four vertex lists in each entry are subsets of the original
vertex set. No LP answer or rational arithmetic is stored between
rounds. The same estimate applies when the algorithm stops early.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Process.Journal
open ATSP.Machine Pricing Reach BoxLP

abbrev Token := List ℕ × List ℕ × List ℕ × List ℕ × Bool × Bool
abbrev Memory := List ℕ × List Token

def token {n : ℕ} (a : Note (Fin n)) : Token :=
  (pack (vertex n) a.prior,pack (vertex n) a.zone,pack (vertex n) a.region,
    pack (vertex n) a.origin,a.clear,a.high)

def store {n : ℕ} (p : State (Fin n)) : Memory :=
  (pack (vertex n) p.1,p.2.map token)

def unitSize (n : ℕ) := 2*(n*(2*n+1))+1
def capacity (n : ℕ) := unitSize n + n * (2*(4*unitSize n+4)+1)

theorem token_size {n : ℕ} (a : Note (Fin n)) :
    bits (token a) ≤ 4*unitSize n+4 := by
  have hb (b : Bool) : bits b = 1 := by cases b <;> rfl
  have h₁ := set_bits a.prior
  have h₂ := set_bits a.zone
  have h₃ := set_bits a.region
  have h₄ := set_bits a.origin
  simp only [token,bits_pair,hb,unitSize]
  omega

theorem store_size {n : ℕ} (p : State (Fin n)) (hl : p.2.length ≤ n) :
    bits (store p) ≤ capacity n := by
  have h : bits (p.2.map token) ≤ n * (2*(4*unitSize n+4)+1) :=
    bits_map hl (fun m _ => token_size m)
  rw [store,bits_pair,capacity]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (set_bits p.1)) 1) h

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}

theorem capacity_time (hn : Runs e n) : Runs e (fun t => capacity (n t)) := by
  have h := ((Runs.const 2).times (hn.times (((Runs.const 2).times hn).plus (.const 1)))).plus
    (.const 1)
  exact h.plus (hn.times (((Runs.const 2).times (((Runs.const 4).times h).plus
    (.const 4))).plus (.const 1)))

abbrev HasNotes (e : Ω → R) {n : Ω → ℕ} (l : ∀ t, List (Note (Fin (n t)))) :=
  Scan e l (fun _ => token)

abbrev HasState (e : Ω → R) {n : Ω → ℕ} (p : ∀ t, State (Fin (n t))) :=
  Runs e (fun t => store (p t))

abbrev HasNote (e : Ω → R) {n : Ω → ℕ} (m : ∀ t, Note (Fin (n t))) :=
  Runs e (fun t => token (m t))

end ATSP.Runtime.Process.Journal
