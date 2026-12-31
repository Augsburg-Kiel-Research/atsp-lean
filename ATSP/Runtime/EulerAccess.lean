/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerAllPairs
public import ATSP.Runtime.DecisionPicker
public import ATSP.Machine.RuntimePairs

/-! # Uniform evaluation on the labels of a finite table -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 550000
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine Finset Pricing

variable {Ω Γ : Type} {R A D B : Type} [Code R] [Code A] [Code D] [Code B]
    {I : Ω → Type} {e : Ω → R} {a : ∀ t, I t ↪ A}

/-- The machine may be called on any labelled item, including one selected
by a previous computation. -/
structure Readable (e : Ω → R) (a : ∀ t, I t ↪ A) (f : ∀ t, I t → B) : Prop where
  run : ∀ {Γ D : Type} [Code D] {z : Γ → D} (p : Γ → Ω) (i : ∀ t, I (p t)),
    Runs z (fun t => e (p t)) → Runs z (fun t => a (p t) (i t)) →
      Runs z (fun t => f (p t) (i t))

namespace Readable
variable {f : ∀ t, I t → B} {z : Γ → D} {p : Γ → Ω}

theorem base (h : Readable e a f) (hz : Runs z (fun t => e (p t))) :
    Readable z (fun t => a (p t)) (fun t => f (p t)) := by
  constructor
  intro Δ C inst r g i hr hi
  exact h.run (p ∘ g) i (hz.base (p := g) hr) hi

theorem get (h : Readable e a f) (i : ∀ t, I t) (hi : Runs e (fun t => a t (i t))) :
    Runs e (fun t => f t (i t)) :=
  h.run id i (Runs.input _) hi

theorem each (h : Readable e a f) (s : ∀ t, Finset (I t)) :
    Runs (setRead s e a) (fun u => f u.w u.item) :=
  h.run Cursor.w (fun u => u.item) (Runs.input _).fst HasSet.item

variable {g k : ∀ t, I t → ℚ}

theorem add (h : Readable e a g) (j : Readable e a k) :
    Readable e a (fun t i => g t i + k t i) := by
  constructor
  intro Δ C inst r q i hr hi
  exact (h.run q i hr hi).add (j.run q i hr hi)

theorem mul (h : Readable e a g) (j : Readable e a k) :
    Readable e a (fun t i => g t i * k t i) := by
  constructor
  intro Δ C inst r q i hr hi
  exact (h.run q i hr hi).mul (j.run q i hr hi)

variable [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]

theorem sum (h : Readable e a g) (s : HasSet e a (fun _ => univ)) :
    Runs e (fun t => ∑ i, g t i) :=
  s.sum g (h.each _)

theorem gain (h : Readable e a g) (j : Readable e a k) (s : HasSet e a (fun _ => univ)) :
    Runs e (fun t => Scale.Ports.gain (g t) (k t)) := (h.mul j).sum s

end Readable

def arcKey (n : ℕ) : Fin n × Fin n ↪ ℕ × ℕ :=
  (vertex n).prodMap (vertex n)

theorem universe_time {n : Ω → ℕ} (hn : Runs e n) :
    HasSet e (fun t => arcKey (n t)) (fun _ => univ) := by
  apply (Scan.toSet (a := fun t => arcKey (n t))
    (EulerPaths.all_pairs_time (EulerPaths.fin_order hn))).congr
  intro t
  apply congrArg (Machine.pack (arcKey (n t)))
  exact Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr
    (List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩))

end ATSP.Runtime.Decision
