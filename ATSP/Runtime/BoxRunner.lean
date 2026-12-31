/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxAnswer
public import ATSP.Runtime.BoxTape
public import ATSP.Runtime.Optimize

/-! # Ordered queries and the certified inequality oracle

The finite-index instance takes the natural order on both index sets.
For structured row and column types we parameterize the order. The
guarantee holds for every complete enumeration without repetitions.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.BoxLP
open Finset Matrix Compact

variable {I J : Type} [DecidableEq I] [DecidableEq J] {k : ℕ}
    [Fintype I] [Fintype J] {A : Matrix I J ℚ} {b : I → ℚ}

@[instance_reducible] def columns (r : Order I) (s : Order J) : Order (Col I J) :=
  unitOrder.sum (s.sum (s.sum r))

@[instance_reducible] def rows (r : Order I) (s : Order J) : Order (Row I J) := s.sum r

def run (r : Order I) (s : Order J) (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) :=
  solve (columns r s).items (rows r s).items A b k

def finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (k : ℕ) :=
  run (finOrder m) (finOrder n) A b k

theorem run_spec (r : Order I) (s : Order J) (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) :
    (∃ x, run r s A b k = some x ∧ A *ᵥ x ≤ b) ∨
    (run r s A b k = none ∧ ¬ ∃ x, A *ᵥ x ≤ b) :=
  solve_spec _ _ (columns r s).nodup (columns r s).full (rows r s).nodup (rows r s).full ha hb

theorem run_size (r : Order I) (s : Order J) (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) :
    (WTAP.Frontier.Hom.dataEnc (input (columns r s).items (rows r s).items A b k)).length ≤
      cost (Fintype.card I) (Fintype.card J) k :=
  query_size _ _ (columns r s).nodup (rows r s).nodup ha hb

structure Enumeration where
  order : ∀ (I : Type) [DecidableEq I] [Fintype I] [Order I], Order I

def solver (enumerate : Enumeration) : Optimize.Solver :=
  fun I J _ _ _ _ _ _ => run (enumerate.order I) (enumerate.order J)

theorem correct (enumerate : Enumeration) : Optimize.Correct (solver enumerate) := by
  intro I J _ _ _ _ _ _ A b k ha hb
  exact run_spec (enumerate.order I) (enumerate.order J) ha hb

/-- Use the structural order of each LP index type. -/
def standard : Enumeration := ⟨fun _ _ _ o => o⟩

end ATSP.Runtime.BoxLP
