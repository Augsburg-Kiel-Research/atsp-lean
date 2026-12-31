/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Shortcut
import Mathlib.Data.Rat.Floor

/-!
# Turning rational flows and walks into directed arc copies

Use a unary iteration bound to prevent unbounded expansion on malformed
inputs. On a nonnegative integral flow within this bound the expansion is
exact, even with loops and repeated rows.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack

variable {V A : Type*}

abbrev Row (V : Type*) := ℚ × V × List V

def copies (cap : ℕ) (q : ℚ) : ℕ :=
  ((List.range cap).filter fun i : ℕ => decide ((i : ℚ) < q)).length

theorem copies_eq {cap k : ℕ} (h : k ≤ cap) : copies cap k = k := by
  induction cap, h using Nat.le_induction with
  | base =>
    have hh : (List.range k).filter (fun i : ℕ => decide ((i : ℚ) < k)) = List.range k := by
      exact List.filter_eq_self.mpr fun i hi => decide_eq_true (Nat.cast_lt.mpr
        (List.mem_range.mp hi))
    rw [copies,hh,List.length_range]
  | succ n hn ih =>
    have he : ¬ (n : ℚ) < k := not_lt.mpr (Nat.cast_le.mpr hn)
    rw [copies,List.range_succ,List.filter_append]
    simpa only [copies,List.filter_cons,decide_eq_false he,Bool.false_eq_true,ite_false,
      List.filter_nil,List.append_nil] using ih

def arcs (u : V) (xs : List V) : List (V × V) := (u::xs).zip xs

def emit (cap : ℕ) (p : Row V) : List (V × V) :=
  (List.replicate (copies cap p.1) (arcs p.2.1 p.2.2)).flatten

def pool (cap : ℕ) (u : V) (l : List V) (rows : List (Row V)) : List (V × V) :=
  arcs u l ++ rows.flatMap (emit cap)

def label (f : V → A) (p : Row V) : Row A := (p.1,f p.2.1,p.2.2.map f)

theorem arcs_map (f : V → A) (u : V) (xs : List V) :
    arcs (f u) (xs.map f) = (arcs u xs).map (Prod.map f f) :=
  List.zip_map (l₁ := u::xs) (l₂ := xs)

theorem emit_map (f : V → A) (cap : ℕ) (p : Row V) :
    emit cap (label f p) = (emit cap p).map (Prod.map f f) := by
  simp only [emit,label,arcs_map,List.map_flatten,List.map_replicate]

theorem pool_map (f : V → A) (cap : ℕ) (u : V) (l : List V) (rows : List (Row V)) :
    pool cap (f u) (l.map f) (rows.map (label f)) =
      (pool cap u l rows).map (Prod.map f f) := by
  simp only [pool,arcs_map,List.flatMap_map,List.map_append,List.map_flatMap,
    emit_map]

end ATSP.Runtime.EulerStack
