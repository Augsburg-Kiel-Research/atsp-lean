/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain

/-! # Two internally disjoint paths as a single assignment

Use two source rows and two sink columns, with a common index set of
two slots. A loop at an internal vertex means that it is unused.
-/

@[expose] public section
namespace ATSP.Runtime.Twins

abbrev Node (U : Type) := Fin 2 ⊕ U

variable {U : Type}

def start (s : U) : Node U → U := Sum.elim (fun _ => s) id

def stop (t : U) : Node U → U := Sum.elim (fun _ => t) id

def Allowed (R : U → U → Prop) (s t : U) (x y : Node U) : Prop :=
  (∃ i : U, x = Sum.inr i ∧ y = Sum.inr i) ∨
    (R (start s x) (stop t y) ∧
     ∀ i, y = Sum.inr i → i ≠ s ∧ i ≠ t)

structure Pair (R : U → U → Prop) (s t : U) (P : Fin 2 → List U) : Prop where
  chain : ∀ i, (s :: (P i ++ [t])).IsChain R
  nodup : ∀ i, (s :: (P i ++ [t])).Nodup
  sep : List.Disjoint (P 0) (P 1)

end ATSP.Runtime.Twins
