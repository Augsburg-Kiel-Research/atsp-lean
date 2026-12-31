/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxOrder
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Explicit numbering for each minimum-cost assignment

Restrict the original order to the active vertices. Their positions number
both copies in the bipartite graph. An arc is numbered by either a single
position or a pair of positions, so no search over permutations is involved.
-/

@[expose] public section
namespace ATSP.Runtime
open Finset

namespace BoxLP.Order

variable {V : Type} [DecidableEq V] (o : BoxLP.Order V)

@[instance_reducible] def restrict (U : Finset V) : BoxLP.Order U where
  items := (o.items.filter (· ∈ U)).attachWith (· ∈ U)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  nodup := List.nodup_attachWith.mpr (o.nodup.filter _)
  full i := by
    rw [List.mem_attachWith,List.mem_filter]
    exact ⟨o.full _,decide_eq_true i.property⟩

def numbering : V ≃ Fin o.items.length :=
  (List.Nodup.getEquivOfForallMemList o.items o.nodup o.full).symm

def rank (i : V) : ℕ := (o.numbering i).val

theorem rank_injective : Function.Injective o.rank :=
  fun _ _ he => o.numbering.injective (Fin.ext he)

end BoxLP.Order

namespace Assignment
variable {U : Type} [DecidableEq U] (o : BoxLP.Order U)

def nodeIndex : U ⊕ U ≃ Fin (o.items.length + o.items.length) :=
  (Equiv.sumCongr o.numbering o.numbering).trans finSumFinEquiv

def arcIndex : U ⊕ U × U ≃ Fin (o.items.length + o.items.length * o.items.length) :=
  let pair := (Equiv.prodCongr o.numbering o.numbering).trans finProdFinEquiv
  (Equiv.sumCongr o.numbering pair).trans finSumFinEquiv

def dimension (k : ℕ) := (k + k) + (k + k*k)

def index : (U ⊕ U) ⊕ (U ⊕ U × U) ≃ Fin (dimension o.items.length) :=
  (Equiv.sumCongr (nodeIndex o) (arcIndex o)).trans finSumFinEquiv

theorem dimension_eq (k : ℕ) : dimension k = k*k + 3*k := by
  unfold dimension
  omega

theorem dimension_le {V : Type} [DecidableEq V] [Fintype V] (o : BoxLP.Order V)
    (A : Finset V) :
    dimension (o.restrict A).items.length ≤ Fintype.card V ^ 2 + 3 * Fintype.card V := by
  rw [dimension_eq,BoxLP.Order.length,Fintype.card_coe,Nat.pow_two]
  have h := card_le_univ A
  exact Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul_left _ h)

end Assignment
end ATSP.Runtime
