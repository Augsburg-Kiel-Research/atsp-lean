/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Assignment
public import ATSP.Runtime.AssignmentReadRows
public import ATSP.Runtime.AssignmentTourOrder
public import ATSP.Runtime.FlowSolver
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Minimum-cost perfect matching, including diagonal edges

Each vertex on the right returns one unit to its left copy. The identity
assignment is a feasible starting point even on a singleton or empty set.
A zero/one cost detects whether a prescribed relation contains a bijection.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Match
open Finset Network

variable {U : Type} [Fintype U] [DecidableEq U]

def assignment (g : U → U) : U ⊕ U × U → ℚ :=
  Sum.elim (fun _ => 1) fun e => if g e.1 = e.2 then 1 else 0

theorem balanced {g : U → U} (hg : Function.Bijective g) :
    Circulation Assignment.edge (assignment g) := by
  apply Assignment.balanced (fun _ => rfl)
  · intro i
    simp [assignment]
  · intro j
    let σ := Equiv.ofBijective g hg
    change (∑ i, if σ i = j then (1 : ℚ) else 0) = 1
    simp [← σ.eq_symm_apply]

omit [Fintype U] in
theorem within (g : U → U) (e : U ⊕ U × U) :
    (Assignment.low e : ℚ) ≤ assignment g e ∧ assignment g e ≤ (1 : ℤ) := by
  rcases e with i|⟨i,j⟩
  · simp [Assignment.low,assignment]
  · by_cases eq : g i = j <;> simp [Assignment.low,assignment,eq]

def circuit (d : U → U → ℚ) : Circuit (U ⊕ U) (U ⊕ U × U) where
  edge := Assignment.edge
  low := Assignment.low
  high := fun _ => 1
  toll := Sum.elim (fun _ => 0) (fun e => d e.1 e.2)
  mass := assignment id
  range := within id
  low_nn := by rintro (i|e) <;> simp [Assignment.low]
  balanced := balanced Function.bijective_id

variable (d : U → U → ℚ)

theorem bill (z : U ⊕ U × U → ℚ) :
    (circuit d).bill z = ∑ i, ∑ j, d i j * z (.inr (i,j)) := by
  simp [Circuit.bill,Fintype.sum_sum_type,Fintype.sum_prod_type,circuit]

theorem encode (g : U → U) (hg : Function.Bijective g) :
    (circuit d).Rounding (assignment g) ∧ (circuit d).bill (assignment g) = ∑ i, d i (g i) := by
  refine ⟨⟨balanced hg,within g,?_⟩,?_⟩
  · rintro (i|⟨i,j⟩)
    · exact ⟨1,by simp [assignment]⟩
    · by_cases eq : g i = j
      · exact ⟨1,by simp [assignment,eq]⟩
      · exact ⟨0,by simp [assignment,eq]⟩
  · rw [bill]
    simp [assignment,mul_ite]

theorem circuit_bits {k : ℕ} (width : ∀ i j, (d i j).num.natAbs ≤ 2^k ∧ (d i j).den ≤ 2^k) :
    Flow.Bits (circuit d) k := by
  have one : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
  refine ⟨fun _ => one,?_,?_⟩
  · rintro (i|⟨i,j⟩)
    · exact Nat.zero_le _
    · exact (width i j).1
  · rintro (i|⟨i,j⟩)
    · exact one
    · exact (width i j).2

variable {d} {z : U ⊕ U × U → ℚ}

theorem decode (hz : (circuit d).Rounding z) :
    (∀ i, Assignment.single (fun j => z (.inr (i,j)))) ∧
    (∀ j, Assignment.single (fun i => z (.inr (i,j)))) := by
  have fixed (i : U) : z (.inl i) = 1 := by
    have hh := hz.range (.inl i)
    simp [circuit,Assignment.low] at hh
    exact le_antisymm hh.2 hh.1
  have binary (i j : U) : z (.inr (i,j)) = 0 ∨ z (.inr (i,j)) = 1 := by
    have hu := (hz.range (.inr (i,j))).2
    simp [circuit] at hu
    obtain ⟨k,hk⟩ := hz.integral (.inr (i,j))
    rw [hk] at hu ⊢
    have hn : k ≤ 1 := by exact_mod_cast hu
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp
  have cons (π : U ⊕ U → ℚ) : net Assignment.edge z π = 0 := hz.conserved π
  constructor
  · intro i
    refine ⟨?_,binary i⟩
    have he := cons (Sum.elim (fun k => if k = i then 1 else 0) (fun _ => 0))
    rw [Assignment.net_eq] at he
    apply sub_eq_zero.mp
    simpa [fixed,mul_ite] using he
  · intro j
    refine ⟨?_,fun i => binary i j⟩
    have he := cons (Sum.elim (fun _ => 0) (fun k => if k = j then 1 else 0))
    rw [Assignment.net_eq] at he
    symm
    apply sub_eq_zero.mp
    simpa [fixed,mul_ite] using he

variable (L : List U) (full : ∀ i, i ∈ L) (d : U → U → ℚ)

/-- Use a single minimum-cost flow on a numbered bipartite graph. -/
def solve : U → U :=
  let o := BoxLP.Order.ofList L full
  let z := Flow.solve (circuit d) (Assignment.index o)
  fun i => Assignment.scan o (fun j => z (.inr (i,j))) i

theorem solve_spec :
    Function.Bijective (solve L full d) ∧ ∀ g : U → U, Function.Bijective g →
      ∑ i, d i (solve L full d i) ≤ ∑ i, d i (g i) := by
  let o := BoxLP.Order.ofList L full
  let z := Flow.solve (circuit d) (Assignment.index o)
  have hz : Flow.Optimal (circuit d) z := Flow.solved _ _
  have ok := decode hz.rounded
  let p := Assignment.readMatrix o (fun i j => z (.inr (i,j))) ok.1 ok.2
  refine ⟨p.bijective,?_⟩
  intro g hg
  have cost : ∑ i, d i (solve L full d i) = (circuit d).bill z := by
    rw [bill]
    exact Assignment.read_cost o (a := fun i j => z (.inr (i,j))) ok.1 ok.2 d
  rw [cost,← (encode d g hg).2]
  exact hz.minimum _ (encode d g hg).1

variable (R : U → U → Prop) [DecidableRel R]

def penalty (i j : U) : ℚ := if R i j then 0 else 1

theorem permitted (hex : ∃ g : U → U, Function.Bijective g ∧ ∀ i, R i (g i)) :
    Function.Bijective (solve L full (penalty R)) ∧ ∀ i, R i (solve L full (penalty R) i) := by
  obtain ⟨g,bg,rg⟩ := hex
  obtain ⟨bij,least⟩ := solve_spec L full (penalty R)
  have bound := least g bg
  have zero : ∑ i, penalty R i (g i) = 0 := by simp [penalty,rg]
  rw [zero] at bound
  refine ⟨bij,fun i => ?_⟩
  have nn (j) (_ : j ∈ (univ : Finset U)) : 0 ≤ penalty R j (solve L full (penalty R) j) := by
    unfold penalty
    split <;> simp
  have le := (single_le_sum nn (mem_univ i)).trans bound
  by_contra hn
  simp [penalty,hn] at le
  exact not_le_of_gt zero_lt_one le

end ATSP.Runtime.Match
