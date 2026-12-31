/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Split.Cover
public import ATSP.Path.Boundary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Assignment prices with an entry and an exit

The exterior symbol is zero. Its entry and exit labels are chosen separately
in the reduced assignment problem. The interior labels are the other symbols.
Their locations need not be distinct.
-/

@[expose] public section
namespace ATSP.Path
open Finset

variable {n : ℕ}

private theorem signed_assignment (w : Fin n → Fin n → ℚ) (hn : 2 ≤ n)
    (h : ∀ σ : Equiv.Perm (Fin n), (∀ i, σ i ≠ i) → 0 ≤ ∑ i, w i (σ i)) :
    ∃ a b : Fin n → ℚ, (∀ i j, i ≠ j → a i + b j ≤ w i j) ∧
      0 ≤ (∑ i, a i) + ∑ j, b j := by
  have ne : (univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0,by omega⟩,⟨0,by omega⟩),mem_univ _⟩
  obtain ⟨e,_,he⟩ := exists_min_image univ (fun ij => w ij.1 ij.2) ne
  let k := w e.1 e.2
  obtain ⟨σ,a,b,hs,_,hd,eq⟩ := Cover.off_diagonal (fun i j => w i j - k)
    (fun i j => sub_nonneg.mpr (he (i,j) (mem_univ _))) hn
  refine ⟨fun i => a i + k, b, fun i j hne => ?_, ?_⟩
  · linarith [hd i j hne]
  · rw [sum_sub_distrib] at eq
    rw [sum_add_distrib]
    linarith [h σ hs]

variable {V E F : Type*} [Fintype E] [Fintype F] [NeZero n]

/-- Row zero starts at the entry. Column zero ends at the exit.
Only off-diagonal entries are used. -/
def transition (d : DirectedMetric V) (z : Fin n → V) (u v : V)
    (i j : Fin n) : ℚ :=
  if i = 0 then d.cost u (z j)
  else if j = 0 then d.cost (z i) v else d.cost (z i) (z j)

theorem transition_nonneg (d : DirectedMetric V) (z : Fin n → V) (u v : V)
    (i j : Fin n) : 0 ≤ transition d z u v i j := by
  unfold transition
  split
  · exact d.nonneg _ _
  · split <;> exact d.nonneg _ _

def tourCost (d : DirectedMetric V) (z : Fin n → V) (u v : V) (σ : Equiv.Perm (Fin n)) : ℚ :=
  ∑ i, transition d z u v i (σ i)

/-- The three families of dual assignment inequalities, with prices α and
β on the two prescribed marginals. -/
structure PortPrices (P : Ports V E) (Q : Ports V F) (d : DirectedMetric V) (z : Fin n → V)
    (α : E → ℚ) (β : F → ℚ) (a b : Fin n → ℚ) : Prop where
  internal : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → a i + b j ≤ d.cost (z i) (z j)
  entry : ∀ e j, j ≠ 0 → a 0 + α e + b j ≤ d.cost (P.loc e) (z j)
  exit : ∀ i f, i ≠ 0 → a i + b 0 + β f ≤ d.cost (z i) (Q.loc f)
  value : 0 ≤ (∑ i, a i) + ∑ j, b j

/-- Each permutation uses row zero once and column zero once. Thus the
reduced assignment can take the least-cost entry and exit independently,
even though the resulting permutation can depend on both labels. -/
theorem exists_portPrices (P : Ports V E) (Q : Ports V F) (d : DirectedMetric V)
    (z : Fin n → V) (hn : 2 ≤ n) (α : E → ℚ) (β : F → ℚ)
    (dual : ∀ e f, ∀ σ : Equiv.Perm (Fin n), (∀ i, σ i ≠ i) →
      α e + β f ≤ tourCost d z (P.loc e) (Q.loc f) σ) :
    ∃ a b, PortPrices P Q d z α β a b := by
  have : Nonempty E := P.nonempty
  have : Nonempty F := Q.nonempty
  choose entry _ hE using fun j => exists_min_image univ
    (fun e => d.cost (P.loc e) (z j) - α e) univ_nonempty
  choose exit _ hF using fun i => exists_min_image univ
    (fun f => d.cost (z i) (Q.loc f) - β f) univ_nonempty
  let w (i j : Fin n) :=
    if i = 0 then d.cost (P.loc (entry j)) (z j) - α (entry j)
    else if j = 0 then d.cost (z i) (Q.loc (exit i)) - β (exit i) else d.cost (z i) (z j)
  have hlo (σ : Equiv.Perm (Fin n)) (hs : ∀ i, σ i ≠ i) : 0 ≤ ∑ i, w i (σ i) := by
    let e := entry (σ 0)
    let f := exit (σ.symm 0)
    have hzero : (0 : Fin n) ≠ σ.symm 0 := fun h =>
      hs 0 ((congrArg σ h).trans (σ.apply_symm_apply _))
    have hi (i : Fin n) :
        w i (σ i) = transition d z (P.loc e) (Q.loc f) i (σ i) -
          (if i = 0 then α e else 0) - (if i = σ.symm 0 then β f else 0) := by
      by_cases h : i = 0
      · subst i
        simp [e,w,transition,hzero]
      by_cases h' : i = σ.symm 0
      · subst i
        simp [w,transition,h,f]
      have hne : σ i ≠ 0 := fun he => h' (σ.eq_symm_apply.mpr he)
      simp [w,transition,h,h',hne]
    have h := dual e f σ hs
    unfold tourCost at h
    simp only [hi,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
    linarith
  obtain ⟨a,b,hdual,hvalue⟩ := signed_assignment w hn hlo
  refine ⟨a,b,?_,?_,?_,hvalue⟩
  · intro i j hi hj hij
    simpa [w,hi,hj] using hdual i j hij
  · intro e j hj
    have h := (hdual 0 j (Ne.symm hj)).trans (show w 0 j ≤ d.cost (P.loc e) (z j) - α e
      from hE j e (mem_univ _))
    linarith
  · intro i f hi
    have h := hdual i 0 hi
    simp only [w,hi,ite_false,ite_true] at h
    linarith [hF i f (mem_univ _)]

end ATSP.Path
