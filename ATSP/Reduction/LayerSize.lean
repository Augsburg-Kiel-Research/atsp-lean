/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Step

/-!
# Number of candidates in one round

For fixed width b this is polynomial in the known path's length.
The result counts the explicitly generated candidates. It does not estimate
the bit complexity of operating on a rational cost.
-/

@[expose] public section
namespace ATSP.Reduction

theorem flatMap_bound {A B : Type*} {l : List A} {f : A → List B} {n : ℕ}
    (h : ∀ i ∈ l, (f i).length ≤ n) : (l.flatMap f).length ≤ l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih h.2) h.1

def profileBound (n b : ℕ) := ((n+1)^2+1)^b * (n^2+1)^b

def spliceBound (b : ℕ) := (b+b).factorial * 2^(b+b)

variable {V : Type*} [DecidableEq V] {c : DirectedMetric V}
    {solve : Finset V → V → List V} {n b : ℕ} {l : List V}

theorem graft_bound {a d : Entry V} (ha : a ∈ table c solve (states l b) n)
    (hd : d ∈ table c solve (states l b) n) :
    (graft a d).length ≤ spliceBound b := by
  have hw (e : Entry V) (he : e ∈ table c solve (states l b) n) : e.walks.length ≤ b := by
    simpa [Entry.key,ports] using states_width (table_fits he).1
  have h := Nat.add_le_add (hw a ha) (hw d hd)
  rw [graft,List.length_map,splice_count]
  exact Nat.mul_le_mul (Nat.factorial_le h) (Nat.pow_le_pow_right (by decide) h)

theorem candidate_bound :
    (leaves solve (states l b) ++ layer (table c solve (states l b) n)).length ≤
      profileBound l.length b + (profileBound l.length b)^2*spliceBound b := by
  let old := table c solve (states l b) n
  have hl : old.length ≤ profileBound l.length b := table_length.trans (states_bound l b)
  rw [List.length_append,leaves,List.length_map,pow_two,layer]
  refine Nat.add_le_add (states_bound _ _) ?_
  apply le_trans _ (Nat.mul_le_mul_right (spliceBound b) (Nat.mul_le_mul hl hl))
  rw [Nat.mul_assoc]
  exact flatMap_bound fun _ ha => flatMap_bound fun _ hd => graft_bound ha hd

end ATSP.Reduction
