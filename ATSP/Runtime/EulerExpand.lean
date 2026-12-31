/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSim
public import ATSP.Runtime.EulerCopies
public import ATSP.Network.Circuit

/-!
# The polynomial tape input for a seeded network traversal

Each labelled arc contributes its rational multiplicity, the name of the
starting vertex, and the list of successive destinations. The enumeration
must preserve parallel labels until each has emitted its own copies.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack
open Network Finset

variable {V U E A : Type*}

def rows (ids : List E) (z : E → ℚ) (src : E → V) (w : E → List V) : List (Row V) :=
  ids.map fun e => (z e,src e,w e)

def program [DecidableEq A] (order : List A) (s t u : A) (l : List A)
    (cap : ℕ) (entries : List (Row A)) : List A :=
  shortcut s t (run order s (pool cap u l entries))

variable [DecidableEq V]

theorem tally_append (a b : List (V × V)) (e : V × V) :
    tally (a ++ b) e = tally a e + tally b e := by
  simp [tally]

theorem tally_arcs (u : V) (l : List V) (e : V × V) :
    tally (arcs u l) e = visits u l e := by
  induction l generalizing u with
  | nil => simp [arcs,tally,visits]
  | cons v l ih =>
    change tally ((u,v)::arcs v l) e = _
    rw [visits,Pi.add_apply,← ih v]
    by_cases h : e = (u,v)
    · subst e
      simp [tally,add_comm]
    · simp [tally,h,Ne.symm h]

theorem tally_emit {q : ℚ} {u : V} {l : List V} {cap : ℕ}
    (hi : ∃ k : ℕ, q = k) (hle : l ≠ [] → q ≤ cap) (e : V × V) :
    tally (emit cap (q,u,l)) e = q * visits u l e := by
  by_cases hem : l = []
  · subst l
    simp [tally,emit,arcs,visits]
  obtain ⟨k,rfl⟩ := hi
  have hk : k ≤ cap := Nat.cast_le.mp (hle hem)
  rw [← tally_arcs]
  simp only [tally,emit,List.count_flatten,List.map_replicate,List.sum_replicate_nat,
    copies_eq hk,Nat.cast_mul]

theorem tally_rows {z : E → ℚ} {w : E → List V} {cap : ℕ} (ids : List E) (src : E → V)
    (hi : ∀ i, ∃ k : ℕ, z i = k) (hle : ∀ i, w i ≠ [] → z i ≤ cap) (e : V × V) :
    tally ((rows ids z src w).flatMap (emit cap)) e =
      (ids.map fun i => z i * visits (src i) (w i) e).sum := by
  induction ids with
  | nil => simp [rows,tally]
  | cons i ids ih =>
    change tally (emit cap (z i,src i,w i) ++ (rows ids z src w).flatMap (emit cap)) e = _
    rw [tally_append,tally_emit (hi i) (hle i),ih,List.map_cons,List.sum_cons]

variable {z : E → ℚ} {w : E → List V} {cap : ℕ}
    {ids : List E}

theorem tally_sum [DecidableEq E] (u : V) (l : List V) (src : E → V)
    (nd : ids.Nodup) (hi : ∀ i, ∃ k : ℕ, z i = k) (hle : ∀ i, w i ≠ [] → z i ≤ cap) :
    tally (pool cap u l (rows ids z src w)) =
      visits u l + fun a => ∑ i ∈ ids.toFinset, z i * visits (src i) (w i) a := by
  funext e
  rw [pool,tally_append,tally_arcs,tally_rows _ _ hi hle,← List.sum_toFinset _ nd]
  rfl

theorem program_sum [DecidableEq E] [Fintype V] [DecidableEq A] (f : V ↪ A)
    (order : List V) (s t u : V) (l : List V) (src : E → V)
    (nd : ids.Nodup) (hi : ∀ i, ∃ k : ℕ, z i = k) (hle : ∀ i, w i ≠ [] → z i ≤ cap) :
    program (order.map f) (f s) (f t) (f u) (l.map f) cap
      ((rows ids z src w).map (label f)) =
      (shortcut s t (euler order s (visits u l + fun a =>
        ∑ i ∈ ids.toFinset, z i * visits (src i) (w i) a))).map f := by
  rw [program,pool_map,run_map,shortcut_map,tally_sum _ _ _ nd hi hle]

variable [Fintype E] {C : Circuit U E}

theorem tally_pool (u : V) (l : List V) (site : U → V)
    (nd : ids.Nodup) (full : ∀ i, i ∈ ids) (hi : ∀ i, ∃ k : ℕ, z i = k)
    (hle : ∀ i, w i ≠ [] → z i ≤ cap) :
    tally (pool cap u l (rows ids z (fun i => site (C.edge i).1) w)) =
      visits u l + C.result z site w := by
  classical
  have enum : ids.toFinset = univ := Finset.eq_univ_of_forall (fun i =>
    List.mem_toFinset.mpr (full i))
  rw [tally_sum _ _ _ nd hi hle,enum]
  rfl

variable [Fintype V] [DecidableEq A]

theorem program_eq (f : V ↪ A) (order : List V) (s t u : V) (l : List V)
    (site : U → V) (nd : ids.Nodup) (full : ∀ i, i ∈ ids) (hi : ∀ i, ∃ k : ℕ, z i = k)
    (hle : ∀ i, w i ≠ [] → z i ≤ cap) :
    program (order.map f) (f s) (f t) (f u) (l.map f) cap
      ((rows ids z (fun i => site (C.edge i).1) w).map (label f)) =
      (shortcut s t (euler order s (visits u l + C.result z site w))).map f := by
  rw [program,pool_map,run_map,shortcut_map,tally_pool _ _ _ nd full hi hle]

end ATSP.Runtime.EulerStack
