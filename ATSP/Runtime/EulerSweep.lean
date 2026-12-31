/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerInterval
public import ATSP.Runtime.EulerSparse
public import ATSP.Runtime.EulerPrune
public import ATSP.Runtime.ReachTime

/-!
# A uniform machine for the normalization sweep

On arbitrary inputs each shore can add at most one shortest walk. This
gives a polynomial bound on all live lists without using the laminarity
or connectivity assumptions required for the geometric invariant.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1500000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Pricing Paths

section
variable {V : Type} [DecidableEq V] [Fintype V] (L : List V) (x : Amount V)
    (D : Finset V) (s t : V) (l : List V)

theorem inside_size :
    (toInside L x D t s l).length ≤ l.length + Fintype.card V := by
  induction l generalizing s with
  | nil => simp [toInside]
  | cons i l ih =>
    rw [toInside]
    split
    · cases h : shortest L x D (fun _ _ => 0) s t with
      | none => simp
      | some m => exact (shortest_route h).2.le.trans (Nat.le_add_left _ _)
    · simpa only [List.length_cons,Nat.succ_add] using Nat.succ_le_succ (ih i)

theorem repair_size :
    (repairReverse L x D s l).length ≤ l.length + Fintype.card V := by
  induction l with
  | nil => simp [repairReverse]
  | cons i l ih =>
    rw [repairReverse]
    split
    · simpa using inside_size L x D s i (l.reverse ++ [i])
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega

theorem sweep_size (A : List (Finset V)) :
    (sweep L x D s l A).length ≤ l.length + A.length * Fintype.card V := by
  induction A with
  | nil => simp [sweep]
  | cons S A ih =>
    have h := repair_size L x S s (sweep L x D s l A).reverse
    rw [List.length_reverse] at h
    rw [sweep,List.length_cons,Nat.succ_mul]
    dsimp only [single_interval]
    split <;> omega
end

abbrev HasShores {Ω : Type*} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (A : ∀ u, List (Finset (Fin (n u)))) :=
  Scan e A (fun u => pack (vertex (n u)))

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L l : ∀ u, List (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {D : ∀ u, Finset (Fin (n u))} {A : ∀ u, List (Finset (Fin (n u)))}
    {s : ∀ u, Fin (n u)}

theorem sort_time (ha : HasShores e A) :
    HasShores e (fun u => orderShores (A u)) := by
  have item : HasVertices (read A e (fun u => pack (vertex (n u)))) (fun t => t.item) :=
    Runs.item _ _ _
  apply (ha.sort (fun _ S => (S.card : ℚ)) item.card.cast).congr
  intro u
  simp [orderShores]

theorem single_time (ho : Scan e L (fun u => vertex (n u))) (hx : Reach.HasGraph e x)
    (hd : HasVertices e D) (hs : Runs e (fun u => (s u).val))
    (hl : Scan e l (fun u => vertex (n u))) :
    Scan e (fun u => single_interval (L u) (x u) (D u) (s u) (l u))
      (fun u => vertex (n u)) := by
  apply (repair_time ho (primal_time hx.fst hx.snd) hd hx.fst hs hl.reverse).congr
  intro u
  have h := repair_eq (f := vertex (n u)) (x := x u) (D := D u)
    (grid_primal (x u)) (packed_mem (vertex (n u)) (D u)) (L u) (s u) (l u).reverse
  rw [Fintype.card_fin] at h
  exact h

theorem sweep_time (ho : Scan e L (fun u => vertex (n u))) (hx : Reach.HasGraph e x)
    (hd : HasVertices e D) (hs : Runs e (fun u => (s u).val))
    (hl : Scan e l (fun u => vertex (n u))) (ha : HasShores e A) :
    Scan e (fun u => sweep (L u) (x u) (D u) (s u) (l u) (A u))
      (fun u => vertex (n u)) := by
  let r := fun u => (A u).reverse
  let st := fun u (q : List (Finset (Fin (n u)))) =>
    (sweep (L u) (x u) (D u) (s u) (l u) q.reverse).map (vertex (n u))
  let z := stepInput r e (fun u => pack (vertex (n u))) st
  have size := ((Scan.count hl).plus ((Scan.count ha).times hx.fst)).times
    (((Runs.const 2).times hx.fst).plus (.const 1))
  have final : Runs e (fun u => st u (r u)) := by
    refine ha.reverse.fold st hl ?_ size.bound ?_
    · have h : Runs z (fun t => st t.w t.seen) := Runs.before
      have i : HasVertices z (fun t => t.item) := Runs.current
      have d : HasVertices z (fun t => D t.w) := hd.prior
      have path := single_time (e := z) (L := fun t => L t.w) (x := fun t => x t.w)
        (D := fun t => t.item) (s := fun t => s t.w)
        (l := fun t => sweep (L t.w) (x t.w) (D t.w) (s t.w) (l t.w) t.seen.reverse)
        ho.prior hx.prior i hs.prior h
      apply ((i.subset d).branch path h).congr
      intro t
      simp only [st,List.reverse_append,List.reverse_singleton,List.singleton_append,sweep]
      split <;> rfl
    · intro u q hq
      have len := sweep_size (L u) (x u) (D u) (s u) (l u) q.reverse
      rw [Fintype.card_fin,List.length_reverse] at len
      have le : q.length ≤ (A u).length := by simpa [r] using hq.length_le
      exact bits_map (len.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))
        (fun i _ => by rw [bits_nat]; exact i.isLt.le)
  simpa only [st,r,List.reverse_reverse] using final

theorem normalize_time (ho : Scan e L (fun u => vertex (n u))) (hx : Reach.HasGraph e x)
    (hd : HasVertices e D) (hs : Runs e (fun u => (s u).val))
    (hl : Scan e l (fun u => vertex (n u))) (ha : HasShores e A) :
    Scan e (fun u => normalize (L u) (x u) (D u) (A u) (s u) (l u))
      (fun u => vertex (n u)) :=
  (prune_time hs (sweep_time ho hx hd hs hl (sort_time ha))).congr
    (fun u => prune_map (vertex (n u)) _ _)

end ATSP.Runtime.EulerPaths
