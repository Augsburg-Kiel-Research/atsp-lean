/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeDistance

/-! # Interval normalization on optional vertices with a bounded sweep state -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine Paths EulerPaths

abbrev HasShores {Ω : Type} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (A : ∀ u, List (Finset (V (n u)))) :=
  Scan e A (fun u => pack (vertex (n u)))

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L l : ∀ u, List (V (n u))} {x : ∀ u, Amount (V (n u))}
    {D : ∀ u, Finset (V (n u))} {A : ∀ u, List (Finset (V (n u)))}
    {s : ∀ u, V (n u)}

theorem sort_time (ha : HasShores e A) :
    HasShores e (fun u => orderShores (A u)) := by
  have item : HasVertices (read A e (fun u => pack (vertex (n u)))) (fun t => t.item) :=
    Runs.item _ _ _
  apply (ha.sort (fun _ S => (S.card : ℚ)) item.card.cast).congr
  intro u
  simp [orderShores]

theorem single_time (ho : Scan e L (fun u => vertex (n u))) (hx : HasGraph e x)
    (hd : HasVertices e D) (hs : Runs e (fun u => vertex (n u) (s u)))
    (hl : Scan e l (fun u => vertex (n u))) :
    Scan e (fun u => single_interval (L u) (x u) (D u) (s u) (l u))
      (fun u => vertex (n u)) := by
  have hn := hx.fst.plus (.const 1)
  apply (repair_time ho (primal_time hn hx.snd) hd hn hs hl.reverse).congr
  intro u
  have h := repair_eq (f := vertex (n u)) (x := x u) (D := D u)
    (grid_flow (x u)) (packed_mem (vertex (n u)) (D u)) (L u) (s u) (l u).reverse
  rw [Fintype.card_option,Fintype.card_fin] at h
  exact h

theorem sweep_time (ho : Scan e L (fun u => vertex (n u))) (hx : HasGraph e x)
    (hd : HasVertices e D) (hs : Runs e (fun u => vertex (n u) (s u)))
    (hl : Scan e l (fun u => vertex (n u))) (ha : HasShores e A) :
    Scan e (fun u => sweep (L u) (x u) (D u) (s u) (l u) (A u))
      (fun u => vertex (n u)) := by
  let r := fun u => (A u).reverse
  let st := fun u (q : List (Finset (V (n u)))) =>
    (sweep (L u) (x u) (D u) (s u) (l u) q.reverse).map (vertex (n u))
  let z := stepInput r e (fun u => pack (vertex (n u))) st
  have hn := hx.fst.plus (.const 1)
  have size := ((Scan.count hl).plus ((Scan.count ha).times hn)).times
    (((Runs.const 2).times hn).plus (.const 1))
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
      rw [Fintype.card_option,Fintype.card_fin,List.length_reverse] at len
      have le : q.length ≤ (A u).length := by simpa [r] using hq.length_le
      exact bits_map (len.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))
        (fun i _ => by rw [bits_nat]; rw [← equiv_val]; exact (equiv _ i).isLt.le)
  simpa only [st,r,List.reverse_reverse] using final

theorem normalize_time (ho : Scan e L (fun u => vertex (n u))) (hx : HasGraph e x)
    (hd : HasVertices e D) (hs : Runs e (fun u => vertex (n u) (s u)))
    (hl : Scan e l (fun u => vertex (n u))) (ha : HasShores e A) :
    Scan e (fun u => normalize (L u) (x u) (D u) (A u) (s u) (l u))
      (fun u => vertex (n u)) :=
  (prune_time hs (sweep_time ho hx hd hs hl (sort_time ha))).congr
    (fun u => prune_map (vertex (n u)) _ _)

end ATSP.Runtime.OptionTape
