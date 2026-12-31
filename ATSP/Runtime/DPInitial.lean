/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPTable

/-! # Initial ordering on binary costs

The preference relation need not be transitive. Two right-to-left scans
implement insertion and orientation in the order used in the proof. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))} {a : ∀ x, Fin (n x)}
    {l : ∀ x, List (Fin (n x))}

theorem place_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (ha : Runs e (fun x => (a x).val)) (hl : Runs e (fun x => (l x).map Fin.val)) :
    Runs e (fun x => (place (c x) (a x) (l x)).map Fin.val) := by
  let r := fun x => (l x).reverse
  let s := fun x (u : List (Fin (n x))) =>
    (u.reverse.map Fin.val,(place (c x) (a x) u.reverse).map Fin.val)
  let z := stepInput r e (fun _ => Fin.val) s
  have hh : Scan e l (fun _ => Fin.val) := hl
  have b := ((Runs.const 2).times hn).plus (.const 1)
  have size := (((Runs.const 2).times ((Scan.count hh).times b)).plus (.const 1)).plus
    (((Scan.count hh).plus (.const 1)).times b)
  have final : Runs e (fun x => s x (r x)) := by
    refine hh.reverse.fold s ((Runs.const []).pair ha.single) ?_ size.bound ?_
    · have h : Runs z (fun t => s t.w t.seen) := Runs.before
      have i : Runs z (fun t => t.item.val) := Runs.current
      have u : Runs z (fun t => (a t.w).val) := ha.prior
      have cmp := (matrix_read hn.prior hc.prior u i).le (matrix_read hn.prior hc.prior i u)
      have v := i.cons h.fst
      apply (v.pair (cmp.branch (u.cons v) (i.cons h.snd))).congr
      intro t
      simp only [s,List.reverse_append,List.reverse_singleton,List.singleton_append,
        place,List.map_cons]
      split <;> rfl
    · intro x u hu
      have h : u.reverse.length ≤ (l x).length := by simpa [r] using hu.length_le
      unfold s
      rw [bits_pair]
      refine Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (vertices_bits _ h)))
        (vertices_bits _ ?_)
      rw [(place_perm _ _ _).length_eq,List.length_cons]
      exact Nat.succ_le_succ h
  exact final.snd.congr fun _ => by simp only [s,r,List.reverse_reverse]

theorem orient_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hl : Runs e (fun x => (l x).map Fin.val)) :
    Runs e (fun x => (orient (c x) (l x)).map Fin.val) := by
  let r := fun x => (l x).reverse
  let s := fun x (u : List (Fin (n x))) => (orient (c x) u.reverse).map Fin.val
  let z := stepInput r e (fun _ => Fin.val) s
  have hh : Scan e l (fun _ => Fin.val) := hl
  have size := (Scan.count hh).times (((Runs.const 2).times hn).plus (.const 1))
  have final : Runs e (fun x => s x (r x)) := by
    refine hh.reverse.fold s (.const []) ?_ size.bound ?_
    · have h : Runs z (fun t => s t.w t.seen) := Runs.before
      have i : Runs z (fun t => t.item.val) := Runs.current
      apply (place_time hn.prior hc.prior i
        (l := fun t => orient (c t.w) t.seen.reverse) h).congr
      intro t
      simp only [s,List.reverse_append,List.reverse_singleton,List.singleton_append,orient]
    · intro x u hu
      apply vertices_bits
      rw [(orient_perm _ _).length_eq]
      simpa [r] using hu.length_le
  exact final.congr fun _ => by simp only [s,r,List.reverse_reverse]

theorem initial_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    {s t : ∀ x, Fin (n x)}
    (hs : Runs e (fun x => (s x).val)) (ht : Runs e (fun x => (t x).val)) :
    Runs e (fun x => (initial (c x) (s x) (t x) (List.finRange (n x))).map Fin.val) :=
  orient_time hn hc (short hs ht (fin_range hn))

end ATSP.Runtime.DP
