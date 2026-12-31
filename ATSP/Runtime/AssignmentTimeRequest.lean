/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeNetwork

/-! # Time for building and reading an active assignment -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Halving
open ATSP.Machine Assignment Turing.MultiTapeTM

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {d : Ω → List ℚ} {L : Ω → List ℕ} {v : Ω → ℕ}

theorem entry_time (hn : Runs e n) (hd : Runs e d) (hl : Runs e L) (hv : Runs e v) :
    Runs e (fun x => entry (n x) (d x) (L x) (v x)) := by
  have k := hl.count
  have i := (hv.subN k).divN k
  have j := (hv.subN k).modN k
  have s := (hl.atIndex i).getD (.const 0)
  have t := (hl.atIndex j).getD (.const 0)
  have r := (hd.atIndex ((s.times hn).plus t)).getD (.const 0)
  have f := (i.equal j).branch (Runs.const (0:ℚ)) (.const 1)
  exact (hv.ltN k).branch ((k.plus hv).pair (hv.pair (.const (1,0,0))))
    (i.pair ((k.plus j).pair ((Runs.const 0).pair (f.pair r))))

theorem request_time (hn : Runs e n) (hd : Runs e d) (hl : Runs e L) :
    Runs e (fun x => request (n x) (d x) (L x)) := by
  have k := hl.count
  exact (k.plus k).pair ((k.plus (k.times k)).range.select
    (fun x => entry (n x) (d x) (L x)) (entry_time hn.capture hd.capture hl.capture .slot))

variable {m : ℕ} {S : Finset (Fin m)}

theorem tag_inj : Function.Injective (tag (A := S)) :=
  fun _ _ he => Subtype.ext (Fin.ext he)

theorem rank_eq (o : BoxLP.Order S) (i : S) :
    (o.items.map tag).idxOf (tag i) = o.rank i := by
  let k : Fin (o.items.map tag).length := ⟨o.rank i,by
    rw [List.length_map]; exact (o.numbering i).isLt⟩
  have he : (o.items.map tag).get k = tag i := by
    rw [List.get_eq_getElem,List.getElem_map]
    exact congrArg tag (o.numbering.symm_apply_apply i)
  rw [← he,List.get_idxOf (o.nodup.map tag_inj)]

def z (c : DirectedMetric (Fin m)) (o : BoxLP.Order S) (h : 2 ≤ S.card) (i j : S) :=
  Flow.solve (task c h) (index o) (.inr (i,j))

variable {c : ∀ x, DirectedMetric (Fin (n x))} {A : ∀ x, Finset (Fin (n x))}
    {o : ∀ x, BoxLP.Order (A x)} {i j : ∀ x, A x}

theorem z_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (ho : Scan e (fun x => (o x).items) (fun _ => tag))
    (h : ∀ x, 2 ≤ (A x).card) (hi : Runs e (fun x => tag (i x)))
    (hj : Runs e (fun x => tag (j x))) :
    Runs e (fun x => z (c x) (o x) (h x) (i x) (j x)) := by
  have a := (Runs.pair ho hi).call (ComputableInPolyTime.idxOf code)
  have b := (Runs.pair ho hj).call (ComputableInPolyTime.idxOf code)
  have k := ho.count
  apply (FlowTape.value_time (request_time hn hc ho) (k.plus (b.plus (k.times a)))).congr
  intro x
  dsimp only
  rw [request_eq _ _ (h x),rank_eq,rank_eq,← inr_number,FlowTape.value_eq]
  rfl

end ATSP.Runtime.Halving
