/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Adaptive
public import ATSP.Runtime.BoxSizeBatch

/-! # Binary widths of all stored splits

Each stored flow comes from a query against the original amounts.
The bound is independent of the order in which the blocks open,
including runs with simultaneous price thresholds.
-/

set_option synthInstance.maxSize 16384
@[expose] public section
namespace ATSP.Runtime.Process
open Finset Deletion
open ATSP.Runtime.Compact (Bits)
variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {B S : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {A : Finset (Finset V)}
    {pick : Picker V} {L : List V} {n k : ℕ} {f : Fin n → Node x Y}

def splitLength (v k : ℕ) := BoxLP.outputLength (2*v^2+v) (v*v) (k+1)

theorem split_bits (E : BoxLP.Enumeration) (hx : ∀ a, Bits (x a) k) (S W : Finset V) (a : V × V) :
    Bits (SplitLP.atVisit (BoxLP.solver E) x S W a) (splitLength (Fintype.card V) k) := by
  rw [SplitLP.atVisit]
  cases he : SplitLP.run (BoxLP.solver E) x (level W) (W \ S) with
  | none => exact Bits.zero _
  | some z =>
    have hh := BoxLP.solver_common E
      (fun i e => (SplitLP.matrix_bits (N := W \ S) i e).mono (Nat.zero_le _))
      (SplitLP.rhs_bits (level W) (Optimize.width_bits x)) he
    rw [SplitLP.size,Fintype.card_prod] at hh
    exact (hh.mono (BoxLP.outputLength_mono (Optimize.width_bound hx))).bits a

theorem record_bits (E : BoxLP.Enumeration) (hx : ∀ a, Bits (x a) k)
    {φ : Flow V} (hs : ∀ W a, Bits (φ W a) (splitLength (Fintype.card V) k))
    {ok : Flags V} {r : Record V} (hr : r ∈ execute (BoxLP.solver E) L x A pick n S φ ok)
    (a : V × V) : Bits (r.lower a) (splitLength (Fintype.card V) k) := by
  induction n generalizing S φ ok with
  | zero => simp [execute] at hr
  | succ n ih =>
    rw [execute] at hr
    split at hr
    · simp at hr
    split at hr
    · simp at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact hs _ _
    · refine ih (fun W e => ?_) hr
      unfold extend
      split
      · exact hs _ _
      · exact split_bits E hx _ _ _

theorem run_bits (E : BoxLP.Enumeration) (hx : ∀ a, Bits (x a) k)
    {F : Control f S} (he : run (BoxLP.solver E) L x A pick S = records F) (i : Fin n)
    (a : V × V) : Bits (F.lower i a) (splitLength (Fintype.card V) k) := by
  let r : Record V := ⟨(f i).prior,(f i).zone,F.W i,F.lower i,((f i).i,(f i).j,(f i).l)⟩
  have hr : r ∈ run (BoxLP.solver E) L x A pick S := by
    rw [he,records,List.mem_ofFn]
    exact ⟨i,rfl⟩
  exact record_bits E hx (split_bits E hx S) hr a

def afterLength (v k : ℕ) :=
  let m := k + splitLength v k
  m + Optimize.responseLength v m + 1

theorem after_bits (E : BoxLP.Enumeration) (hx : ∀ a, Bits (x a) k)
    {F : Control f S} (he : run (BoxLP.solver E) L x A pick S = records F) (i : Fin n)
    (a : V × V) : Bits ((Optimize.adjusted (BoxLP.solver E) (BoxLP.correct E) F).lower i a)
      (afterLength (Fintype.card V) k) :=
  Optimize.adjusted_bits (k := k + splitLength (Fintype.card V) k) E F
    (fun e => (hx e).mono (Nat.le_add_right _ _))
    (fun j e => (run_bits E hx he j e).mono (Nat.le_add_left _ _)) i a

end ATSP.Runtime.Process
