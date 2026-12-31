/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeWiringTable
public import ATSP.Runtime.EulerOpen

/-! # The spliced solution gives exactly the input of the open Euler machine -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Wiring

namespace Scene

variable {A B : Type} (z : Scene A B)

abbrev parts : z.J → Return.Record (Fin z.q.n) :=
  Return.read z.q.C z.q.P z.q.L (Sparse.edge z.q.p {z.q.s,z.q.t})
    (z.regional (z.solution ∘ Sum.inl))
abbrev r : z.J := Return.closing z.q.C z.q.crossings
abbrev input := EulerStack.openInput (vertex z.q.n) z.q.L z.q.s z.q.t
  z.labels.dedup z.r z.solution z.parts
def segment (i : z.J) := (z.label i,partCode (z.parts i))
def visits (i : z.J) : EulerStack.Row ℕ := (omitClosing z.solution z.r i,partCode (z.parts i))

theorem segment_inj : Function.Injective z.segment :=
  fun _ _ h => z.label_inj (congrArg Prod.fst h)

theorem input_eq :
    (z.q.L.map (vertex z.q.n),z.q.s.val,z.q.t.val,z.q.s.val,[],
      z.labels.dedup.map z.visits) = z.input := by
  simp only [input,EulerStack.openInput,EulerStack.encode,EulerStack.rows,List.map_map]
  rfl

theorem output_eq : EulerStack.execute z.input = z.output.map (vertex z.q.n) := by
  have h : z.C.Rounding z.solution := by
    rw [← z.solution_eq]
    exact (Flow.solved _ _).rounded
  have le (i : z.J) (_ : i ≠ z.r) (_ : (z.parts i).2 ≠ []) :
      z.solution i ≤ (EulerStack.limit (Fintype.card (Fin z.q.n)) : ℚ) := by
    rw [Fintype.card_fin]
    exact (h.range i).2.trans (z.upper i)
  have he : z.labels.dedup.toFinset = z.labels.toFinset := by simp
  rw [input,EulerStack.open_eq (vertex z.q.n) z.q.s z.q.t z.parts z.r
    (order := z.q.L) (ids := z.labels.dedup) (z := z.solution) z.q.full
    (List.nodup_dedup _) h.integral le]
  unfold EulerStack.openAmount
  rw [he]
  rfl

end Scene

theorem zip_scan {Ω R A B : Type} [Code R] [Code A] [Code B] {e : Ω → R}
    {I : Ω → Type} {l : ∀ t, List (I t)} {a : ∀ t, I t → A} {b : ∀ t, I t → B}
    (h : Scan e l a) (g : Scan e l b) : Scan e l (fun t i => (a t i,b t i)) := by
  apply (Runs.zip h g).congr
  intro t
  induction l t with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.zip_cons_cons,ih]

end Wiring

end ATSP.Runtime.ReturnTime
