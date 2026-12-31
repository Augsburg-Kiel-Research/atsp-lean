/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Machine.RuntimeMenu

/-! # Ordered products and first successful entries on tapes -/

@[expose] public section
namespace ATSP.Machine.Scan

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {I J : Ω → Type} {e : Ω → R} {l : ∀ x, List (I x)} {r : ∀ x, List (J x)}
    {a : ∀ x, I x → A} {b : ∀ x, J x → B}

theorem product (h : Scan e l a) (k : Scan e r b) :
    Scan e (fun x => (l x).product (r x)) (fun x p => (a x p.1,b x p.2)) := by
  have hk : Scan (read l e a) (fun u => r u.w) (fun u => b u.w) := k.capture
  have hi := Runs.item l e a
  have hf := h.flatMap (fun x i => (r x).map fun j => (a x i,b x j))
    (hk.map (fun u j => (a u.w u.item,b u.w j)) (hi.capture.pair (Runs.item _ _ _)))
  apply hf.congr
  intro x
  simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]

theorem present (h : Scan e l a) :
    Runs e (fun x => (l x).head?.isSome) := by
  apply ((Runs.const 0).ltN h.count).congr
  intro x
  cases l x <;> simp

theorem first (h : Scan e l a) (d : A) {i : ∀ x, I x}
    (hi : ∀ x, (l x).head? = some (i x)) :
    Runs e (fun x => a x (i x)) := by
  apply (Runs.headD h (.const d)).congr
  intro x
  have hu := hi x
  change ((l x).map (a x)).headD d = _
  generalize l x = v at hu ⊢
  cases v with
  | nil => contradiction
  | cons j u =>
    rw [show j = i x from Option.some.inj hu]
    rfl

end ATSP.Machine.Scan
