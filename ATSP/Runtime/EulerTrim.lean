/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerMarks
public import ATSP.Runtime.Direct

/-! # Exact agreement with the expansion and trimming rules of the ledger -/

@[expose] public section
namespace ATSP.Runtime.EulerPaths
open Network Paths
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A]
    {x : Amount V} {c : V → V → ℚ} {D : Finset V}
    {X C : Matrix A} {region : List A} {f : V ↪ A}

theorem stitch (order : List V) (x : Amount V) (D : Finset V) (c : V → V → ℚ)
    (s t : V) (R : Finset V) (l : List V) :
    (EulerStack.arcs s (marks R l ++ [t])).flatMap
      (fun p => Expand.leg order x D c p.1 p.2) = Decision.trim order x D c t R s l := by
  induction l generalizing R s with
  | nil => simp [marks,first,EulerStack.arcs,Expand.leg,Decision.trim]
  | cons i l ih =>
    rw [marks_cons,Decision.trim]
    by_cases h : i ∈ R
    · rw [ite_eq_left h,ite_eq_left h,List.cons_append]
      change (List.cons (s,i) (EulerStack.arcs i (marks (R.erase i) l ++ [t]))).flatMap _ = _
      rw [List.flatMap_cons,ih]
      rfl
    · rw [ite_eq_right h,ite_eq_right h,ih]

theorem connect_eq (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ region ↔ i ∈ D) (hc : ∀ i j, fee C (f i) (f j) = c i j)
    (order : List V) (s t : V) :
    connect (order.map f) X region C (Fintype.card V) (f s) (f t) =
      (Expand.leg order x D c s t).map f := by
  rw [connect,search_eq hx hr hc,Expand.leg]
  cases shortest order x D c s t <;> rfl

theorem patch_eq (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ region ↔ i ∈ D) (hc : ∀ i j, fee C (f i) (f j) = c i j)
    (order : List V) (s t : V) (trail : List V) :
    patch (order.map f) X region C (Fintype.card V) (f s) (f t) (trail.map f) =
      (Decision.trim order x D c t Finset.univ s trail).map f := by
  rw [patch,first_map,← stitch,marks_all]
  rw [show (first trail).map f ++ [f t] = (first trail ++ [t]).map f from by simp,
    EulerStack.arcs_map,List.flatMap_map,List.map_flatMap]
  apply congrArg (fun g => (EulerStack.arcs s (first trail ++ [t])).flatMap g)
  funext p
  exact connect_eq hx hr hc order p.1 p.2

theorem link_eq (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ region ↔ i ∈ D) (hc : ∀ i j, fee C (f i) (f j) = c i j)
    (order : List V) (i j : V) (trail : List V) (s t : V) (host : Bool) :
    link (order.map f) X region C (Fintype.card V) (f i) (f j) (trail.map f) (f s) (f t) host =
      (Expand.expand order x D c i j trail s t host).map f := by
  cases host <;> simp only [link,Expand.expand,Bool.false_eq_true,ite_false,ite_true,
    connect_eq hx hr hc,← List.map_append,patch_eq hx hr hc]

end ATSP.Runtime.EulerPaths
