/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerPaths

/-! # Exact shortest support walks on injectively named vertices -/

@[expose] public section
namespace ATSP.Runtime.EulerPaths
open Network Paths
variable {V A : Type*}

def bindRow (f : V ↪ A) (p : V × List V) := (f p.1,p.2.map f)

theorem choose_map {a : V → ℚ} {b : A → ℚ} {f : V → A} (h : ∀ i, b (f i) = a i)
    (xs : List V) : choose b (xs.map f) = (choose a xs).map f := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [List.map_cons,choose,choose,ih]
    cases choose a xs with
    | none => rfl
    | some v => simp [h]; split <;> rfl

variable [DecidableEq A] [DecidableEq V] {x : Amount V} {c : V → V → ℚ}
    {X C : Matrix A} {D : Finset V} {region : List A} {f : V ↪ A}

omit [DecidableEq V] in
theorem fee_map (hc : ∀ i j, fee C (f i) (f j) = c i j) (s : V) (xs : List V) :
    charge (fee C) (f s) (xs.map f) = charge c s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons u l ih => rw [List.map_cons,charge,charge,hc,ih]

theorem options_map (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ region ↔ i ∈ D) (s t : V) (T : Table V) :
    options (value X) region.toFinset (f t) (T.map (bindRow f)) (f s) =
      (options x D t T s).map (List.map f) := by
  by_cases hs : s ∈ D
  · simp only [options,List.mem_toFinset,hr,hs,ite_true,f.injective.eq_iff,List.map_append,
      List.filterMap_map,List.map_filterMap]
    apply congrArg₂ List.append
    · split <;> rfl
    · apply congrArg (fun g => T.filterMap g)
      funext p
      simp only [Function.comp_def,bindRow,hx]
      split <;> rfl
  · simp [options,hr,hs]

theorem table_map (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ region ↔ i ∈ D) (hc : ∀ i j, fee C (f i) (f j) = c i j)
    (t : V) (order : List V) (k : ℕ) :
    table (value X) region.toFinset (f t) (fee C) (order.map f) k =
      (table x D t c order k).map (bindRow f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [table,table,ih,extend,extend,List.filterMap_map,List.map_filterMap]
    apply congrArg (fun g => order.filterMap g)
    funext s
    simp only [Function.comp_def,options_map hx hr,choose_map (fee_map hc s)]
    cases choose (charge c s) (options x D t (table x D t c order k) s) <;> rfl

theorem row_map (f : V ↪ A) (s : V) (T : Table V) :
    row (f s) (T.map (bindRow f)) = (row s T).map (List.map f) := by
  rw [row,row,List.filterMap_map,List.map_filterMap]
  apply congrArg (fun g => T.filterMap g)
  funext p
  simp only [Function.comp_def,bindRow,f.injective.eq_iff]
  split <;> rfl

variable [Fintype V]

theorem search_eq (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ region ↔ i ∈ D) (hc : ∀ i j, fee C (f i) (f j) = c i j)
    (order : List V) (s t : V) :
    search (order.map f) X region C (f s) (f t) (Fintype.card V) =
      (shortest order x D c s t).map (List.map f) := by
  rw [search,table_map hx hr hc,row_map,choose_map (fee_map hc s)]
  rfl

theorem search_entries {order : List V} (ho : ∀ i, i ∈ order) (f : V ↪ A)
    (hr : ∀ i, f i ∈ region ↔ i ∈ D) (x : Amount V) (c : V → V → ℚ) (s t : V) :
    search (order.map f) (entries f order x) region
      (entries f order (Function.uncurry c)) (f s) (f t) (Fintype.card V) =
      (shortest order x D c s t).map (List.map f) :=
  search_eq (value_entries ho f x) hr (value_entries ho f (Function.uncurry c)) order s t

end ATSP.Runtime.EulerPaths
