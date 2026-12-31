/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Shortest
public import ATSP.Runtime.EulerCopies
import Mathlib.Data.List.MinMax

/-! # Explicit records for the shortest directed connectors used at gates -/

@[expose] public section
namespace ATSP.Runtime.EulerPaths
open Network Paths

variable {V A : Type*}

abbrev Matrix (A : Type*) := List ((A × A) × ℚ)

def entries (f : V ↪ A) (order : List V) (x : Amount V) : Matrix A :=
  order.flatMap fun i => order.map fun j => ((f i,f j),x (i,j))

def value [DecidableEq A] (l : Matrix A) (p : A × A) : ℚ := (l.lookup p).getD 0

def fee [DecidableEq A] (l : Matrix A) (i j : A) := value l (i,j)

theorem read_list [DecidableEq A] {l : Matrix A} {p : A × A} {q : ℚ}
    (h : (p,q) ∈ l) (hu : ∀ t, (p,t) ∈ l → t = q) : l.lookup p = some q := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases a with ⟨i,t⟩
    rw [List.lookup_cons]
    by_cases he : p = i
    · subst i
      rw [hu t List.mem_cons_self]
      simp
    · have h' := (List.mem_cons.mp h).resolve_left (fun g => he (congrArg Prod.fst g))
      rw [show (p == i) = false from by simpa using he]
      exact ih h' (fun u hh => hu u (List.mem_cons_of_mem _ hh))

variable [DecidableEq A]

theorem value_entries {order : List V} (full : ∀ v, v ∈ order) (f : V ↪ A)
    (x : Amount V) (i j : V) :
    value (entries f order x) (f i,f j) = x (i,j) := by
  have hh : ((f i,f j),x (i,j)) ∈ entries f order x :=
    List.mem_flatMap.mpr ⟨i,full i,List.mem_map.mpr ⟨j,full j,rfl⟩⟩
  have hu (q : ℚ) (h : ((f i,f j),q) ∈ entries f order x) : q = x (i,j) := by
    obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b,_,he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq,f.injective.eq_iff] at he
    rw [← he.1.1,← he.1.2,he.2]
  rw [value,read_list hh hu]
  rfl

theorem charges (M : Matrix A) (s : A) (xs : List A) :
    ((EulerStack.arcs s xs).map (value M)).sum = charge (fee M) s xs := by
  induction xs generalizing s with
  | nil => simp [EulerStack.arcs,charge]
  | cons v xs ih =>
    change (((s,v)::EulerStack.arcs v xs).map _).sum = _
    rw [List.map_cons,List.sum_cons,ih,charge]
    rfl

omit [DecidableEq A] in
theorem minimum (c : A → ℚ) (l : List A) : l.argmax (fun a => -c a) = choose c l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.argmax_cons,choose,ih]
    cases choose c l with
    | none => rfl
    | some b =>
      dsimp only
      simp only [neg_le_neg_iff,lt_iff_not_ge,ite_not]

variable {x : Amount A} {c : A → A → ℚ} {D : Finset A} {t : A} {k : ℕ} {L : List A}

theorem contained {p : A × List A} (h : p ∈ table x D t c L k) :
    p.1 ∈ L ∧ p.2 ⊆ L := by
  induction k generalizing p with
  | zero => simp [table] at h
  | succ k ih =>
    obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp h
    obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨hu,?_⟩
    rcases (option_iff.mp (valid _ hm)).2 with ⟨_,rfl⟩|⟨v,q,hq,_,rfl⟩
    · exact List.nil_subset _
    · have hv := ih hq
      exact List.cons_subset.mpr hv

def search (order : List A) (X : Matrix A) (region : List A) (C : Matrix A) (s t : A) (k : ℕ) :=
  choose (charge (fee C) s) (row s (table (value X) region.toFinset t (fee C) order k))

end ATSP.Runtime.EulerPaths
