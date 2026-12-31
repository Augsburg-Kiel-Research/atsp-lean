/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Visits

/-! # Dynamic programming for support paths inside a given region

Fix a destination. Each round keeps one walk for each feasible starting
vertex, minimizing cost among walks with the current arc budget. The
table is a list of pairs. Each row reads the preceding table once.
-/

@[expose] public section
namespace ATSP.Runtime.Paths
open Finset Path Network

variable {α V : Type*}

def choose (c : α → ℚ) : List α → Option α
  | [] => none
  | u :: a => match choose c a with
    | none => some u
    | some v => if c u ≤ c v then some u else some v

theorem valid (c : α → ℚ) {a : List α} {u : α} (h : choose c a = some u) : u ∈ a := by
  induction a with
  | nil => cases h
  | cons v a ih =>
    rw [choose] at h
    split at h
    · exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)
    · next w he =>
      split at h
      · exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)
      · exact List.mem_cons_of_mem _ (ih (he.trans h))

theorem best (c : α → ℚ) {a : List α} {u : α} (h : u ∈ a) :
    ∃ v, choose c a = some v ∧ c v ≤ c u := by
  induction a with
  | nil => simp at h
  | cons v a ih =>
    rw [choose]
    rcases List.mem_cons.mp h with rfl|hu
    · cases choose c a with
      | none => exact ⟨_,rfl,le_rfl⟩
      | some w =>
        simp only
        split
        · exact ⟨_,rfl,le_rfl⟩
        · next h => exact ⟨_,rfl,le_of_not_ge h⟩
    · obtain ⟨w,he,hw⟩ := ih hu
      rw [he]
      simp only
      split
      · next h => exact ⟨_,rfl,h.trans hw⟩
      · exact ⟨_,rfl,hw⟩

abbrev Table (V : Type*) := List (V × List V)
variable [DecidableEq V] {x : Amount V} {s t : V} {D : Finset V}
    {L : List V} {k : ℕ} {c : V → V → ℚ}

def options (x : Amount V) (D : Finset V) (t : V) (T : Table V) (s : V) : List (List V) :=
  if s ∈ D then
    (if s = t then [[]] else []) ++
      T.filterMap (fun p => if 0 < x (s,p.1) then some (p.1 :: p.2) else none)
  else []

theorem option_iff {T : Table V} {l : List V} :
    l ∈ options x D t T s ↔ s ∈ D ∧ ((s = t ∧ l = []) ∨
      ∃ v m, (v,m) ∈ T ∧ 0 < x (s,v) ∧ v :: m = l) := by
  by_cases hs : s ∈ D
  · by_cases ht : s = t <;> simp [options,hs,ht,List.mem_filterMap,Prod.exists,ite_eq_iff]
  · simp [options,hs]

def extend (x : Amount V) (D : Finset V) (t : V) (c : V → V → ℚ) (L : List V) (T : Table V) :=
  L.filterMap fun s => (choose (charge c s) (options x D t T s)).map (fun m => (s,m))

def table (x : Amount V) (D : Finset V) (t : V) (c : V → V → ℚ) (L : List V) : ℕ → Table V
  | 0 => []
  | k+1 => extend x D t c L (table x D t c L k)

theorem table_size : (table x D t c L k).length ≤ L.length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact List.length_filterMap_le _ _

theorem sound {l : List V} (h : (s,l) ∈ table x D t c L k) :
    Route x D s t l ∧ l.length < k := by
  induction k generalizing s l with
  | zero => simp [table] at h
  | succ k ih =>
    obtain ⟨u,_,hu⟩ := List.mem_filterMap.mp h
    obtain ⟨m,hm,he⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hs,h⟩ := option_iff.mp (valid _ hm)
    rcases h with ⟨rfl,rfl⟩|⟨v,p,hp,hx,rfl⟩
    · exact ⟨⟨by simp [SupportWalk,finish],by simpa using hs⟩,Nat.zero_lt_succ _⟩
    · exact ⟨(ih hp).1.cons hs hx,Nat.succ_lt_succ (ih hp).2⟩

theorem optimal (full : ∀ i, i ∈ L) {l : List V} (h : Route x D s t l) (hk : l.length < k) :
    ∃ m, (s,m) ∈ table x D t c L k ∧ charge c s m ≤ charge c s l := by
  induction k generalizing s l with
  | zero => omega
  | succ k ih =>
    have step {p} (hp : p ∈ options x D t (table x D t c L k) s)
        (he : charge c s p ≤ charge c s l) :
        ∃ m, (s,m) ∈ table x D t c L (k+1) ∧ charge c s m ≤ charge c s l := by
      obtain ⟨m,hm,le⟩ := best (charge c s) hp
      exact ⟨m,List.mem_filterMap.mpr ⟨s,full s,by rw [hm]; rfl⟩,le.trans he⟩
    cases l with
    | nil =>
      exact step (p := []) (option_iff.mpr ⟨h.start,.inl ⟨h.walk.2,rfl⟩⟩) le_rfl
    | cons v l =>
      obtain ⟨m,hm,le⟩ := ih h.tail (Nat.lt_of_succ_lt_succ hk)
      exact step (p := v :: m) (option_iff.mpr ⟨h.start,.inr ⟨v,m,hm,h.walk.1.rel,rfl⟩⟩)
        (add_le_add_right le _)

end ATSP.Runtime.Paths
