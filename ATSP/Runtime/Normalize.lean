/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Shortest
import Mathlib.Tactic.Linarith

/-! # Computing single-interval support paths

Each repair replaces the portion between the first and last visits of a
shore by an internal support path. A zero-cost invocation of the support
path algorithm suffices. Sorting the input shores by cardinality makes it
possible to process the ancestors before their descendants. Finally we
remove repeated vertices without adding any entries.
-/

@[expose] public section
namespace ATSP.Runtime.Paths
open Finset Path Network Prices

variable {V : Type*} [DecidableEq V] {s t : V} {x : Amount V}
    {S D : Finset V} {L l : List V}

def suffixAfter (s : V) : List V → Option (List V)
  | [] => none
  | i :: l => if i = s then some l else suffixAfter s l

theorem suffixAfter_none (h : suffixAfter s l = none) : s ∉ l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [suffixAfter] at h
    split at h
    · contradiction
    · next hn => simp [Ne.symm hn,ih h]

theorem suffixAfter_some {m : List V} (h : suffixAfter s l = some m) :
    ∃ a, l = a ++ s :: m := by
  induction l with
  | nil => cases h
  | cons i l ih =>
    rw [suffixAfter] at h
    split at h
    · next e => exact ⟨[],by rw [e,Option.some.inj h]; rfl⟩
    · obtain ⟨a,ha⟩ := ih h
      exact ⟨i :: a,by rw [ha]; rfl⟩

/-- Process the suffix first and skip the closed prefix if the start
vertex occurs again. -/
def prune (s : V) : List V → List V
  | [] => []
  | i :: l =>
    let m := i :: prune i l
    (suffixAfter s m).getD m

theorem prune_spec (h : Route x D s t l) :
    Route x D s t (prune s l) ∧ (s :: prune s l).Nodup ∧
      ∀ S, entries S s (prune s l) ≤ entries S s l := by
  induction l generalizing s with
  | nil => exact ⟨h,List.nodup_singleton _,fun _ => le_rfl⟩
  | cons i l ih =>
    obtain ⟨hm,nd,hs⟩ := ih h.tail
    have le (S) : entries S s (i :: prune i l) ≤ entries S s (i :: l) :=
      add_le_add_right (hs S) _
    have full := hm.cons h.start h.walk.1.rel
    rw [prune]
    dsimp only
    cases he : suffixAfter s (i :: prune i l) with
    | none => exact ⟨full,List.nodup_cons.mpr ⟨suffixAfter_none he,nd⟩,le⟩
    | some b =>
      obtain ⟨a,ha⟩ := suffixAfter_some he
      have nd' : (s :: b).Nodup := by rw [ha] at nd; exact nd.of_append_right
      have hf : Route x D s t ((a ++ [s]) ++ b) := by
        rw [← List.append_cons,← ha]
        exact full
      obtain ⟨u,hu,hb⟩ := hf.split
      have eq : u = s := by
        have hlast := hu.last
        rw [← List.cons_append,List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        exact (Option.some.inj hlast).symm
      subst u
      refine ⟨hb,nd',fun S => le_trans ?_ (le S)⟩
      rw [ha,List.append_cons,entries_append _ hu]
      exact le_add_of_nonneg_left (entries_nonneg _ _ _)

variable [Fintype V]

/-- An internal path can be found with the zero objective. -/
theorem zero_path (full : ∀ i, i ∈ L) (hs : Strong x S) (hi : s ∈ S) (ht : t ∈ S) :
    ∃ m, shortest L x S (fun _ _ => 0) s t = some m ∧
      Route x S s t m ∧ m.length < Fintype.card V := by
  obtain ⟨p,hp⟩ := route_of_reach hi (hs _ hi _ ht)
  obtain ⟨q,hq,nd,_⟩ := hp.prune
  obtain ⟨u,hu,_⟩ := optimal (c := fun _ _ => 0) full hq nd.length_le_card
  obtain ⟨m,hm,_⟩ := best (charge (fun _ _ => 0) s) (row_mem.mpr hu)
  exact ⟨m,hm,shortest_route hm⟩

def toInside (L : List V) (x : Amount V) (S : Finset V) (t s : V) : List V → List V
  | [] => []
  | i :: l => if s ∈ S then (shortest L x S (fun _ _ => 0) s t).getD []
    else i :: toInside L x S t i l

def Repair (x : Amount V) (D S : Finset V) (s t : V) (l m : List V) : Prop :=
  Route x D s t m ∧ Once S s m ∧ m.length ≤ l.length + Fintype.card V ∧
    ∀ T, Disjoint S T ∨ S ⊆ T → entries T s m ≤ entries T s l

theorem toInside_spec (full : ∀ i, i ∈ L) (hs : Strong x S) (sub : S ⊆ D)
    (h : Route x D s t l) (ht : t ∈ S) : Repair x D S s t l (toInside L x S t s l) := by
  induction l generalizing s with
  | nil => exact ⟨h,by unfold Once entries; rw [toInside,Network.charge]; split <;> simp,
      Nat.zero_le _,fun _ _ => le_rfl⟩
  | cons i l ih =>
    rw [toInside]
    split
    · next hi =>
      obtain ⟨m,he,hm,len⟩ := zero_path full hs hi ht
      rw [he]
      refine ⟨hm.mono sub,?_,len.le.trans (Nat.le_add_left _ _),fun T hT => ?_⟩
      · change Once S s m
        rw [Once,entries_zero hm (Or.inr Subset.rfl),ite_eq_left hi]
      · change entries T s m ≤ _
        rw [entries_zero hm hT]
        exact entries_nonneg _ _ _
    · next h₀ =>
      obtain ⟨hm,ho,len,hT⟩ := ih h.tail
      refine ⟨hm.cons h.start h.walk.1.rel,?_,?_,fun T hh => add_le_add_right (hT T hh) _⟩
      · unfold Once at ho ⊢
        rw [entries_cons]
        by_cases hi : i ∈ S <;> simp [enters,h₀,hi] at ho ⊢ <;> linarith
      · simp only [List.length_cons]; omega

/-- Search from the end for the last vertex of the shore. -/
def repairReverse (L : List V) (x : Amount V) (S : Finset V) (s : V) : List V → List V
  | [] => []
  | i :: r => if i ∈ S then toInside L x S i s (r.reverse ++ [i])
    else repairReverse L x S s r ++ [i]

def single_interval (L : List V) (x : Amount V) (S : Finset V) (s : V) (l : List V) :=
  repairReverse L x S s l.reverse

theorem single_interval_spec (full : ∀ i, i ∈ L) (hs : Strong x S) (sub : S ⊆ D)
    (h : Route x D s t l) : Repair x D S s t l (single_interval L x S s l) := by
  induction l using List.reverseRecOn generalizing t with
  | nil => exact ⟨h,by change Once S s []; unfold Once entries; rw [Network.charge]; split <;> simp,
      Nat.zero_le _,fun _ _ => le_rfl⟩
  | append_singleton l i ih =>
    obtain ⟨j,hj,hij⟩ := h.split
    have e : i = t := hij.walk.2
    subst i
    simp only [single_interval,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,repairReverse,List.reverse_reverse]
    split
    · next ht => exact toInside_spec full hs sub h ht
    · next ht =>
      obtain ⟨hm,ho,len,hT⟩ := ih hj
      change Repair x D S s t _ (single_interval L x S s l ++ [t])
      refine ⟨hm.append hij,?_,?_,fun T hh => ?_⟩
      · rw [Once,entries_append _ hm]
        have he : entries S j [t] = 0 := by simp [entries,Network.charge,enters,ht]
        rw [he,add_zero]
        exact ho
      · simp only [List.length_append]; omega
      · rw [entries_append _ hm,entries_append _ hj]
        exact add_le_add_left (hT T hh) _


/-- The input to this right fold lists smaller shores first. A shore
disjoint from or containing the whole region needs no repair. -/
def sweep (L : List V) (x : Amount V) (D : Finset V) (s : V) (l : List V) :
    List (Finset V) → List V
  | [] => l
  | S :: A =>
    let m := sweep L x D s l A
    if S ⊆ D then single_interval L x S s m else m

variable {A : List (Finset V)}

theorem sweep_spec (full : ∀ i, i ∈ L)
    (lam : ∀ S ∈ A, ∀ T ∈ A, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (strong : ∀ S ∈ A, Strong x S)
    (allowed : ∀ S ∈ A, Disjoint D S ∨ S ⊆ D ∨ D ⊆ S)
    (sorted : A.Pairwise (fun S T => S.card ≤ T.card)) (h : Route x D s t l) :
    Route x D s t (sweep L x D s l A) ∧
      (sweep L x D s l A).length ≤ l.length + A.length * Fintype.card V ∧
      ∀ S ∈ A, Once S s (sweep L x D s l A) := by
  induction A with
  | nil => exact ⟨h,by simp [sweep],by simp⟩
  | cons S A ih =>
    have mem {T} (hT : T ∈ A) := List.mem_cons_of_mem S hT
    obtain ⟨hcard,hord⟩ := List.pairwise_cons.mp sorted
    obtain ⟨hm,len,ho⟩ := ih (fun U hu T ht => lam U (mem hu) T (mem ht))
      (fun U hu => strong U (mem hu)) (fun U hu => allowed U (mem hu)) hord
    rw [sweep]
    dsimp only
    split
    · next sub =>
      obtain ⟨hp,once,bound,noMore⟩ :=
        single_interval_spec full (strong S List.mem_cons_self) sub hm
      refine ⟨hp,?_,fun T ht => ?_⟩
      · rw [List.length_cons,Nat.succ_mul]
        omega
      rcases List.mem_cons.mp ht with rfl|ht
      · exact once
      refine (noMore _ ?_).trans (ho T ht)
      rcases lam S List.mem_cons_self T (mem ht) with hd|hd|hd
      · exact Or.inl hd
      · exact Or.inr hd
      · exact Or.inr (eq_of_subset_of_card_le hd (hcard T ht)).symm.subset
    · next sub =>
      refine ⟨hm,?_,fun T ht => ?_⟩
      · rw [List.length_cons,Nat.succ_mul]
        omega
      rcases List.mem_cons.mp ht with rfl|ht
      · have hd : Disjoint D T ∨ D ⊆ T :=
          (allowed T List.mem_cons_self).imp_right (fun v => v.resolve_left sub)
        rw [Once,entries_zero hm hd]
        split <;> simp
      · exact ho T ht

def orderShores (A : List (Finset V)) := A.mergeSort (fun S T => decide (S.card ≤ T.card))

omit [Fintype V] [DecidableEq V] in
theorem sorted_shores (A : List (Finset V)) :
    (orderShores A).Pairwise (fun S T => S.card ≤ T.card) := by
  have hh := List.pairwise_mergeSort (le := fun S T : Finset V => decide (S.card ≤ T.card))
    (fun _ _ _ a b => decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b)))
    (fun S T => by simp [Nat.le_total S.card T.card]) A
  simpa only [orderShores,decide_eq_true_eq] using hh

def normalize (L : List V) (x : Amount V) (D : Finset V) (A : List (Finset V))
    (s : V) (l : List V) := prune s (sweep L x D s l (orderShores A))

theorem normalize_spec (full : ∀ i, i ∈ L)
    (lam : ∀ S ∈ A, ∀ T ∈ A, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (strong : ∀ S ∈ A, Strong x S)
    (allowed : ∀ S ∈ A, Disjoint D S ∨ S ⊆ D ∨ D ⊆ S)
    (h : Route x D s t l) :
    Route x D s t (normalize L x D A s l) ∧
    (s :: normalize L x D A s l).Nodup ∧ (normalize L x D A s l).length < Fintype.card V ∧
    ∀ S ∈ A, Once S s (normalize L x D A s l) := by
  have mem (S : Finset V) : S ∈ orderShores A ↔ S ∈ A := List.mem_mergeSort
  obtain ⟨hm,_,ho⟩ := sweep_spec full (fun U hu T ht => lam U ((mem U).mp hu) T ((mem T).mp ht))
    (fun U hu => strong U ((mem U).mp hu)) (fun U hu => allowed U ((mem U).mp hu))
    (sorted_shores A) h
  obtain ⟨hp,nd,le⟩ := prune_spec hm
  exact ⟨hp,nd,nd.length_le_card,fun S hS => (le S).trans (ho S ((mem S).mpr hS))⟩

end ATSP.Runtime.Paths
