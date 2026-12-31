/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.Marks
public import ATSP.LP.Laminar
public import ATSP.Path.SupportWalk
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Interval paths in a laminar support

For each strongly connected shore, count runs of vertices inside it. If a
walk has more than one run, replace a subwalk leaving the shore and returning
to it by an internal support walk. This cannot increase entries into any
disjoint or containing shore. Enforce the interval property from larger
shores to smaller ones. Including singleton shores permits splitting paths
at every internal vertex.
-/

@[expose] public section
namespace ATSP.Cover.Interval

open Finset Path Network

variable {V : Type*} {x : Amount V} {s t u v : V} {l m : List V}

theorem split_walk (h : SupportWalk x s t l) (hu : u ∈ s :: l) :
    ∃ a b, l = a ++ b ∧ SupportWalk x s u a ∧ SupportWalk x u t b := by
  induction l generalizing s with
  | nil =>
    have he : u = s := by simpa using hu
    subst u
    exact ⟨[], [], rfl, by simp [SupportWalk, finish], h⟩
  | cons v l ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨[], _, rfl, by simp [SupportWalk, finish], h⟩
    obtain ⟨hh,ht⟩ := List.isChain_cons_cons.mp h.1
    obtain ⟨a,b,he,ha,hb⟩ := ih (s := v) ⟨ht,h.2⟩ hu
    exact ⟨v :: a,b,congrArg (v :: ·) he,⟨List.isChain_cons_cons.mpr ⟨hh,ha.1⟩,ha.2⟩,hb⟩

theorem last_mem (h : SupportWalk x s t l) : t ∈ s :: l := by
  induction l generalizing s with
  | nil =>
    have he : s = t := h.2
    exact List.mem_cons.mpr (.inl he.symm)
  | cons v l ih =>
    exact List.mem_cons_of_mem _ (ih (s := v) ⟨(List.isChain_cons_cons.mp h.1).2,h.2⟩)

variable [DecidableEq V] {R T : Finset V}

def flag (R : Finset V) (s : V) : ℕ := if s ∈ R then 1 else 0

def entries (R : Finset V) : V → List V → ℕ
  | _, [] => 0
  | a, b :: bs => (if b ∈ R ∧ a ∉ R then 1 else 0) + entries R b bs

def Valid (R : Finset V) (s : V) (l : List V) : Prop := flag R s + entries R s l ≤ 1

theorem entries_append (R : Finset V) (h : SupportWalk x s t l) (m : List V) :
    entries R s (l ++ m) = entries R s l + entries R t m := by
  induction l generalizing s with
  | nil =>
    have he : s = t := h.2
    simp [he,entries]
  | cons v l ih =>
    have h' : SupportWalk x v t l := ⟨(List.isChain_cons_cons.mp h.1).2,h.2⟩
    simp only [List.cons_append,entries,ih h',Nat.add_assoc]

private theorem monotone_step (R : Finset V) (s t : V) (l : List V) :
    flag R t + entries R t l ≤ flag R s + entries R s (t :: l) := by
  unfold flag
  rw [entries]
  split_ifs <;> first | omega | grind

theorem seen (hu : u ∈ s :: l) (hr : u ∈ R) : 1 ≤ flag R s + entries R s l := by
  induction l generalizing s with
  | nil =>
    have he : u = s := by simpa using hu
    simp [flag,← he,hr,entries]
  | cons v l ih =>
    rcases List.mem_cons.mp hu with rfl | hm
    · simp [flag,hr]
    · exact (ih (s := v) hm).trans (monotone_step R s v l)

theorem unseen (h : ∀ i ∈ s :: l, i ∉ R) : entries R s l = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons v l ih =>
    have hn : v ∉ R := h v (by simp)
    simp [entries, hn, ih (s := v) (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem Valid.split (h : SupportWalk x s t l) (hv : Valid R s (l ++ m)) :
    Valid R s l ∧ Valid R t m := by
  unfold Valid at *
  rw [entries_append R h] at hv
  refine ⟨by omega, ?_⟩
  by_cases ht : t ∈ R
  · have hpos := seen (last_mem h) ht
    rw [flag, ite_eq_left ht]
    omega
  · rw [flag, ite_eq_right ht]
    omega

/-- Two pieces of a path satisfying the singleton condition cannot both
contain that singleton, except at their junction. -/
theorem exclusive (h : SupportWalk x s t l) (hv : Valid {u} s (l ++ m))
    (hne : t ≠ u) (h₁ : u ∈ s :: l) (h₂ : u ∈ t :: m) : False := by
  have ha := seen h₁ (mem_singleton_self u)
  have hb := seen h₂ (mem_singleton_self u)
  rw [flag, ite_eq_right (mt mem_singleton.mp hne)] at hb
  rw [Valid, entries_append _ h] at hv
  omega

private theorem internal (hs : Prices.Strong x R) (hu : u ∈ R) (hv : v ∈ R) :
    ∃ a, SupportWalk x u v a ∧ ∀ T : Finset V, R ⊆ T ∨ Disjoint R T → entries T u a = 0 := by
  have path := hs u hu v hv
  clear hv
  induction path with
  | refl => exact ⟨[], by simp [SupportWalk, finish], fun _ _ => rfl⟩
  | @tail b v _ he ih =>
    obtain ⟨a,ha,ht⟩ := ih
    obtain ⟨hb,hv,hbv⟩ := he
    have last : SupportWalk x b v [v] := by simp [SupportWalk,finish,hbv]
    refine ⟨a ++ [v], ha.append last, fun T hT => ?_⟩
    rw [entries_append T ha, ht T hT]
    rcases hT with sub | dis
    · simp [entries, sub hb]
    · simp [entries, disjoint_left.mp dis hv]

private theorem improve (hs : Prices.Strong x R) (h : SupportWalk x s t l)
    (bad : ¬ Valid R s l) :
    ∃ m, SupportWalk x s t m ∧ entries R s m < entries R s l ∧
      ∀ T : Finset V, R ⊆ T ∨ Disjoint R T → entries T s m ≤ entries T s l := by
  induction l generalizing s with
  | nil =>
    exfalso
    apply bad
    unfold Valid flag
    split <;> simp [entries]
  | cons v l ih =>
    obtain ⟨hsv,hchain⟩ := List.isChain_cons_cons.mp h.1
    have ht : SupportWalk x v t l := ⟨hchain,h.2⟩
    by_cases hgood : Valid R v l
    · have step : s ∈ R ∧ v ∉ R ∧ 0 < entries R v l := by
        unfold Valid flag at hgood bad
        rw [entries] at bad
        by_cases hs' : s ∈ R <;> by_cases hv' : v ∈ R <;>
          simp [hs',hv'] at hgood bad ⊢ <;> omega
      obtain ⟨hs',hv',hpos⟩ := step
      have hit : ∃ w ∈ v :: l, w ∈ R := by
        by_contra! hn
        exact hpos.ne (unseen hn).symm
      obtain ⟨w,hw,hwr⟩ := hit
      obtain ⟨a,b,he,ha,hb⟩ := split_walk ht hw
      obtain ⟨m,hm,hm0⟩ := internal hs hs' hwr
      subst l
      refine ⟨m ++ b, hm.append hb, ?_, ?_⟩
      · have ge := seen (last_mem ha) hwr
        rw [flag, ite_eq_right hv'] at ge
        rw [entries_append R hm, hm0 R (.inl (Subset.refl _)), entries, entries_append R ha]
        omega
      · intro T hT
        rw [entries_append T hm, hm0 T hT, entries, entries_append T ha]
        omega
    · obtain ⟨m,hm,he,hle⟩ := ih ht hgood
      refine ⟨v :: m, ⟨List.isChain_cons_cons.mpr ⟨hsv,hm.1⟩,hm.2⟩, ?_, fun T hT => ?_⟩
      · exact Nat.add_lt_add_left he _
      · exact Nat.add_le_add_left (hle T hT) _

/-- Resolve all interval requirements by adding an inclusion-minimal shore last. -/
theorem exists_valid (F : Finset (Finset V))
    (lam : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (strong : ∀ S ∈ F, Prices.Strong x S) (path : ∃ l, SupportWalk x s t l) :
    ∃ l, SupportWalk x s t l ∧ ∀ S ∈ F, Valid S s l := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨S,hS,hmin⟩ := exists_min_image F Finset.card hF
      let G := F.erase S
      have sub : G ⊆ F := erase_subset _ _
      have compat (T : Finset V) (hT : T ∈ G) : S ⊆ T ∨ Disjoint S T := by
        rcases lam S hS T (sub hT) with h | h | h
        · exact .inr h
        · exact .inl h
        · have lt := card_lt_card (show T ⊂ S from
            ⟨h,fun le => (mem_erase.mp hT).1 (Subset.antisymm h le)⟩)
          exact (lt.not_ge (hmin T (sub hT))).elim
      obtain ⟨a,ha,ga⟩ := ih G (erase_ssubset hS)
        (fun i hi j hj => lam i (sub hi) j (sub hj)) (fun i hi => strong i (sub hi))
      let P (k : ℕ) := ∃ l, SupportWalk x s t l ∧ (∀ T ∈ G, Valid T s l) ∧ entries S s l = k
      have hp : ∃ k, P k := ⟨_, a,ha,ga,rfl⟩
      obtain ⟨l,hl,gl,he⟩ := Nat.find_spec hp
      refine ⟨l, hl, fun T hT => ?_⟩
      by_cases h : T = S
      · subst T
        by_contra bad
        obtain ⟨m,hm,hlt,hkeep⟩ := improve (strong S hS) hl bad
        have gm : ∀ T ∈ G, Valid T s m := fun T ht =>
          (Nat.add_le_add_left (hkeep T (compat T ht)) _).trans (gl T ht)
        exact (Nat.find_min' hp (m := entries S s m) ⟨m,hm,gm,rfl⟩).not_gt (hlt.trans_eq he)
      · exact gl T (mem_erase.mpr ⟨h,hT⟩)
    · obtain ⟨a,ha⟩ := path
      exact ⟨a,ha,fun T hT => (hF ⟨T,hT⟩).elim⟩

end ATSP.Cover.Interval
