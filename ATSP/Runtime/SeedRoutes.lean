/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.NormalizeBlocks
public import ATSP.Cover.Routes
public import Mathlib.Data.List.Infix
import Mathlib.Data.List.Chain

/-! # The finite list of interval paths used for the enlarged tour seed

Compute one interval path per ordered pair of vertices from the positive
levels of the compact prices and the singletons. Including each nonempty
contiguous sublist makes this family closed under splitting at an internal
vertex. The combinatorial marking argument therefore applies to this
particular list, including any ties in the normalized path calculation.
-/

@[expose] public section
namespace ATSP.Runtime.SeedRoutes
open Finset ATSP.Path Network Prices Prices.Compact Cover.Interval

variable {V : Type*} {u v w : V} {l m L : List V}

def asWalk : List V → Option (V × List V)
  | [] => none
  | s :: a => some (s,a)

theorem asWalk_eq : asWalk m = some (u,l) ↔ m = u :: l := by
  cases m <;> simp [asWalk]

/-- Every nonempty contiguous sublist, with the first vertex separated. -/
def pieces (m : List V) : List (V × List V) :=
  m.tails.flatMap fun q => q.inits.filterMap asWalk

theorem mem_pieces : (u,l) ∈ pieces m ↔ u :: l <:+: m := by
  simp only [pieces,List.mem_flatMap,List.mem_tails,List.mem_filterMap,List.mem_inits,
    asWalk_eq,exists_eq_right,List.infix_iff_prefix_suffix,and_comm]

private theorem flat_bound {I J : Type*} (vs : List I) (f : I → List J)
    {k : ℕ} (size : ∀ i ∈ vs, (f i).length ≤ k) :
    (vs.flatMap f).length ≤ vs.length * k := by
  induction vs with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun j hj => size j (List.mem_cons_of_mem _ hj)))
      (size i List.mem_cons_self)

theorem pieces_size (m : List V) : (pieces m).length ≤ (m.length + 1)^2 := by
  rw [pow_two,← List.length_tails m]
  apply flat_bound
  intro q hq
  refine (List.length_filterMap_le _ _).trans ?_
  rw [List.length_inits,List.length_tails]
  exact Nat.succ_le_succ ((List.mem_tails _ _).mp hq).isInfix.length_le

variable [DecidableEq V] [Fintype V] {x : Amount V} {p : Point V} {B : Finset V}
    {π : V → ℚ} {c : DirectedMetric V}

def shores (p : Point V) (B : Finset V) (L : List V) : List (Finset V) :=
  Paths.positiveList L p B ++ L.map fun i => {i}

theorem mem_shores (full : ∀ i, i ∈ L) {R : Finset V} :
    R ∈ shores p B L ↔ R ∈ family (prices p B) := by
  simp only [shores,List.mem_append,Paths.positiveList_mem full,List.mem_map,full,
    true_and,mem_family,and_comm]

def vertices (x : Amount V) (p : Point V) (B : Finset V) (L : List V)
    (s t : V) : List V :=
  s :: Paths.normalize L x univ (shores p B L) s
    ((Paths.shortest L x univ (fun _ _ => 0) s t).getD [])

def routes (x : Amount V) (p : Point V) (B : Finset V) (L : List V) : List (V × List V) :=
  (L.product L).flatMap fun a => pieces (vertices x p B L a.1 a.2)

omit [Fintype V] in
private theorem entries_cast (R : Finset V) (s : V) (a : List V) :
    (Cover.Interval.entries R s a : ℚ) = Path.entries R s a := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih =>
    simp [Cover.Interval.entries,Path.entries_cons,enters,ih]

omit [Fintype V] in
private theorem valid_of_once {R : Finset V} (ho : Once R u l) : Valid R u l := by
  rw [Once,← entries_cast] at ho
  by_cases hu : u ∈ R
  · rw [ite_eq_left hu] at ho
    have hz : Cover.Interval.entries R u l ≤ 0 := by exact_mod_cast ho
    simp [Valid,flag,hu,Nat.eq_zero_of_le_zero hz]
  · rw [ite_eq_right hu] at ho
    simp only [Valid,flag,ite_eq_right hu,zero_add]
    exact_mod_cast ho

private theorem strong (hx : TourFeasible x) : Strong x univ := by
  intro s _ t _
  exact Relation.ReflTransGen.mono (fun _ _ e => ⟨mem_univ _,mem_univ _,e⟩) s t (reachable hx s t)

theorem vertices_spec (full : ∀ i, i ∈ L) (hx : TourFeasible x)
    (h : Prices.System 0 (arcCost c) x (prices p B) π) (s t : V) :
    ∃ a, vertices x p B L s t = s :: a ∧ SupportWalk x s t a ∧
      (∀ R ∈ family (prices p B), Valid R s a) ∧ a.length < Fintype.card V := by
  have lam : ∀ U ∈ shores p B L, ∀ T ∈ shores p B L, Disjoint U T ∨ U ⊆ T ∨ T ⊆ U := by
    intro U hu T ht
    rcases mem_family.mp ((mem_shores full).mp hu) with ⟨i,hi,rfl⟩ | ⟨i,rfl⟩
    · rcases mem_family.mp ((mem_shores full).mp ht) with ⟨j,hj,rfl⟩ | ⟨j,rfl⟩
      · exact h.laminar _ _ hi hj
      · by_cases hm : j ∈ i.val
        · exact .inr (.inr (singleton_subset_iff.mpr hm))
        · exact .inl (disjoint_singleton_right.mpr hm)
    · by_cases hm : i ∈ T
      · exact .inr (.inl (singleton_subset_iff.mpr hm))
      · exact .inl (disjoint_singleton_left.mpr hm)
  have connected : ∀ U ∈ shores p B L, Strong x U := by
    intro U hu
    rcases mem_family.mp ((mem_shores full).mp hu) with ⟨i,hi,rfl⟩ | ⟨i,rfl⟩
    · exact h.strong _ hi
    · intro a ha b hb
      rw [mem_singleton.mp ha,mem_singleton.mp hb]
  obtain ⟨a,he,ha,_⟩ := Paths.zero_path full (strong hx) (mem_univ s) (mem_univ t)
  obtain ⟨hr,_,len,ho⟩ := Paths.normalize_spec full lam connected
    (fun U _ => .inr (.inl (subset_univ U))) ha
  rw [vertices,he,Option.getD_some]
  exact ⟨_,rfl,hr.walk,fun R hR => valid_of_once (ho R ((mem_shores full).mpr hR)),len⟩

theorem size (full : ∀ i, i ∈ L) (hx : TourFeasible x)
    (h : Prices.System 0 (arcCost c) x (prices p B) π) :
    (routes x p B L).length ≤ L.length ^ 2 * (Fintype.card V + 1)^2 := by
  rw [pow_two,← List.length_product]
  apply flat_bound
  rintro ⟨s,t⟩ _
  refine (pieces_size _).trans ?_
  obtain ⟨a,he,_,_,len⟩ := vertices_spec full hx h s t
  change (List.length (vertices x p B L s t) + 1)^2 ≤ _
  rw [he,List.length_cons]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ len) _

omit [Fintype V] [DecidableEq V] in
private theorem suffix (hw : SupportWalk x u w l) (m : List V) :
    w :: m <:+ u :: (l ++ m) := by
  induction l generalizing u with
  | nil =>
    have e : u = w := hw.2
    rw [e,List.nil_append]
  | cons i l ih =>
    rw [List.cons_append]
    exact (ih (u := i) ⟨hw.1.tail,hw.2⟩).trans (List.suffix_cons _ _)

theorem subpaths (hm : (u,l) ∈ routes x p B L) (hsub : w :: m <:+: u :: l) :
    (w,m) ∈ routes x p B L := by
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hm
  exact List.mem_flatMap.mpr ⟨a,ha,mem_pieces.mpr (hsub.trans (mem_pieces.mp hs))⟩

omit [Fintype V] in
private theorem valid_infix {R : Finset V} (hs : SupportWalk x u w l)
    (hsub : u :: l <:+: v :: m) (hv : Valid R v m) : Valid R u l := by
  obtain ⟨a,b,he⟩ := hsub
  rw [List.append_assoc,List.cons_append] at he
  induction a generalizing v m with
  | nil =>
    rw [List.nil_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact (hv.split hs).1
  | cons i a ih =>
    rw [List.cons_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    cases hrest : a ++ u :: (l ++ b) with
    | nil => simp at hrest
    | cons j q =>
      refine ih ?_ hrest
      rw [hrest] at hv
      rw [Valid,flag,Cover.Interval.entries] at hv
      rw [Valid,flag]
      by_cases hi : i ∈ R <;> by_cases hj : j ∈ R <;> simp [hi,hj] at hv ⊢ <;> omega

/-- All entries are already admissible, even before selecting a pair or triple. -/
theorem sound (full : ∀ i, i ∈ L) (hx : TourFeasible x)
    (h : Prices.System 0 (arcCost c) x (prices p B) π)
    (hm : (u,l) ∈ routes x p B L) :
    SupportWalk x u (finish u l) l ∧
      (∀ R ∈ family (prices p B), Valid R u l) ∧ l.length < Fintype.card V := by
  obtain ⟨⟨s,t⟩,_,hs⟩ := List.mem_flatMap.mp hm
  obtain ⟨a,he,ha,hv,_⟩ := vertices_spec full hx h s t
  have sub : u :: l <:+: s :: a := he ▸ mem_pieces.mp hs
  have hw : SupportWalk x u (finish u l) l := ⟨ha.1.infix sub,rfl⟩
  exact ⟨hw,fun R hR => valid_infix hw sub (hv R hR),
    (sub.nodup (Cover.Interval.nodup hx ha hv)).length_le_card⟩

theorem paths (full : ∀ i, i ∈ L) (hx : TourFeasible x)
    (h : Prices.System 0 (arcCost c) x (prices p B) π) :
    ∃ H : Cover.Marks.Paths V, H.route = (fun u v X =>
      ∃ l, (u,l) ∈ routes x p B L ∧ SupportWalk x u v l ∧
        (∀ R ∈ family (prices p B), Valid R u l) ∧ (u :: l).toFinset = X) := by
  refine ⟨⟨_,?_,?_,?_⟩,rfl⟩
  · intro s t _
    obtain ⟨a,he,ha,hv,_⟩ := vertices_spec full hx h s t
    refine ⟨_,a,List.mem_flatMap.mpr ⟨(s,t),List.mem_product.mpr ⟨full s,full t⟩,?_⟩,ha,hv,rfl⟩
    exact mem_pieces.mpr (by rw [he])
  · rintro s t _ ⟨a,_,ha,_,rfl⟩
    exact ⟨List.mem_toFinset.mpr List.mem_cons_self,List.mem_toFinset.mpr (last_mem ha)⟩
  · rintro s t i _ ⟨a,hm,ha,hv,rfl⟩ hi hsi hti
    obtain ⟨b,d,rfl,hb,hd⟩ := split_walk ha (List.mem_toFinset.mp hi)
    have left : s :: b <+: s :: (b ++ d) := ⟨d,List.cons_append⟩
    have right := suffix hb d
    refine ⟨_,_,⟨b,subpaths hm left.isInfix,hb,fun R hr => ((hv R hr).split hb).1,rfl⟩,
      ⟨d,subpaths hm right.isInfix,hd,fun R hr => ((hv R hr).split hb).2,rfl⟩,?_,?_,?_,?_⟩
    · exact fun _ hz => List.mem_toFinset.mpr (left.subset (List.mem_toFinset.mp hz))
    · exact fun _ hz => List.mem_toFinset.mpr (right.subset (List.mem_toFinset.mp hz))
    · exact fun hz => exclusive hb (hv _ (mem_family.mpr (.inr ⟨t,rfl⟩)))
        hti.symm (List.mem_toFinset.mp hz) (last_mem hd)
    · exact fun hz => exclusive hb (hv _ (mem_family.mpr (.inr ⟨s,rfl⟩)))
        hsi.symm List.mem_cons_self (List.mem_toFinset.mp hz)

end ATSP.Runtime.SeedRoutes
