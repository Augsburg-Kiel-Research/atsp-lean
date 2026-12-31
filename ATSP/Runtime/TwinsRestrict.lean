/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Twins
public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

/-! # Restriction and expansion of two internally disjoint paths

A finite set containing the endpoints of every usable arc suffices as the
vertex type of the assignment. The ambient type need not be finite.
-/

@[expose] public section
namespace ATSP.Runtime.Twins

variable {U : Type} {A : Finset U} {s t : ↥A} {R : U → U → Prop}

/-- Restore the two endpoints and forget the membership proofs. -/
def expand (s t : ↥A) (Q : Fin 2 → List ↥A) (i : Fin 2) : List U :=
  (s :: (Q i ++ [t])).map Subtype.val

variable {Q : Fin 2 → List ↥A}

theorem expand_spec (hq : Pair (fun x y : ↥A => R x.val y.val) s t Q) :
    (∀ i, (Digraph.mk R).IsDipath s.val t.val (expand s t Q i)) ∧
    Digraph.InternallyDisjoint s.val t.val (expand s t Q) := by
  constructor
  · intro i
    refine ⟨(hq.nodup i).map Subtype.val_injective,rfl,?_,(List.isChain_map _).mpr (hq.chain i)⟩
    exact List.getLast?_eq_some_iff.mpr ⟨s.val :: (Q i).map Subtype.val,by simp [expand]⟩
  · intro i j hij v hi hj
    by_cases h : v = s.val ∨ v = t.val
    · exact h
    have mem (k : Fin 2) (hv : v ∈ expand s t Q k) : ∃ x ∈ Q k, x.val = v := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (h (.inl rfl)).elim
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨_,hx,rfl⟩
      obtain rfl := List.mem_singleton.mp hx
      exact (h (.inr rfl)).elim
    obtain ⟨x,hx,rfl⟩ := mem i hi
    obtain ⟨y,hy,he⟩ := mem j hj
    obtain rfl := Subtype.ext he
    have cases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (hq.sep hx hy).elim
    · exact (hq.sep hy hx).elim

private theorem pair_of_expand
    (hp : ∀ i, (Digraph.mk R).IsDipath s.val t.val (expand s t Q i))
    (hd : Digraph.InternallyDisjoint s.val t.val (expand s t Q)) :
    Pair (fun x y : ↥A => R x.val y.val) s t Q := by
  have hn (i : Fin 2) : (s :: (Q i ++ [t])).Nodup :=
    List.Nodup.of_map Subtype.val (hp i).1
  refine ⟨fun i => (List.isChain_map _).mp (hp i).2.2.2,hn,?_⟩
  intro x hx hy
  have mem (i : Fin 2) (hi : x ∈ Q i) : x.val ∈ expand s t Q i :=
    List.mem_map.mpr ⟨x,List.mem_cons_of_mem _ (List.mem_append_left _ hi),rfl⟩
  rcases hd (show (0 : Fin 2) ≠ 1 by decide) x.val (mem 0 hx) (mem 1 hy) with hs | ht
  · have eq : x = s := Subtype.ext hs
    exact (List.nodup_cons.mp (hn 0)).1 (List.mem_append_left _ (eq ▸ hx))
  · exact (List.nodup_append.mp (hn 0).of_cons).2.2 x hx t (by simp) (Subtype.ext ht)

private theorem lift_interior (ha : ∀ a b, R a b → a ∈ A ∧ b ∈ A)
    {u v : U} {p : List U} (hc : (u :: (p ++ [v])).IsChain R) :
    ∃ q : List ↥A, q.map Subtype.val = p := by
  induction p generalizing u with
  | nil => exact ⟨[],rfl⟩
  | cons w p ih =>
    obtain ⟨he,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨q,hq⟩ := ih hc
    exact ⟨⟨w,(ha u w he).2⟩ :: q,congrArg (w :: ·) hq⟩

private theorem restrict_single (ht : s ≠ t) (ha : ∀ a b, R a b → a ∈ A ∧ b ∈ A)
    {p : List U} (hp : (Digraph.mk R).IsDipath s.val t.val p) :
    ∃ q : List ↥A, p = (s :: (q ++ [t])).map Subtype.val := by
  obtain ⟨_,hh,hl,hc⟩ := hp
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hh
  cases l with
  | nil =>
    exact (ht (Subtype.ext (Option.some.inj hl))).elim
  | cons u l =>
    have hu : (u :: l).getLast? = some t.val := by simpa using hl
    obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hu
    rw [hp] at hc ⊢
    obtain ⟨q,hq⟩ := lift_interior ha hc
    exact ⟨q,by simp [hq]⟩

variable {P : Fin 2 → List U}

/-- Restriction recovers the original ordered paths on expansion. -/
theorem restrict_pair_exact (ht : s ≠ t) (ha : ∀ a b, R a b → a ∈ A ∧ b ∈ A)
    (hp : ∀ i, (Digraph.mk R).IsDipath s.val t.val (P i))
    (hd : Digraph.InternallyDisjoint s.val t.val P) :
    ∃ Q, Pair (fun x y : ↥A => R x.val y.val) s t Q ∧ expand s t Q = P := by
  obtain ⟨Q,hQ⟩ := Classical.axiomOfChoice (fun i => restrict_single ht ha (hp i))
  have he : P = expand s t Q := funext hQ
  subst P
  exact ⟨Q,pair_of_expand hp hd,rfl⟩

theorem restrict_pair (ht : s ≠ t) (ha : ∀ a b, R a b → a ∈ A ∧ b ∈ A)
    (hp : ∀ i, (Digraph.mk R).IsDipath s.val t.val (P i))
    (hd : Digraph.InternallyDisjoint s.val t.val P) :
    ∃ Q, Pair (fun x y : ↥A => R x.val y.val) s t Q :=
  (restrict_pair_exact ht ha hp hd).imp fun _ h => h.1

end ATSP.Runtime.Twins
