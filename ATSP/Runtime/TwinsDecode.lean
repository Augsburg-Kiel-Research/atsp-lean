/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Twins

/-! # Reading the two paths from a loop-augmented assignment

Each walk begins at a slot and stops on entering either slot. Injectivity
determines both the original slot and the step number of every internal
vertex by tracing predecessors. In particular a reached row cannot use a
loop, and a walk must end before its fuel is exhausted.
-/

@[expose] public section
namespace ATSP.Runtime.Twins

variable {U : Type} {R : U → U → Prop} {s t : U}

/-- Follow at most `k` assignment edges. Record only the internal vertices. -/
def follow (f : Node U → Node U) : ℕ → Node U → List U
  | 0, _ => []
  | k+1, x =>
    match f x with
    | .inl _ => []
    | .inr y => y :: follow f k (.inr y)

/-- Path interiors, one for each of the two source slots. -/
def decode [Fintype U] (f : Node U → Node U) (i : Fin 2) : List U :=
  follow f (Fintype.card U + 1) (.inl i)

private inductive Visit (f : Node U → Node U) (i : Fin 2) : ℕ → Node U → Prop
  | first : Visit f i 0 (.inl i)
  | next {m : ℕ} {x : Node U} {y : U} :
    Visit f i m x → f x = .inr y → Visit f i (m + 1) (.inr y)

variable {f : Node U → Node U} {i j : Fin 2} {m n : ℕ} {x : Node U}

private theorem Visit.unique (hf : Function.Injective f)
    (hx : Visit f i m x) (hy : Visit f j n x) : i = j ∧ m = n := by
  induction hx generalizing n with
  | first => cases hy; exact ⟨rfl,rfl⟩
  | next _ he ih =>
    cases hy with
    | next hv he' =>
      cases hf (he.trans he'.symm)
      obtain ⟨rfl,rfl⟩ := ih hv
      exact ⟨rfl,rfl⟩

private theorem Visit.edge (hf : Function.Injective f)
    (hr : ∀ a, Allowed R s t a (f a)) (hx : Visit f i m x) :
    R (start s x) (stop t (f x)) ∧ ∀ y, f x = .inr y → y ≠ s ∧ y ≠ t := by
  refine (hr x).resolve_left ?_
  rintro ⟨y,rfl,he⟩
  exact Nat.ne_of_lt (Nat.lt_succ_self m) (Visit.unique hf hx (.next hx he)).2

private theorem follow_spec (hf : Function.Injective f)
    (hr : ∀ a, Allowed R s t a (f a)) (k : ℕ) (hx : Visit f i m x) :
    (follow f k x).Nodup ∧
    (∀ y ∈ follow f k x, y ≠ s ∧ y ≠ t ∧ ∃ q, m < q ∧ Visit f i q (.inr y)) ∧
    ((follow f k x).length = k ∨ (start s x :: (follow f k x ++ [t])).IsChain R) := by
  induction k generalizing m x with
  | zero => simp [follow]
  | succ k ih =>
    obtain ⟨he,havoid⟩ := Visit.edge hf hr hx
    rw [follow]
    cases eq : f x with
    | inl j =>
      rw [eq] at he
      exact ⟨List.nodup_nil,by simp,.inr (List.isChain_pair.mpr he)⟩
    | inr y =>
      rw [eq] at he
      have hy := hx.next eq
      obtain ⟨hn,hm,hc⟩ := ih hy
      refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩,?_,?_⟩
      · intro hmem
        obtain ⟨_,_,q,hq,hvis⟩ := hm y hmem
        exact (Nat.ne_of_lt hq) (Visit.unique hf hy hvis).2
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨(havoid _ eq).1,(havoid _ eq).2,_,Nat.lt_succ_self _,hy⟩
        · obtain ⟨hs,ht,q,hq,hvis⟩ := hm v hv
          exact ⟨hs,ht,q,Nat.lt_trans (Nat.lt_succ_self _) hq,hvis⟩
      · rcases hc with hlen | hchain
        · exact .inl (congrArg Nat.succ hlen)
        · exact .inr (List.isChain_cons_cons.mpr ⟨he,hchain⟩)

theorem decode_spec [Fintype U] (h : s ≠ t) (hf : Function.Bijective f)
    (hr : ∀ i, Allowed R s t i (f i)) : Pair R s t (decode f) := by
  have spec (i : Fin 2) := follow_spec hf.injective hr (Fintype.card U + 1)
    (Visit.first (i := i))
  constructor
  · intro i
    obtain ⟨hn,_,hc⟩ := spec i
    exact hc.resolve_left fun he => (Nat.ne_of_lt (Nat.lt_succ_of_le hn.length_le_card)) he
  · intro i
    obtain ⟨hn,hm,_⟩ := spec i
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨hn,by simp,?_⟩⟩
    · intro hs
      rcases List.mem_append.mp hs with hs | hs
      · exact (hm s hs).1 rfl
      · exact h (List.mem_singleton.mp hs)
    · intro y hy z ht he
      exact (hm y hy).2.1 (he.trans (List.mem_singleton.mp ht))
  · intro y hy hz
    obtain ⟨_,_,_,_,h₀⟩ := (spec 0).2.1 y hy
    obtain ⟨_,_,_,_,h₁⟩ := (spec 1).2.1 y hz
    exact (by decide : (0 : Fin 2) ≠ 1) (Visit.unique hf.injective h₀ h₁).1

end ATSP.Runtime.Twins
