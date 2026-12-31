/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeSlots

/-! # Following assignment arcs until a sink slot

On a transition to a sink slot the state is left unchanged. This
implements early termination by a bounded number of machine steps.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices.Compact

section
variable {U : Type} (f : Twins.Node U → Twins.Node U)

def next (z : Twins.Node U × List U) :=
  match f z.1 with
  | .inl _ => z
  | .inr j => (Sum.inr j,z.2 ++ [j])

theorem next_eq (k : ℕ) (i : Twins.Node U) (l : List U) :
    ((next f)^[k] (i,l)).2 = l ++ Twins.follow f k i := by
  induction k generalizing i l with
  | zero => simp [Twins.follow]
  | succ k ih =>
    rw [Function.iterate_succ_apply,Twins.follow,next]
    cases h : f i with
    | inl v =>
      simp only [ih]
      cases k <;> simp [Twins.follow,h]
    | inr j => simp [ih]

theorem follow_length (k : ℕ) (i : Twins.Node U) : (Twins.follow f k i).length ≤ k := by
  induction k generalizing i with
  | zero => simp [Twins.follow]
  | succ k ih =>
    rw [Twins.follow]
    cases f i with
    | inl _ => exact Nat.zero_le _
    | inr j => exact Nat.succ_le_succ (ih _)

end

variable {m : ℕ} {A : Finset (Block (Fin m))}

def state (z : Twins.Node A × List A) : Slot × List Key :=
  (slot z.1,z.2.map fun b => key b.val)

def step (z : Slot × List Key) (j : Slot) :=
  if j.1 = none then (j,z.2 ++ [j.2]) else z

theorem step_eq (f : Twins.Node A → Twins.Node A) (z : Twins.Node A × List A) :
    step (state z) (slot (f z.1)) = state (next f z) := by
  unfold next
  cases f z.1 <;> simp [step,state,slot]

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {p : ∀ u, Point (Fin (n u))}
    {x : ∀ u, Amount (Fin (n u))}

theorem trace_time (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val)) (i : Fin 2) :
    Scan e (fun u => Twins.decode (permutation (x u) (s u) (t u) (p u)) i)
      (fun _ j => key j.val) := by
  let f := fun u => permutation (x u) (s u) (t u) (p u)
  let k := fun u => Fintype.card (PathPack.vertices (s u) (t u) (p u)) + 1
  let z := fun u (r : ℕ) => (next (f u))^[r] (Sum.inl i,[])
  let S := fun u r => state (z u r)
  have hL := tags_time hp hs ht
  have ha := augmented_time hL
  have hb := labels_time hL
  have hk : Runs e k := (hb.count.plus (.const 1)).congr fun u => by rw [Order.length]
  have size := (((Runs.const 2).times (Runs.length ha)).plus (.const 1)).plus
    (hk.times (((Runs.const 2).times (Runs.length hb)).plus (.const 1)))
  have out : Runs e (fun u => S u (k u)) := by
    refine hk.iter S (.const ((some i.val,default),[])) ?_ size.bound ?_
    · let E := iterInput e k S
      have old : Runs E (fun v => S v.w v.i) := Runs.prev
      have succ := permutation_time (e := E) (x := fun v => x v.w) (p := fun v => p v.w)
        (s := fun v => s v.w) (t := fun v => t v.w) (i := fun v => (z v.w v.i).1)
        hx.outer hp.outer hs.outer ht.outer old.fst
      have one : Runs E (fun v => step (S v.w v.i) (slot (f v.w (z v.w v.i).1))) :=
        (succ.fst.equal (.const none)).branch (succ.pair (old.snd.append succ.snd.single)) old
      apply one.congr
      intro v
      rw [step_eq]
      simp only [S,z,Function.iterate_succ_apply']
    · intro u r le
      unfold S
      rw [state,bits_pair]
      apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bits_mem
        (List.mem_map.mpr ⟨_,(slots (s u) (t u) (p u)).full _,rfl⟩))) _)
      refine bits_map ?_ (fun j _ => bits_mem (List.mem_map.mpr
        ⟨j,(labels (s u) (t u) (p u)).full _,rfl⟩))
      simp only [z,next_eq,List.nil_append]
      exact (follow_length _ _ _).trans le
  apply out.snd.congr
  intro u
  simp only [S,state,z,next_eq,List.nil_append]
  rfl

end ATSP.Runtime.ReturnTime
