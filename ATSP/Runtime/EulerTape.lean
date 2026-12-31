/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerStack
public import ATSP.Machine.RuntimeIteration

/-!
# Uniform polynomial time for the explicit Euler stack

The input gives an enumeration, a root and a list of directed arc copies.
No bound on the number of bits in a vertex name is needed. The tape stores
names copied from the input and unary counters bounded by the list length.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack
open Machine Turing.MultiTapeTM

variable {Ω : Type*} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {order : Ω → List A} {s : Ω → A} {es : Ω → List (A × A)}

private def workspace (k b m d : ℕ) :=
  2*((k+1)*(2*(2*m+1+b)+1))+1 + (2*((k+1)*(2*b+1))+1 + m*(2*d+1))

private theorem workspace_time {k b m d : Ω → ℕ} (hk : Runs e k) (hb : Runs e b)
    (hm : Runs e m) (hd : Runs e d) :
    Runs e (fun x => workspace (k x) (b x) (m x) (d x)) := by
  have two : Runs e (fun _ => 2 : Ω → ℕ) := .const _
  have one : Runs e (fun _ => 1 : Ω → ℕ) := .const _
  have block := fun (l v : Ω → ℕ) (hl : Runs e l) (hv : Runs e v) =>
    hl.times ((two.times hv).plus one)
  have st := block _ _ (hk.plus one) (((two.times hm).plus one).plus hb)
  have out := block _ _ (hk.plus one) hb
  have rem := block _ _ hm hd
  exact ((two.times st).plus one).plus (((two.times out).plus one).plus rem)

private theorem workspace_bound {vs : List A} {edges : List (A × A)} {i k : ℕ} {z : State A}
    (hi : i ≤ k) (h : Safe vs edges i z) :
    bits z ≤ workspace k (bits vs) edges.length (bits edges) := by
  have le := h.size
  have st : bits z.1 ≤ (k+1)*(2*(2*edges.length+1+bits vs)+1) := by
    refine bits_list (by omega) ?_
    rintro ⟨n,u⟩ hu
    obtain ⟨hn,hv⟩ := h.frame _ hu
    rw [bits_pair,bits_nat]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1) (bits_mem hv)
  have out : bits z.2.1 ≤ (k+1)*(2*bits vs+1) :=
    bits_list (by omega) (fun _ hu => bits_mem (h.written hu))
  have rem := bits_subset h.residual.length_le h.residual.subset
  change bits (z.1,z.2.1,z.2.2) ≤ _
  rw [bits_pair,bits_pair]
  unfold workspace
  omega

variable [DecidableEq A]

theorem erase_time {xs : Ω → List A} {u : Ω → A} (h : Runs e xs) (hu : Runs e u) :
    Runs e (fun x => (xs x).erase (u x)) := by
  have j := (h.pair hu).call (ComputableInPolyTime.idxOf code)
  apply ((h.take j).append (h.drop (j.plus (.const 1)))).congr
  intro x
  rw [List.erase_eq_eraseIdx_of_idxOf rfl,List.eraseIdx_eq_take_drop_succ]

theorem next_time (ho : Runs e order) (hs : Runs e s) (he : Runs e es) :
    Runs e (fun x => next (order x) (s x) (es x)) := by
  have h := ho.keep (fun x v => decide ((s x,v) ∈ es x))
    (he.capture.member (hs.capture.pair .slot))
  apply (h.atIndex (.const 0)).congr
  intro x
  rw [← List.head?_eq_getElem?,List.head?_filter]
  rfl

theorem step_time {z : Ω → State A} (ho : Runs e order) (hs : Runs e s)
    (hz : Runs e z) : Runs e (fun x => step (order x) (z x)) := by
  have top := hz.fst.headD ((Runs.const 0).pair hs)
  have st := hz.fst.tail
  have u := top.snd
  have n := top.fst.subN (.const 1)
  have v := next_time ho u hz.snd.snd
  have dst := v.getD u
  have out := st.pair ((u.cons hz.snd.fst).pair hz.snd.snd)
  have stk := (n.pair dst).cons ((n.pair u).cons st)
  have go := stk.pair (hz.snd.fst.pair (erase_time hz.snd.snd (u.pair dst)))
  have act := ((top.fst.equal (.const 0)).disj (v.equal (.const none))).branch out go
  apply ((hz.fst.equal (.const [])).branch hz act).congr
  intro x
  rcases hz' : z x with ⟨_|⟨⟨_|k,a⟩,stk'⟩,ys,edges⟩
  · rfl
  · simp [step]
  · cases hn : next (order x) a edges <;> simp [step,hn]

theorem run_time (ho : Runs e order) (hs : Runs e s) (he : Runs e es) :
    Runs e (fun x => run (order x) (s x) (es x)) := by
  let states := fun x i => loop (order x) i (start (s x) (es x))
  have rounds := ((Runs.const 2).times he.count).plus (.const 1)
  have space := workspace_time rounds (hs.cons ho).length he.count he.length
  have initial : Runs e (fun x => states x 0) :=
    (he.count.pair hs).single.pair ((Runs.const []).pair he)
  have final := rounds.iter states initial (step_time ho.outer hs.outer .prev)
    space.bound (fun x _ hi => workspace_bound hi (safe (order x) (s x) (es x) _))
  exact final.snd.fst.tail

theorem machine :
    ComputableInPolyTime (fun x : List A × A × List (A × A) => run x.1 x.2.1 x.2.2)
      code code := by
  have h := Runs.input (fun x : List A × A × List (A × A) => x)
  exact (run_time h.fst h.snd.fst h.snd.snd).realize

end ATSP.Runtime.EulerStack
