/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeLocal

/-! # A bounded-state simultaneous pass through the component chain

Only one vertex per component survives a round. This bounds all live
records independently of the rational scores used for local decisions.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Finset Turing.MultiTapeTM

theorem read_row {I A B : Type} [DecidableEq A] (a : I → A) (ha : Function.Injective a)
    (b : I → B) {L : List I} {i : I} (hi : i ∈ L) :
    (L.map (fun j => (a j,b j))).lookup (a i) = some (b i) := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    by_cases h : i = j
    · subst j; simp
    · simp [List.lookup_cons,show (a i == a j) = false from by simpa using ha.ne h,
        ih ((List.mem_cons.mp hi).resolve_left h)]

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ u, Amount (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}

abbrev indexOf (D : ∀ u, Finset (Fin (n u))) := fun u (i : D u) => i.val.val

abbrev side (x : ∀ u, Amount (Fin (n u))) {D : ∀ u, Finset (Fin (n u))}
    (f : ∀ u, D u → D u) := fun u (i : Σ j : D u, component (x u) (f u j).val) =>
      (i.1.val.val,i.2.val.val)

def rows (D : ∀ u, Finset (Fin (n u))) (m : ∀ u, D u → ℕ) :=
  fun u => (Return.members (List.finRange (n u)) (D u)).map fun v => (v.val.val,m u v)

theorem rows_time (hn : Runs e n) (hd : HasVertices e D) {m : ∀ u, D u → ℕ}
    (hm : Query e (indexOf D) m) : Runs e (rows D m) :=
  (members_time hn hd).map (fun u v => (v.val.val,m u v))
    ((Runs.item _ _ _).pair (hm.item _))

theorem rows_lookup {m : ∀ u, D u → ℕ} (hm : Runs e (rows D m)) :
    Query e (indexOf D) m := by
  constructor
  intro Γ S _ g p i hg hi
  apply (((hm.base (p := p) hg).lookup hi).getD (.const 0)).congr
  intro y
  unfold rows
  exact congrArg (fun z : Option ℕ => z.getD 0) (read_row (indexOf D (p y)) (fun _ _ h => Subtype.ext (Fin.ext h))
    (m (p y)) (Return.members_full (finOrder _).full _ (i y)))

variable {f : ∀ u, D u → D u}
    {k : ∀ u (i : D u), component (x u) (f u i).val → component (x u) i.val}

abbrev advance (k : ∀ u (i : D u), component (x u) (f u i).val → component (x u) i.val) :=
  fun u (i : Σ j : D u, component (x u) (f u j).val) => (k u i.1 i.2).val.val

theorem next_rows (hn : Runs e n) (hd : HasVertices e D)
    (hf : Query e (indexOf D) (fun u j => (f u j).val.val))
    (hk : Query e (side x f) (advance k))
    {m : ∀ u (j : D u), component (x u) j.val}
    (hm : Runs e (rows D (fun u j => (m u j).val.val))) :
    Runs e (rows D (fun u j => (k u j (m u (f u j))).val.val)) := by
  refine rows_time hn hd ?_
  constructor
  intro Γ S _ g p i hg hi
  have hh := (rows_lookup hm).run p (fun y => f (p y) (i y)) hg (hf.run p i hg hi)
  exact hk.run p (fun y => ⟨i y,m (p y) (f (p y) (i y))⟩) hg (hi.pair hh)

theorem pass_time (hn : Runs e n) (hd : HasVertices e D)
    (hf : Query e (indexOf D) (fun u j => (f u j).val.val))
    (hk : Query e (side x f) (advance k)) :
    Query e (indexOf D) (fun u j =>
      (Return.pass (Return.first (x u)) (f u) (k u) (Fintype.card (Fin (n u)) + 1) j).val.val) := by
  let m := fun u => Return.pass (Return.first (x u)) (f u) (k u)
  let a := fun u i => (Return.members (List.finRange (n u)) (D u)).map
    fun j => (j.val.val,(m u i j).val.val)
  let t := fun u => n u + 1
  have h₀ : Runs e (fun u => a u 0) := by
    refine rows_time (m := indexOf D) hn hd ?_
    exact ⟨fun _ _ _ hi => hi⟩
  have step : Runs (iterInput e t a) (fun u => a u.w (u.i+1)) := by
    have hg := (Runs.input (iterInput e t a)).fst.fst
    exact next_rows (e := iterInput e t a) (D := fun u => D u.w) (x := fun u => x u.w)
      (f := fun u => f u.w) (k := fun u => k u.w) (m := fun u => m u.w u.i)
      hn.outer hd.outer (hf.base Lap.w hg) (hk.base Lap.w hg) Runs.prev
  have size := (Scan.count (members_time hn hd)).bound.mul ((PolyBounded.const 2).mul
    (((PolyBounded.const 3).mul hn.bound).add (.const 1)) |>.add (.const 1))
  have hs : Runs e (fun u => a u (t u)) := by
    refine (hn.plus (.const 1)).iter a h₀ step size ?_
    intro u i _
    refine bits_map le_rfl ?_
    intro j _
    rw [bits_pair,bits_nat,bits_nat]
    have h := (m u i j).val.isLt
    have h' := j.val.isLt
    omega
  simp only [Fintype.card_fin]
  exact rows_lookup (D := D) (m := fun u j => (m u (t u) j).val.val) hs

end ATSP.Runtime.ReturnTime
