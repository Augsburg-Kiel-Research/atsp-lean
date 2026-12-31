/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTrials

/-! # Half-toll potentials and coverage of an internal path from the sparse ledger -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 180000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

variable {m : ℕ}

def total (l : Ledger) (f : List ℕ → ℚ → ℚ) := (l.map fun r => f r.1 r.2).sum

theorem total_eq (p : Point (Fin m)) (B : Finset (Fin m)) (f : List ℕ → ℚ → ℚ) :
    total (ledger p B) f =
      ∑ A ∈ Sparse.shores p B, f (pack (vertex m) A.val) (prices p B A) := by
  rw [total,ledger,List.map_map,← List.sum_toFinset _ (ordered_nodup _ _),ordered_set,
    Sparse.shores,Finset.sum_image]
  · exact (Finset.sum_attach (Sparse.valid p B)
      (fun S => f (pack (vertex m) S) (rate p S))).symm
  · intro a _ b _ he
    exact Subtype.ext (congrArg (fun S : Shore B => S.val) he)

def met (l S : List ℕ) : ℚ := if l.all (fun i => decide (i ∉ S)) then 0 else 1

theorem met_eq (S : Finset (Fin m)) (i : Fin m) (l : List (Fin m)) :
    met ((i :: l).map (vertex m)) (pack (vertex m) S) = hit S i l := by
  unfold met hit
  apply if_congr _ rfl rfl
  simp only [List.all_eq_true,List.mem_map,decide_eq_true_eq,Finset.disjoint_left,
    List.mem_toFinset]
  constructor
  · intro h j hj hS
    exact h _ ⟨j,hj,rfl⟩ ((packed_mem _ _ _).mpr hS)
  · rintro h _ ⟨j,hj,rfl⟩ he
    exact h hj ((packed_mem _ _ _).mp he)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t v : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {B : ∀ u, Finset (Fin (n u))}

theorem half_time (hb : Runs e (fun u => ledger (p u) (B u)))
    (hv : Runs e (fun u => (v u).val)) :
    Runs e (fun u => Return.half (p u) (B u) (v u)) := by
  let f := fun u (S : List ℕ) (y : ℚ) => if vertex (n u) (v u) ∈ S then y / 2 else 0
  have r := Runs.slot (u := fun u => ledger (p u) (B u)) (e := e)
  apply (hb.select (fun u z => f u z.1 z.2)
    ((r.fst.member hv.capture).branch (r.snd.div (.const 2)) (.const 0))).sum.congr
  intro u
  refine (total_eq (p u) (B u) (f u)).trans ?_
  simp only [f,packed_mem,Return.half]

theorem met_time {l S : Ω → List ℕ} (hl : Runs e l) (hs : Runs e S) :
    Runs e (fun u => met (l u) (S u)) := by
  have h := hl.records.all (fun u i => decide (i ∉ S u))
    (hs.capture.member (Runs.slot (u := l) (e := e))).compl
  exact h.test.branch (.const 0) (.const 1)

theorem covered_time {l : ∀ u, List (Fin (n u))} (hb : Runs e (fun u => ledger (p u) (B u)))
    (hv : Runs e (fun u => (v u).val)) (hl : Scan e l (fun u => vertex (n u))) :
    Runs e (fun u => Return.covered (p u) (B u) (v u) (l u)) := by
  let f := fun u S (y : ℚ) => y * met (((v u) :: l u).map (vertex (n u))) S
  have r := Runs.slot (u := fun u => ledger (p u) (B u)) (e := e)
  apply (hb.select (fun u z => f u z.1 z.2)
    (r.snd.mul (met_time (hv.cons hl).capture r.fst))).sum.congr
  intro u
  refine (total_eq (p u) (B u) (f u)).trans ?_
  simp only [f,met_eq,Return.covered]

variable {c : ∀ u, DirectedMetric (Fin (n u))}
    (H : ∀ u, Prices.System (terminals (s u) (t u)) (Prices.arcCost (c u)) (x u)
      (prices (p u) {s u,t u}) (p u).π)

abbrev routing := fun u => Return.table (finOrder (n u)).full (H u)

theorem extreme_time (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hv : Runs e (fun u => (v u).val)) :
    Runs e (fun u =>
      let a := Return.extreme (routing H u) (finOrder (n u)).full (v u)
      (a.1.val.val,a.2.val.val)) := by
  let L := fun u => Return.internal (List.finRange (n u)) (x u) (v u)
  let a := fun u (i : component (x u) (v u)) => i.val.val
  let score := fun u (q : component (x u) (v u) × component (x u) (v u)) =>
    Return.covered (p u) {s u,t u} q.1.val
      (Return.segment (List.finRange (n u)) (x u) (s u) (t u) (p u) (v u) q)
  have f : ∀ u (i : component (x u) (v u) × component (x u) (v u)), i ∈ L u ×ˢ L u :=
    fun u i => List.mem_product.mpr ⟨Return.internal_full (finOrder (n u)).full _ _ _,
      Return.internal_full (finOrder (n u)).full _ _ _⟩
  have h : Scan e L a := internal_time hx hv
  refine maximize_time (q := score) (product_time h h) ?_ f
    (fun u => ⟨⟨v u,self_component _ _⟩,⟨v u,self_component _ _⟩⟩)
  constructor
  intro Γ S _ g r i hg hi
  have k := segment_time (x := fun y => x (r y)) (p := fun y => p (r y))
    (s := fun y => s (r y)) (t := fun y => t (r y)) (v := fun y => v (r y))
    (i := fun y => (i y).1) (j := fun y => (i y).2)
    (hx.base (p := r) hg) (hp.base (p := r) hg) (hs.base (p := r) hg) (ht.base (p := r) hg)
    (hv.base (p := r) hg) hi.fst hi.snd
  exact covered_time (p := fun y => p (r y)) (B := fun y => {s (r y),t (r y)})
    (v := fun y => (i y).1.val) ((hp.list (terminals_time hs ht)).base (p := r) hg) hi.fst k

end ATSP.Runtime.ReturnTime
