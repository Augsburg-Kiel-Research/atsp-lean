/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PeelPick

/-! # The bottleneck and the residual capacity table on tapes -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
namespace ATSP.Runtime.Decompose
open ATSP.Machine ATSP.Local Pricing Reach Finset

def arc {n : ℕ} (a : Fin n × Fin n) : ℕ × ℕ := (a.1.val,a.2.val)

private theorem lower (l : List ℚ) (a b : ℚ) :
    b ≤ l.foldl min a ↔ b ≤ a ∧ ∀ x ∈ l, b ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons v l ih =>
    simp only [List.foldl_cons,ih,le_min_iff,List.forall_mem_cons,and_assoc]

theorem reduce_eq {V : Type} [DecidableEq V] [Fintype V] {p : Piece V}
    (hp : (p.start :: p.tail).Nodup) (f : Amount V) (m : ℚ) :
    ((links p).map f).foldl min m = bottleneck f p m := by
  have he (r : ℚ) : r ∈ limits f p m ↔ r = m ∨ r ∈ (links p).map f := by
    rw [limits_eq hp]
    simp
  apply le_antisymm
  · apply le_min'
    have h := (lower ((links p).map f) m _).mp le_rfl
    intro b hb
    rcases (he b).mp hb with rfl|hu
    · exact h.1
    exact h.2 _ hu
  · apply (lower _ _ _).mpr
    exact ⟨min'_le _ _ ((he _).mpr (.inl rfl)),fun i hi => min'_le _ _ ((he _).mpr (.inr hi))⟩

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {f : ∀ t, Amount (Fin (n t))} {m a : Ω → ℚ} {p : ∀ t, Piece (Fin (n t))}

theorem links_time (hp : Runs e (fun t => encode (p t))) :
    Scan e (fun t => links (p t)) (fun _ => arc) := by
  have l := hp.snd.fst.cons hp.snd.snd
  apply ((hp.fst.cons l).zip l).congr
  intro t
  change (((p t).outside :: (p t).start :: (p t).tail).map Fin.val).zip
    (((p t).start :: (p t).tail).map Fin.val) = _
  rw [List.zip_map]
  rfl

theorem bottleneck_time (hf : HasGraph e f) (hm : Runs e m) (hp : Runs e (fun t => encode (p t)))
    (hs : ∀ t, ((p t).start :: (p t).tail).Nodup) :
    Runs e (fun t => bottleneck (f t) (p t) (m t)) := by
  have h : Scan e (fun t => links (p t)) f := by
    refine (links_time hp).map f ?_
    have h := Runs.item (fun t => links (p t)) e (fun _ => arc)
    exact flow_time (e := ATSP.Machine.read (fun t => links (p t)) e (fun _ => arc))
      (a := fun u => f u.w) (u := fun u => u.item.1) (v := fun u => u.item.2)
      hf.capture h.fst h.snd
  exact (h.foldMin hm).congr fun t => reduce_eq (hs t) (f t) (m t)

theorem ordered_arcs (hn : Runs e n) :
    Scan e (fun t => (SplitLP.arcOrder (n t)).items) (fun _ => arc) := by
  apply (EulerPaths.pairs_time hn).congr
  intro t
  have he : List.range (n t) = (List.finRange (n t)).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  change EulerPaths.pairs (n t) = ((List.finRange (n t)).product (List.finRange (n t))).map arc
  simp only [EulerPaths.pairs,he,List.product,List.flatMap_map,List.map_map,List.map_flatMap,
    arc,Function.comp_def]

theorem member_time {i : ∀ t, Fin (n t) × Fin (n t)}
    (hp : Runs e (fun t => encode (p t))) (hi : Runs e (fun t => arc (i t))) :
    Runs e (fun t => decide (i t ∈ links (p t))) := by
  have he {k : ℕ} : Function.Injective (@arc k) := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [arc,Fin.ext_iff]
  apply ((links_time hp).member hi).congr
  intro t
  simp [he.eq_iff]

theorem residual_time (hf : HasGraph e f) (ha : Runs e a) (hp : Runs e (fun t => encode (p t)))
    (hs : ∀ t, ((p t).start :: (p t).tail).Nodup) :
    HasGraph e (fun t => f t - a t • (p t).arcs) := by
  refine hf.fst.pair ?_
  let l := fun t => (SplitLP.arcOrder (n t)).items
  let z := ATSP.Machine.read l e (fun _ => arc)
  refine (ordered_arcs (n := n) hf.fst).map (fun t i => (f t - a t • (p t).arcs) i) ?_
  have hi := Runs.item l e (fun _ => arc)
  have he := member_time (e := z) (p := fun u => p u.w) (i := fun u => u.item) hp.capture hi
  have hh := flow_time (e := z) (a := fun u => f u.w) (u := fun u => u.item.1)
    (v := fun u => u.item.2) hf.capture hi.fst hi.snd
  apply (hh.sub (ha.capture.mul (he.branch (.const 1) (.const 0)))).congr
  intro u
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,single (hs u.w)]

end ATSP.Runtime.Decompose
