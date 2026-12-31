/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerPick

/-! # Peeling the bottleneck from a subdivided split -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Local Decompose

def arc {n : ℕ} (a : V n × V n) : ℕ × ℕ := (vertex n a.1,vertex n a.2)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {f : ∀ t, Amount (V (n t))} {m a : Ω → ℚ} {p : ∀ t, Piece (V (n t))}

theorem links_time (hp : Runs e (fun t => encode (p t))) :
    Scan e (fun t => links (p t)) (fun _ => arc) := by
  have l := hp.snd.fst.cons hp.snd.snd
  apply ((hp.fst.cons l).zip l).congr
  intro t
  change (((p t).outside :: (p t).start :: (p t).tail).map (vertex (n t))).zip
    (((p t).start :: (p t).tail).map (vertex (n t))) = _
  rw [List.zip_map]
  rfl

theorem bottleneck_time (hf : HasGraph e f) (hm : Runs e m) (hp : Runs e (fun t => encode (p t)))
    (hs : ∀ t, ((p t).start :: (p t).tail).Nodup) :
    Runs e (fun t => bottleneck (f t) (p t) (m t)) := by
  have h : Scan e (fun t => links (p t)) f := by
    refine (links_time hp).map f ?_
    have h := Runs.item (fun t => links (p t)) e (fun _ => arc)
    exact flow_time (e := ATSP.Machine.read (fun t => links (p t)) e (fun _ => arc))
      (a := fun u => f u.w) (i := fun u => u.item.1) (j := fun u => u.item.2)
      hf.capture h.fst h.snd
  exact (h.foldMin hm).congr fun t => reduce_eq (hs t) (f t) (m t)

theorem ordered_arcs (hn : Runs e n) :
    Scan e (fun t => (arcOrder (n t)).items) (fun _ => arc) :=
  (order_time hn).product (order_time hn)

theorem member_time {i : ∀ t, V (n t) × V (n t)}
    (hp : Runs e (fun t => encode (p t))) (hi : Runs e (fun t => arc (i t))) :
    Runs e (fun t => decide (i t ∈ links (p t))) := by
  have he {k : ℕ} : Function.Injective (@arc k) := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [arc]
  apply ((links_time hp).member hi).congr
  intro t
  simp [he.eq_iff]

theorem residual_time (hf : HasGraph e f) (ha : Runs e a) (hp : Runs e (fun t => encode (p t)))
    (hs : ∀ t, ((p t).start :: (p t).tail).Nodup) :
    HasGraph e (fun t => f t - a t • (p t).arcs) := by
  refine hf.fst.pair ?_
  simp only [vector_list]
  let l := fun t => (arcOrder (n t)).items
  let z := ATSP.Machine.read l e (fun _ => arc)
  refine (ordered_arcs (n := n) hf.fst).map (fun t i => (f t - a t • (p t).arcs) i) ?_
  have hi := Runs.item l e (fun _ => arc)
  have he := member_time (e := z) (p := fun u => p u.w) (i := fun u => u.item) hp.capture hi
  have hh := flow_time (e := z) (a := fun u => f u.w) (i := fun u => u.item.1)
    (j := fun u => u.item.2) hf.capture hi.fst hi.snd
  apply (hh.sub (ha.capture.mul (he.branch (.const 1) (.const 0)))).congr
  intro u
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,single (hs u.w)]
  split_ifs <;> rfl

end ATSP.Runtime.OptionTape.ShortPick
