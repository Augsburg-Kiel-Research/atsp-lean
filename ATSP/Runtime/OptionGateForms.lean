/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateSupport

/-! # Subdivided graphs. Constructing the actual row forms in column order -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both quote_time lower_time upper_time permitted_time)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local Scaled OfferLP

variable {m : ℕ}

def render (f : Form (V m)) := ((items (Col (V m))).map f.1,f.2)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {z : ∀ x, Input (V (n x))} {j : ∀ x, Col (V (n x))}
    {p : ∀ x, Port (V (n x))} {g : ∀ x, G (V (n x))}

theorem bill_time (hz : Runs e (fun x => record (z x))) :
    Runs e (fun x => (items (Col (V (n x)))).map (bill (z x))) := by
  refine (columns (n := n) hz.fst).map (fun x => bill (z x)) ?_
  exact (quote_time hz.capture (Runs.item _ _ _)).congr fun _ => quote_eq _ _

theorem single_time (hz : Runs e (fun x => record (z x))) (hj : Runs e (fun x => col (j x))) :
    Runs e (fun x => render ((z x).row (.inl (j x)))) := by
  refine Runs.pair ((columns (n := n) hz.fst).map _ ?_) (.const 0)
  have f := (Runs.item (fun x => items (Col (V (n x)))) e (fun _ => col)).equal hj.capture
  apply (f.branch (.const (-1:ℚ)) (.const 0)).congr
  intro u
  simp [Input.row,Pi.single_apply,col_inj.eq_iff,neg_ite]

theorem support_time (hz : Runs e (fun x => record (z x))) (hj : Runs e (fun x => col (j x))) :
    Runs e (fun x => render ((z x).row (.inr (.inl (j x))))) := by
  refine Runs.pair ((columns (n := n) hz.fst).map _ ?_) (.const 0)
  have f := (Runs.item (fun x => items (Col (V (n x)))) e (fun _ => col)).equal hj.capture
  apply ((permitted_time hz hj).capture.test.branch (.const 0)
    (f.branch (.const (1:ℚ)) (.const 0))).congr
  intro u
  simp [Input.row,Pi.single_apply,col_inj.eq_iff,permitted_eq,ite_apply]

abbrev ByCol (e : Ω → R) {n : Ω → ℕ} (a : ∀ x, Col (V (n x)) → ℚ) :=
  Runs (read (fun x => items (Col (V (n x)))) e (fun _ => col))
    (fun u => a u.w u.item)

theorem port_time (hp : Runs e (fun x => pid (p x))) (b : Bool) :
    ByCol e (fun x => OfferLP.port b (p x)) := by
  have t := Runs.item (fun x => items (Col (V (n x)))) e (fun _ => col)
  apply (((t.fst.equal (.const b)).conj (t.snd.fst.equal hp.capture)).branch
    (.const (1:ℚ)) (.const 0)).congr
  intro u
  simp only [col,OfferLP.port,pid_inj.eq_iff]

theorem gate_time (hg : Runs e (fun x => gid (g x))) (b : Bool) :
    ByCol e (fun x => OfferLP.gate b (g x)) := by
  have t := Runs.item (fun x => items (Col (V (n x)))) e (fun _ => col)
  apply (((t.fst.equal (.const b)).conj (t.snd.snd.equal hg.capture)).branch
    (.const (1:ℚ)) (.const 0)).congr
  intro u
  simp only [col,OfferLP.gate,gid_inj.eq_iff]

theorem box_time {l h : Ω → ℚ} {a d : ∀ x, Col (V (n x)) → ℚ}
    (hn : Runs e n) (hl : Runs e l) (hh : Runs e h)
    (ha : ByCol e a) (hd : ByCol e d) (i : Bool × Bool) :
    Runs e (fun x => render (box (l x) (h x) (a x) (d x) i)) := by
  rcases i with ⟨(_|_),(_|_)⟩
  · exact (Scan.map (columns hn) (fun x => -(a x)) ha.neg).pair hl.neg
  · exact (Scan.map (columns hn) a ha).pair hh
  · exact (Scan.map (columns hn) (fun x => a x - d x) (ha.sub hd)).pair (.const 0)
  · exact (Scan.map (columns hn) (fun x => d x - a x) (hd.sub ha)).pair (.const 0)

theorem port_box (hz : Runs e (fun x => record (z x))) (hp : Runs e (fun x => pid (p x)))
    (i : Bool × Bool) :
    Runs e (fun x => render ((z x).row (.inr (.inr (.inl (p x,i)))))) := by
  have l := lower_time hz.snd.fst hz.snd.snd.snd.fst hp
  have h := upper_time hz.snd.fst hz.snd.snd.snd.fst hp
  exact box_time (n := n) hz.fst (l.congr fun _ => lower_eq _ _ _)
    (h.congr fun _ => upper_eq _ _ _) (port_time hp true) (port_time hp false) i

theorem gate_box (hz : Runs e (fun x => record (z x))) (hg : Runs e (fun x => gid (g x)))
    (i : Bool × Bool) :
    Runs e (fun x => render ((z x).row (.inr (.inr (.inr (.inl (g x,i))))))) := by
  have ht := hz.snd.snd.snd.snd.fst
  have hf : Runs e (fun x => (z x).floor (g x)) := by
    apply ((hg.equal (.const (none,none))).branch ht (.const 0)).congr
    intro x
    have he : gid (g x) = (none,none) ↔ g x = core (V (n x)) :=
      show gid (g x) = gid (core (V (n x))) ↔ _ from gid_inj.eq_iff
    simp [Input.floor,he,record]
  exact box_time hz.fst hf ht (gate_time hg true) (gate_time hg false) i

end ATSP.Runtime.OptionGate
