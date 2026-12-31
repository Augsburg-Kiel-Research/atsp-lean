/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeSupport

/-! # Machine tests and tariff lookup -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {d : Ω → Record}
    {a t : Ω → Bool} {p : Ω → P} {g : Ω → K} {j : Ω → J} {b : Ω → Branch}
    {c : Ω → Caps}

theorem quote_time (hd : Runs e d) (hj : Runs e j) :
    Runs e (fun x => quote (d x) (j x)) := by
  have r := hd.snd.snd.fst
  have s := hd.snd.snd.snd.snd.snd.fst
  have i := hj.snd.fst.snd.snd.snd.pair hj.snd.snd
  exact hj.fst.test.branch ((s.mul ((r.fst.lookup i).getD (.const 0))).add
    (((r.snd.snd.fst.lookup hj.snd.snd).getD (.const 0)).mul s))
    (s.mul ((r.snd.fst.lookup i).getD (.const 0)))

theorem lower_time (hc : Runs e c) (hb : Runs e b) (hp : Runs e p) :
    Runs e (fun x => lower (c x) (b x) (p x)) :=
  ((hb.fst.equal (.const 1)).conj (hp.fst.test.conj hp.snd.fst.test)).branch
    ((hc.lookup hp).getD (.const 0)) (.const 0)

theorem upper_time (hc : Runs e c) (hb : Runs e b) (hp : Runs e p) :
    Runs e (fun x => upper (c x) (b x) (p x)) := by
  have v := (hc.lookup hp).getD (.const 0)
  exact (hb.fst.equal (.const 2)).branch
    (v.min ((hb.snd.snd.snd.snd.lookup hp).getD (.const 0))) v

theorem outside_time (hg : Runs e g) : Runs e (fun x => outside (g x)) := by
  have h := (hg.snd.getD (.const default)).fst
  exact (hg.snd.equal (.const none)).branch (hg.fst.equal (.const (some true)))
    (h.fst.and h.snd.fst)

theorem common_time (ht : Runs e t) (ha : Runs e a) (hp : Runs e p) (hg : Runs e g) :
    Runs e (fun x => common (t x) (a x) (p x) (g x)) := by
  have h := hg.snd.getD (.const default)
  exact (hg.snd.equal (.const none)).branch
    ((hg.fst.equal (.const none)).branch (.const true)
      ((hg.fst.equal (.const (some true))).conj (ht.test.imp (ha.equal (.const false)))))
    (hp.equal (ha.test.branch h.fst h.snd))

theorem allow_time (hb : Runs e b) (ha : Runs e a) (hp : Runs e p) (hg : Runs e g) :
    Runs e (fun x => allow (b x) (a x) (p x) (g x)) := by
  have center := hg.equal (.const (none,none))
  have side := hp.fst.equal hb.snd.fst
  have x := hp.fst.test.conj hp.snd.fst.test
  have y := (outside_time hg).test
  have iff' := ((x.imp y).conj (y.imp x)).congr (f' := fun u =>
    decide ((p u).1 = true ∧ (p u).2.1 = true ↔ outside (g u) = true))
    fun _ => by simp [iff_iff_implies_and_implies]
  exact (hb.fst.equal (.const 1)).branch
    (((side.imp ((hp.snd.fst.equal (.const false)).imp center)).conj
      ((hb.snd.snd.snd.fst.equal ha).imp (center.imp (hp.fst.equal ha)))).and
      (ha.test.branch iff' (y.imp ((hp.fst.equal (.const false)).conj hp.snd.fst.test))))
    (ha.test.imp (center.conj (side.conj (hp.snd.fst.equal (hb.fst.equal (.const 0))))))

theorem permitted_time (hd : Runs e d) (hj : Runs e j) :
    Runs e (fun x => permitted (d x) (j x)) :=
  (common_time hd.snd.snd.snd.snd.snd.snd.snd hj.fst hj.snd.fst hj.snd.snd).and
    (allow_time hd.snd.snd.snd.fst hj.fst hj.snd.fst hj.snd.snd)

theorem stock_time (hb : Runs e b) (hj : Runs e j) :
    Runs e (fun x => stock (b x) (j x)) :=
  ((hb.fst.equal (.const 1)).conj (hj.fst.test.conj
    ((hj.snd.fst.fst.equal hb.snd.fst).conj hj.snd.fst.snd.fst.test))).branch (.const 1) (.const 0)

end ATSP.Runtime.GateTape
