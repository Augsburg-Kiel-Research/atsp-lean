/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatTable

/-! # Time bound for preparing the first compact optimization query -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1600000
@[expose] public section
namespace ATSP.Runtime.Flat
open Turing.MultiTapeTM ComputableInPolyTime

theorem coefficients_time :
    ComputableInPolyTime (fun z : Instance × Key => coefficients z.1 z.2)
      (encProd instanceEnc keyEnc) (encList encRat) := by
  have p := fst instanceEnc keyEnc
  have y := fst (encProd instanceEnc keyEnc) keyEnc
  have j := snd (encProd instanceEnc keyEnc) keyEnc
  exact mapWithInput (f := fun z : Instance × Key => coeff z.1.1.2.1 z.1.1.2.2 z.2)
    (cols_time.comp p.fst'.fst') (coeff_time.comp
      ((p.fst'.snd'.comp y).prod (y.snd'.prod j)))

theorem equations_time :
    ComputableInPolyTime equations instanceEnc (encList (encList encRat)) := by
  have x := id' (encIn := instanceEnc)
  exact mapWithInput (f := coefficients) (rows_time.comp x.fst'.fst') coefficients_time

theorem amounts_time :
    ComputableInPolyTime amounts instanceEnc (encList encRat) := by
  have x := id' (encIn := instanceEnc)
  have p := fst instanceEnc keyEnc
  exact mapWithInput (f := fun a : Instance => right a.1.2.1 a.1.2.2)
    (rows_time.comp x.fst'.fst') (right_time.comp (p.fst'.snd'.prod (snd instanceEnc keyEnc)))

theorem objectives_time :
    ComputableInPolyTime objectives instanceEnc (encList encRat) := by
  have x := id' (encIn := instanceEnc)
  have p := fst instanceEnc keyEnc
  exact mapWithInput (f := fun a : Instance => cost a.1.1 a.2)
    (cols_time.comp x.fst'.fst') (cost_time.comp
      ((p.fst'.fst'.prod p.snd').prod (snd instanceEnc keyEnc)))

theorem units_time :
    ComputableInPolyTime (fun z : ℕ × List Key => units z.1 z.2)
      (encProd encUnary (encList keyEnc)) (encList (encList encRat)) := by
  have x := fst encUnary (encList keyEnc)
  have p := fst (encProd encUnary (encList keyEnc)) keyEnc
  have i := snd (encProd encUnary (encList keyEnc)) keyEnc
  have y := fst (encProd (encProd encUnary (encList keyEnc)) keyEnc) keyEnc
  have j := snd (encProd (encProd encUnary (encList keyEnc)) keyEnc) keyEnc
  refine mapWithInput (f := fun z : ℕ × List Key => fun i => (cols z.1).map (unit i))
    (snd encUnary (encList keyEnc)) ?_
  refine mapWithInput (f := fun z : (ℕ × List Key) × Key => unit z.2)
    (cols_time.comp (x.comp p)) ?_
  have eq := key_eq_time.comp (j.prod (i.comp y))
  have ok : ComputableInPolyTime (fun z => if (decide (z.2 = z.1.2)) then (1:ℚ) else 0)
      (encProd (encProd (encProd encUnary (encList keyEnc)) keyEnc) keyEnc) encRat :=
    eq.ite (const 1) (const 0)
  simpa only [unit,decide_eq_true_eq] using ok

abbrev Parts := (List (List ℚ) × List ℚ) ×
    ((List (List ℚ) × List (List ℚ)) × (ℕ × ℕ × ℚ))

def partEnc := encProd Tape.rationalEnc
    (encProd (encProd (encList (encList encRat)) (encList (encList encRat)))
      (encProd encUnary (encProd encUnary encRat)))

def finish (z : Parts) : Tape.Rational :=
  let m := z.1.1
  let b := z.1.2
  ((m ++ (m.map (·.map Neg.neg) ++ z.2.1.1.map (·.map Neg.neg))) ++ z.2.1.2,
    (b ++ (b.map Neg.neg ++ List.replicate z.2.2.1 0)) ++
      List.replicate z.2.2.2.1 z.2.2.2.2)

theorem finish_time : ComputableInPolyTime finish partEnc Tape.rationalEnc := by
  unfold partEnc Tape.rationalEnc
  polytime [finish]

def pieces (a : Instance) : Parts :=
  let n := a.1.1
  ((equations a,amounts a),((units n (cols n),units n (arcs n)),
    ((cols n).length,(arcs n).length,(Capacity.cap n : ℚ))))

theorem pieces_time : ComputableInPolyTime pieces instanceEnc partEnc := by
  have x := id' (encIn := instanceEnc)
  have n := x.fst'.fst'
  have l := cols_time.comp n
  have r := arcs_time.comp n
  exact (equations_time.prod amounts_time).prod
    (((units_time.comp (n.prod l)).prod (units_time.comp (n.prod r))).prod
      (((length_list keyEnc).comp l).prod (((length_list keyEnc).comp r).prod (cap_time.comp n))))

theorem build_time : ComputableInPolyTime build instanceEnc Tape.programEnc := by
  have x := id' (encIn := instanceEnc)
  have n := x.fst'.fst'
  have k := width_time.comp x.snd'
  have w := unary_add' (unary_add' (unary_add' n n) (const 1)) k
  have h := (w.prod objectives_time).prod (finish_time.comp pieces_time)
  change ComputableInPolyTime (fun z => build z) instanceEnc Tape.programEnc
  simpa only [build,Bound.Capped.width,pieces,finish,Function.comp_def,List.map_const'] using! h

end ATSP.Runtime.Flat
