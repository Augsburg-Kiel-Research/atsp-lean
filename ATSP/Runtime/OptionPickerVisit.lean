/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerGood
public import ATSP.Runtime.GateTimeTariffs

/-! # Looking up the first valid gate code and evaluating its tariff -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)
open Decision (HasProfile profile_time mean_time x_time y_time z_time arm_time)

abbrev Result (m : ℕ) := Process.Walk (V m) × ℚ × ℚ

def stamp {m : ℕ} (a : Result m) := (describe a.1,a.2)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (V (n t))} {S T : ∀ t, Finset (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {d : Ω → ℚ} {v : ∀ t, V (n t)} {l L : ∀ t, List (V (n t))}
    {edge : ∀ t, V (n t) → V (n t) → ℚ} {book : Ω → Pricing.Ledger}
    {Q : Ω → Finset ℚ} {H : ∀ t, Local.Candidate (x t) (T t)}
    {W Z : ∀ t, Table.Labels (V (n t) × V (n t)) (T t) Short.row}
    {G : ∀ t, Table.Geometry (T t)}

open ATSP.Certificate.Tour.Table in
private theorem prices_time {a b : Ω → Table.Profile}
    (ha : HasProfile e a) (hb : HasProfile e b) (k : ℕ) :
    Runs e (fun t => assign 0 0 (fun loc => match loc with
      | .centre .u => a t
      | .centre .t => b t
      | _ => ⟨0⟩) k) := by
  simp only [assign]
  by_cases h : k = 0
  · simp only [h,ite_true]
    exact .const 1
  by_cases j : k = 1
  · simp only [j,ite_true,one_ne_zero,ite_false]
    exact .const 0
  by_cases l : k = 2
  · simp only [ite_eq_right h,ite_eq_right j,ite_eq_left l]
    exact .const 0
  simp only [ite_eq_right h,ite_eq_right j,ite_eq_right l]
  cases Table.locate ((k-3)/17) with
  | before _ | after _ => exact .const 0
  | centre n => cases n <;> first | exact ha _ | exact hb _ | exact .const 0

theorem first_code (ks : List Table.Code) {test : Ω → Table.Code → Bool}
    {pay : Ω → Table.Code → ℚ × ℚ}
    (h : ∀ k, Runs e (fun t => test t k) ∧ Runs e (fun t => pay t k)) :
    Runs e (fun t => ((ks.find? (test t)).map (pay t)).getD (0,0)) := by
  induction ks with
  | nil => exact .const (0,0)
  | cons k ks ih =>
    apply ((h k).1.test.branch (h k).2 ih).congr
    intro t
    rw [List.find?_cons]
    cases test t k <;> rfl

theorem visit_time (hW : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) W)
    (hZ : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) Z)
    (hG : HasGeometry e (fun t => regionKey (T t)) G)
    (hφ : HasGraph e φ) (hb : Runs e book) (ha : HasFamily e A) (ht : HasVertices e T)
    (hd : Runs e d) (hq : HasSet e (fun _ => Pricing.number) Q) (o : Bool)
    (hh : Runs e (fun t => candidateCode (H t))) :
    Runs e (fun t => stamp (visit (W t) (Z t) (G t) (book t) (A t) (d t) (φ t) (Q t) o (H t))) := by
  let M := fun t => model Short.bounds (W t) (Z t) (G t)
  let a := fun t => (H t).start
  let b := fun t => (H t).stop
  have ha' := profile_time (x := a) (y := b) (i := a)
    Short.bounds hW hZ hG hh.fst hh.snd.fst hh.fst
  have hb' := profile_time (x := a) (y := b) (i := b)
    Short.bounds hW hZ hG hh.fst hh.snd.fst hh.snd.fst
  have hz : ∀ k, Runs e (fun t => point (M t) (a t) (b t) k) :=
    prices_time
      (mean_time (x := a) (y := b) Short.bounds hW hZ hG hh.fst hh.snd.fst hW)
      (mean_time (x := a) (y := b) Short.bounds hW hZ hG hh.fst hh.snd.fst hZ)
  have f := fare_time (v := fun t => (a t).val) (l := fun t => (H t).trail)
    hφ.fst hb ha hd hh.fst hh.snd.snd
  have hr := reduce_time (i := a) (j := b) Short.bounds hW hZ hG hh.fst hh.snd.fst
  have mass := amounts hφ ht
  refine hh.pair (first_code Decision.codes
    (test := fun t => accepted (W t) (Z t) (G t) (H t))
    (pay := fun t => affine (W t) (Z t) (G t) (book t) (A t) (d t) (φ t) (Q t) o (H t)) ?_)
  intro k
  have hx := x_time hz ha' hb' k
  have hy := y_time ha' hb' k
  have ht' := z_time ha' hb' k
  exact ⟨((Runs.const 0).le hy).conj ((ht'.equal (.const 0)).conj (hr.le (hx.add hy))),
    GateTape.quoted_time hd f mass.1 mass.2 (ha' 0) (hb' 1)
      (arm_time ha' hb' .P) ((ha' 8).add (hb' 9)) hx hy ht' hq o⟩

end ATSP.Runtime.OptionTape.ShortPick
