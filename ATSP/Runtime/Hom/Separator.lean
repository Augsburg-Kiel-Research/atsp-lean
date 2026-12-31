/-
SPDX-License-Identifier: Apache-2.0
Adapted from Alimi-Moemke-Research/wtap-lean, commit
6df0fc79ac653f3561065491e1ebe4af4421e2c4, Uniform/Frontier.
The ATSP project extracts the general solver, groups related modules,
and removes application-specific interfaces and diagnostic commands.
See THIRD_PARTY.md for the source mapping and contributors.
-/
module

public import ATSP.Runtime.Hom.Projection

@[expose] public section

/- Inner.lean -/
/-!
The inner rescaling loop uses unary row counters. It discards the projection
after each step. The empty list marks early success and remains fixed under
all subsequent steps. The final search returns the row count in this case.
-/
namespace WTAP.Frontier.Inner
open Cslib.LinearAlgebra Turing.MultiTapeTM WTAP.Time

def bump (z : List ℕ) (j : ℕ) := z.set j (z.getD j 0 + 1)

theorem bump_nil (j : ℕ) : bump [] j = [] := by simp [bump]

theorem bump_spec {n : ℕ} (a : Fin n → ℕ) (j : Fin n) :
    bump (List.ofFn a) j.val = List.ofFn (Rescale.inc a j) := by
  rw [bump,Raw.tab_get,List.set_ofFn]
  apply congrArg List.ofFn
  funext k
  by_cases hk : k = j <;> simp [Rescale.inc,hk]

/-- An in-range increment adds exactly two bits to the list encoding.
An out-of-range update leaves the list unchanged. -/
theorem bump_growth (z : List ℕ) (j : ℕ) :
    (encList encUnary (bump z j)).length ≤ (encList encUnary z).length + 2 := by
  unfold bump
  by_cases hj : j < z.length
  · rw [List.getD_eq_getElem _ _ hj]
    have h := length_encList_set_eq encUnary z j z[j] (z[j] + 1) (List.getElem?_eq_getElem hj)
    simp only [encUnary_apply,List.length_replicate] at h
    omega
  · rw [List.set_eq_of_length_le (Nat.le_of_not_gt hj)]
    exact Nat.le_add_right _ _

def bad (n : ℕ) (y : List ℚ) :=
  Selection.first n (fun j => decide (y.getD j 0 ≤ 0)) n

def step (A : RatTable) (z : List ℕ) :=
  let y := Projection.project A (z.map fun v : ℕ => (v : ℚ))
  let j := bad z.length y
  if j < z.length then bump z j else []

theorem step_nil (A : RatTable) : step A [] = [] := by simp [step]

theorem step_growth (A : RatTable) (z : List ℕ) :
    (encList encUnary (step A z)).length ≤ (encList encUnary z).length + 2 := by
  unfold step
  dsimp only
  split
  · exact bump_growth _ _
  · simp [length_encList]

def pick (d : ℕ) (z : List ℕ) :=
  Selection.first z.length (fun j => decide (z.getD j 0 = z.foldl max 0)) d

def scan (A : RatTable) :=
  pick A.numRows ((step A)^[4 * A.numRows ^ 3] (List.replicate A.numRows 0))

end WTAP.Frontier.Inner

/- InnerSpec.lean -/
/-!
Agreement with the mathematical scan. Both searches choose the least
eligible row. Uniqueness of the projected vector makes the tests independent
of the solution chosen for the normal equations.
-/
namespace WTAP.Frontier.Inner
open Cslib.LinearAlgebra WTAP.Time Finset

section
variable {n : ℕ} (f : ℕ → Bool) (s : Finset (Fin n)) (hf : ∀ i : Fin n, f i.val ↔ i ∈ s)
include hf

theorem first_min (d : ℕ) (hs : s.Nonempty) :
    Selection.first n f d = (s.min' hs).val := by
  let i := s.min' hs
  have he : (List.range n).find? f = some i.val := by
    refine List.find?_eq_some_iff_getElem.mpr ⟨(hf i).mpr (min'_mem _ _),
      i.val,by simp,List.getElem_range _,?_⟩
    intro j hj
    rw [List.getElem_range,Bool.not_eq_true',← Bool.not_eq_true]
    intro h
    exact Nat.not_le.mpr hj (min'_le s ⟨j,hj.trans i.isLt⟩ ((hf _).mp h))
  rw [Selection.first,he]
  rfl

theorem first_default (d : ℕ) (hs : ¬ s.Nonempty) : Selection.first n f d = d := by
  have he : (List.range n).find? f = none := by
    apply List.find?_eq_none.mpr
    intro j hj h
    exact hs ⟨⟨j,List.mem_range.mp hj⟩,(hf _).mp h⟩
  rw [Selection.first,he]
  rfl
end

theorem max_eq {n : ℕ} (z : Fin n → ℕ) :
    (List.ofFn z).foldl max 0 = univ.sup z := by
  change (0 :: List.ofFn z).max (by simp) = _
  apply le_antisymm
  · rw [List.max_le_iff]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Nat.zero_le _
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact Finset.le_sup (mem_univ i)
  · apply Finset.sup_le
    intro i _
    exact List.le_max_of_mem (by simp [List.mem_ofFn])

theorem pick_spec {n : ℕ} [NeZero n] (z : Fin n → ℕ) (d : ℕ) :
    pick d (List.ofFn z) = (Rescale.heaviest z).val := by
  rw [pick,List.length_ofFn,max_eq,Rescale.heaviest]
  apply first_min
  intro i
  simp

variable (A : RatTable) (B : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))

theorem bad_spec (h : ∀ i j, A.toMatrix i j = (B i j : ℚ))
    (z : Fin A.numRows → ℕ) (i : Fin A.numRows) :
    (Projection.project A ((List.ofFn z).map fun v : ℕ => (v : ℚ))).getD i.val 0 ≤ 0 ↔
      i ∈ univ.filter (fun j => Rescale.proj B z j ≤ 0) := by
  let v := (List.ofFn z).map fun a : ℕ => (a : ℚ)
  have he : Projection.vec (Projection.project A v) A.numRows = Rescale.proj B z := by
    apply Projection.eq_of_spec
    · simpa only [h] using (Rescale.ps B z).1
    · simpa only [h,Projection.vec,Projection.get,v,List.map_ofFn,Raw.tab_get,
        Function.comp_apply] using (Rescale.ps B z).2
  rw [mem_filter,and_iff_right (mem_univ i),← he]
  rfl

variable [NeZero A.numRows] (h : ∀ i j, A.toMatrix i j = (B i j : ℚ))
include h

theorem iter_spec (fuel : ℕ) (z : Fin A.numRows → ℕ) :
    pick A.numRows ((step A)^[fuel] (List.ofFn z)) =
      ((Rescale.scan B fuel z).1.map Fin.val).getD A.numRows := by
  induction fuel generalizing z with
  | zero => rw [Rescale.scan,Function.iterate_zero_apply,pick_spec]; rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply,Rescale.scan,step]
    simp only [List.length_ofFn,bad]
    let f := fun j => decide
      ((Projection.project A ((List.ofFn z).map fun v : ℕ => (v : ℚ))).getD j 0 ≤ 0)
    let s := univ.filter (fun j => Rescale.proj B z j ≤ 0)
    have ht : ∀ i : Fin A.numRows, f i.val ↔ i ∈ s := fun i =>
      decide_eq_true_iff.trans (bad_spec A B h z i)
    by_cases hs : s.Nonempty
    · rw [dite_eq_left hs,first_min f s ht _ hs,ite_eq_left (Fin.isLt _),bump_spec]
      exact ih _
    · rw [dite_eq_right hs,first_default f s ht _ hs,ite_eq_right (Nat.lt_irrefl _),
        Function.iterate_fixed (step_nil A)]
      simp [pick,Selection.first]

theorem scan_spec : scan A =
    ((Rescale.scan B (Rescale.rounds (Fin A.numRows)) (fun _ => 0)).1.map Fin.val).getD
      A.numRows := by
  simpa only [scan,Rescale.rounds,Fintype.card_fin,List.ofFn_const] using
    iter_spec A B h (4 * A.numRows ^ 3) (fun _ => 0)

end WTAP.Frontier.Inner

/- InnerTime.lean -/
/-!
Cost of the projected row scan. Each round solves a fresh rational
system. Only the unary counters survive to the next round, so two
additional bits per iteration suffice for the state growth bound.
-/
namespace WTAP.Frontier.Inner
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

abbrev countsEnc := encList encUnary

theorem bump_time : ComputableInPolyTime (fun z : List ℕ × ℕ => bump z.1 z.2)
    (encProd countsEnc encUnary) countsEnc := by
  have x := fst countsEnc encUnary
  have i := snd countsEnc encUnary
  exact listSetWithInput encUnary x i (unary_succ.comp (listGetDWithInput x i 0))

theorem bad_time : ComputableInPolyTime (fun z : ℕ × List ℚ => bad z.1 z.2)
    (encProd encUnary Projection.vectorEnc) encUnary := by
  have n := fst encUnary Projection.vectorEnc
  have x := fst (encProd encUnary Projection.vectorEnc) encUnary
  have q := listGetDWithInput x.snd' (snd _ _) 0
  exact Selection.first_time (f := fun z j => decide (z.2.getD j 0 ≤ 0)) n n
    (rat_le' q (const 0))

theorem step_time : ComputableInPolyTime (fun z : RatTable × List ℕ => step z.1 z.2)
    (encProd RatTable.enc countsEnc) countsEnc := by
  have table := fst RatTable.enc countsEnc
  have counts := snd RatTable.enc countsEnc
  have n := (length_list encUnary).comp counts
  have cast := mapWithInput (f := fun _ (v : ℕ) => (v : ℚ)) counts
    (rat_natCast.comp (unary_to_binary.comp (snd _ _)))
  have y := Projection.project_time.comp (table.prod cast)
  have i := bad_time.comp (n.prod y)
  simpa only [step,Function.comp_apply,decide_eq_true_eq] using
    (unary_lt.comp (i.prod n)).ite (bump_time.comp (counts.prod i)) (const [])

theorem pick_time : ComputableInPolyTime (fun z : ℕ × List ℕ => pick z.1 z.2)
    (encProd encUnary countsEnc) encUnary := by
  have n := (length_list encUnary).comp (snd encUnary countsEnc)
  have x := fst (encProd encUnary countsEnc) encUnary
  have k := listGetDWithInput x.snd' (snd _ _) 0
  exact Selection.first_time (f := fun z j => decide (z.2.getD j 0 = z.2.foldl max 0))
    n (fst _ _) (k.decide_eq' ((unary_foldl_max 0).comp x.snd'))

theorem scan_time : ComputableInPolyTime scan RatTable.enc encUnary := by
  have n : ComputableInPolyTime (fun A : RatTable => A.numRows) RatTable.enc encUnary := by
    polytime
  have r := unary_mul' (const 4) ((unary_pow 3).comp n)
  have init : ComputableInPolyTime (fun A : RatTable => List.replicate A.numRows 0)
      RatTable.enc countsEnc := replicate n (const 0)
  have loop := iterateWith_of_bounded_growth (step := step) id' r init step_time
    (.const 2) step_growth
  exact pick_time.comp (n.prod loop)

end WTAP.Frontier.Inner

/- OuterScale.lean -/
/-!
Keep exponents in unary and form the scaled table afresh for each scan.
The rational powers are computed from the corresponding unary counter,
so producing a row with large entries still costs polynomial time.
-/
namespace WTAP.Frontier.Outer
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

def scale (A : RatTable) (a : List ℕ) : RatTable :=
  ⟨A.numRows,A.numCols,(List.range A.numRows).map fun i =>
    (List.range A.numCols).map fun j => (2 : ℚ) ^ a.getD i 0 * A.entry i j⟩

theorem scale_time : ComputableInPolyTime (fun z : RatTable × List ℕ => scale z.1 z.2)
    (encProd RatTable.enc (encList encUnary)) RatTable.enc := by
  polytime [scale]

theorem scale_spec (A : RatTable) (M : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))
    (h : ∀ i j, A.toMatrix i j = (M i j : ℚ)) (a : Fin A.numRows → ℕ)
    (i : Fin A.numRows) (j : Fin A.numCols) :
    (scale A (List.ofFn a)).toMatrix i j = (Rescale.scaled M a i j : ℚ) := by
  have ha : (List.ofFn a).getD i.val 0 = a i := by
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  simp only [scale,Cslib.RowTable.toMatrix,Cslib.RowTable.entry,Projection.read_map]
  change (2 : ℚ) ^ (List.ofFn a).getD i.val 0 * A.toMatrix i j = _
  rw [ha,h]
  simp [Rescale.scaled]

end WTAP.Frontier.Outer

/- OuterLoop.lean -/
/-!
The persistent state of the outer loop is a list of row exponents.
A successful scan clears this list. Further iterations keep it empty.
On a nonempty matrix the initial list is nonempty, and every failed
scan increments exactly one exponent, preserving the length.
-/
namespace WTAP.Frontier.Outer
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM

variable (scan : RatTable → ℕ)

def step (A : RatTable) (a : List ℕ) :=
  let j := scan (scale A a)
  if j < a.length then Inner.bump a j else []

theorem step_growth (A : RatTable) (a : List ℕ) :
    (encList encUnary (step scan A a)).length ≤ (encList encUnary a).length + 2 := by
  unfold step
  dsimp only
  split
  · exact Inner.bump_growth _ _
  · simp [length_encList]

theorem iter_nil (A : RatTable) (fuel : ℕ) : (step scan A)^[fuel] [] = [] := by
  exact Function.iterate_fixed (show step scan A [] = [] by simp [step]) fuel

def runWith (A : RatTable) (B : ℕ) : Bool :=
  let a := (step scan A)^[A.numRows * B + 1] (List.replicate A.numRows 0)
  decide (a.length = 0)

variable (hscan : ∀ (A : RatTable) (M : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))
    [NeZero A.numRows], (∀ i j, A.toMatrix i j = (M i j : ℚ)) →
    scan A = ((Rescale.scan M (Rescale.rounds (Fin A.numRows)) (fun _ => 0)).1.map
      Fin.val).getD A.numRows)
variable (A : RatTable) (M : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))
    [NeZero A.numRows] (h : ∀ i j, A.toMatrix i j = (M i j : ℚ))

include hscan h
theorem iter_spec (fuel : ℕ) (a : Fin A.numRows → ℕ) :
    decide (((step scan A)^[fuel] (List.ofFn a)).length = 0) = (Rescale.outer M fuel a).1 := by
  induction fuel generalizing a with
  | zero => simp [Rescale.outer,NeZero.ne A.numRows]
  | succ fuel ih =>
    have hs : scan (scale A (List.ofFn a)) =
        ((Rescale.scan (Rescale.scaled M a) (Rescale.rounds (Fin A.numRows))
          (fun _ => 0)).1.map Fin.val).getD A.numRows :=
      @hscan (scale A (List.ofFn a)) (Rescale.scaled M a)
        (inferInstanceAs (NeZero A.numRows)) (scale_spec A M h a)
    rw [Function.iterate_succ_apply,Rescale.outer]
    rw [step]
    simp only [hs,List.length_ofFn]
    cases (Rescale.scan (Rescale.scaled M a) (Rescale.rounds (Fin A.numRows))
        (fun _ => 0)).1 with
    | none => simp [iter_nil]
    | some i => simp only [Option.map_some,Option.getD_some,ite_eq_left i.isLt,Inner.bump_spec,ih]

theorem runWith_spec (B : ℕ) : runWith scan A B = (Rescale.run M B).1 := by
  simpa only [runWith,Rescale.run,Fintype.card_fin,List.ofFn_const] using
    iter_spec scan hscan A M h (A.numRows * B + 1) (fun _ => 0)

end WTAP.Frontier.Outer

/- OuterTime.lean -/
/-!
Cost of bounded outer iteration. The number of calls to the scan is
polynomial in the row count and unary budget. Each iteration starts
from the original table and the current unary exponents.
-/
namespace WTAP.Frontier.Outer
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

variable (scan : RatTable → ℕ) (hscan : ComputableInPolyTime scan RatTable.enc encUnary)

include hscan in
theorem step_time : ComputableInPolyTime (fun z : RatTable × List ℕ => step scan z.1 z.2)
    (encProd RatTable.enc Inner.countsEnc) Inner.countsEnc := by
  have a := snd RatTable.enc Inner.countsEnc
  have n := (length_list encUnary).comp a
  have j := hscan.comp scale_time
  simpa only [step,Function.comp_apply,decide_eq_true_eq] using
    (unary_lt.comp (j.prod n)).ite (Inner.bump_time.comp (a.prod j)) (const [])

include hscan in
theorem runWith_time :
    ComputableInPolyTime (fun z : RatTable × ℕ => runWith scan z.1 z.2)
      (encProd RatTable.enc encUnary) encBool := by
  have A := fst RatTable.enc encUnary
  have n : ComputableInPolyTime (fun z : RatTable × ℕ => z.1.numRows)
      (encProd RatTable.enc encUnary) encUnary := by polytime
  have fuel := unary_succ.comp (unary_mul' n (snd _ _))
  have init : ComputableInPolyTime (fun z : RatTable × ℕ => List.replicate z.1.numRows 0)
      (encProd RatTable.enc encUnary) Inner.countsEnc := replicate n (const 0)
  have loop := iterateWith_of_bounded_growth (step := step scan) A fuel init
    (step_time scan hscan) (.const 2) (fun z => step_growth scan z.1)
  exact ((length_list encUnary).comp loop).decide_eq' (const 0)

def run (A : RatTable) (B : ℕ) := runWith Inner.scan A B

theorem run_time : ComputableInPolyTime (fun z : RatTable × ℕ => run z.1 z.2)
    (encProd RatTable.enc encUnary) encBool :=
  runWith_time Inner.scan Inner.scan_time

end WTAP.Frontier.Outer

/- Outer.lean -/
/-!
The polynomial-time rescaling test agrees with the mathematical run.
It decides strict feasibility whenever the supplied budget covers the
margin of some witness in the feasible case.
-/
namespace WTAP.Frontier.Outer
open WTAP.Time Cslib.LinearAlgebra

section Indexed
variable (A : RatTable) (M : Rescale.Matrix (Fin A.numRows) (Fin A.numCols))
    [NeZero A.numRows] (h : ∀ i j, A.toMatrix i j = (M i j : ℚ)) (B : ℕ)

include h
theorem run_spec : run A B = (Rescale.run M B).1 :=
  runWith_spec Inner.scan Inner.scan_spec A M h B

theorem run_iff_strict (hm : Rescale.strict M → Rescale.margin M B) :
    run A B = true ↔ Rescale.strict M := by
  rw [run_spec A M h B]
  exact (Rescale.run_spec M B hm).1

end Indexed

variable (A : RatTable) {J K : Type} [Fintype K]
    (M : Rescale.Matrix J K) (e : Fin A.numRows ≃ J) (f : Fin A.numCols ≃ K)

private theorem val_comp (v : K → ℝ) (i : Fin A.numRows) :
    Rescale.val (fun i j => M (e i) (f j)) (v ∘ f) i = Rescale.val M v (e i) :=
  Equiv.sum_comp f (fun k => (M (e i) k : ℝ) * v k)

/-- The scan order may depend on the numbering of rows. The strict
feasibility decision is invariant under relabeling of rows and columns. -/
theorem run_iff_strict_of_equiv [NeZero A.numRows]
    (h : ∀ i j, A.toMatrix i j = (M (e i) (f j) : ℚ))
    (B : ℕ) (hm : Rescale.strict M → Rescale.margin M B) :
    run A B = true ↔ Rescale.strict M := by
  let N := fun i j => M (e i) (f j)
  have hs : Rescale.strict N ↔ Rescale.strict M := by
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨v ∘ f.symm,?_⟩
      intro i
      obtain ⟨i,rfl⟩ := e.surjective i
      rw [← val_comp A M e f]
      simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using hv i
    · rintro ⟨v,hv⟩
      refine ⟨v ∘ f,fun i => ?_⟩
      unfold N
      rw [val_comp A M e f]
      exact hv _
  refine (run_iff_strict A N h B ?_).trans hs
  intro hn
  obtain ⟨v,hv⟩ := hm (hs.mp hn)
  refine ⟨v ∘ f,fun i => ?_⟩
  unfold N
  rw [val_comp A M e f]
  exact hv _

end WTAP.Frontier.Outer
