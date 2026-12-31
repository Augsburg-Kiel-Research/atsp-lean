/-
SPDX-License-Identifier: Apache-2.0
Adapted from Alimi-Moemke-Research/wtap-lean, commit
6df0fc79ac653f3561065491e1ebe4af4421e2c4, Uniform/Frontier.
The ATSP project extracts the general solver, groups related modules,
and removes application-specific interfaces and diagnostic commands.
See THIRD_PARTY.md for the source mapping and contributors.
-/
module

public import ATSP.Runtime.Hom.Separator

@[expose] public section

/- HomDecisionMatrix.lean -/
/-!
The strict alternative has one inequality per variable. Transpose the
equation lists into this order, preserving signed entries. Only their
maximum binary width and the two dimensions enter the unary iteration
budget.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable

def matrix (z : Data) : RatTable :=
  ⟨z.1,z.2.length,(List.range z.1).map fun i =>
    z.2.map fun t => (t.getD i 0 : ℚ)⟩

def width (z : Data) : ℕ := ((z.2.flatten.map Int.natAbs).foldl max 0).size

def budget (z : Data) : ℕ :=
  (z.1 + 1) * (width z + (z.2.length + z.2.length + z.1 + 1) + 2)

theorem matrix_time : ComputableInPolyTime matrix dataEnc RatTable.enc := by
  unfold dataEnc
  polytime [matrix]

theorem width_time : ComputableInPolyTime width dataEnc encUnary := by
  have a := (flatten encIntBin).comp (id' (encIn := dataEnc)).snd'
  exact binary_size.comp (Trimming.maximum_time.comp ((ComputableInPolyTime.map
    intBin_natAbs).comp a))

theorem budget_time : ComputableInPolyTime budget dataEnc encUnary := by
  have z := id' (encIn := dataEnc)
  have m := (length_list (encList encIntBin)).comp z.snd'
  have k := unary_succ.comp (unary_add' (unary_add' m m) z.fst')
  exact unary_mul' (unary_succ.comp z.fst') (unary_add' (unary_add' width_time k) (const 2))

variable {I J : Type} (cols : List I) (rows : List J)
  (M : I → J → ℤ) (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
  (hr : rows.Nodup) (mr : ∀ j, j ∈ rows)

include hc mc hr mr in
theorem matrix_spec :
    ∃ (e : Fin (matrix (encode cols rows M)).numRows ≃ I)
      (f : Fin (matrix (encode cols rows M)).numCols ≃ J), ∀ i j,
      (matrix (encode cols rows M)).toMatrix i j = (M (e i) (f j) : ℚ) := by
  let raw := (matrix (encode cols rows M)).rows
  change ∃ (e : Fin cols.length ≃ I)
      (f : Fin (rows.map (fun j => cols.map (fun i => M i j))).length ≃ J), ∀ i j,
      (raw.getD i.val []).getD j.val 0 = (M (e i) (f j) : ℚ)
  rw [List.length_map]
  refine ⟨Decision.enumeration cols hc mc,Decision.enumeration rows hr mr,?_⟩
  intro i j
  simp only [raw,matrix,encode,Projection.read_map,List.map_map,Function.comp_def]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,
      List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  rfl

include mc mr in
theorem width_spec (i : I) (j : J) : (M i j).natAbs ≤ 2 ^ width (encode cols rows M) := by
  let xs := (encode cols rows M).2.flatten.map Int.natAbs
  have h : (M i j).natAbs ∈ xs := by
    refine List.mem_map_of_mem (List.mem_flatten.mpr ?_)
    exact ⟨_,List.mem_map_of_mem (mr j),List.mem_map_of_mem (mc i)⟩
  have b : (M i j).natAbs ≤ xs.foldl max 0 := by
    rw [List.foldl_max_eq_max (List.ne_nil_of_mem h)]
    exact (List.le_max_of_mem h).trans (le_max_right _ _)
  exact b.trans (Nat.size_le.mp (le_refl (xs.foldl max 0).size)).le

include hc mc hr mr in
theorem budget_spec [Fintype I] [Fintype J] :
    budget (encode cols rows M) = Alternative.Margin.exponent (Alternative.Margin.Aux I J) I
      (width (encode cols rows M)) := by
  have hi : cols.length = Fintype.card I := by
    simpa using Fintype.card_congr (Decision.enumeration cols hc mc)
  have hj : rows.length = Fintype.card J := by
    simpa using Fintype.card_congr (Decision.enumeration rows hr mr)
  unfold budget
  simp only [Alternative.Margin.exponent,Alternative.Margin.width,Alternative.Margin.Aux,
    Fintype.card_option,Fintype.card_sum,encode,List.length_map,hi,hj]

end WTAP.Frontier.Hom

/- HomDecision.lean -/
/-!
Test feasibility of the normalized, nonnegative left kernel of a signed
integer matrix. Gordan's alternative gives a strict separator exactly
when no such kernel vector exists.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def test : Data → Bool := Bool.not ∘ ((fun p : Cslib.LinearAlgebra.RatTable × ℕ =>
  Outer.run p.1 p.2) ∘ fun z => (matrix z,budget z))

theorem test_time : ComputableInPolyTime test dataEnc encBool :=
  bool_not.comp (Outer.run_time.comp (matrix_time.prod budget_time))

theorem test_spec : Decides test := by
  intro I J _ _ _ cols rows M hc mc hr mr
  obtain ⟨e,f,hm⟩ := matrix_spec cols rows M hc mc hr mr
  have hs : Rescale.strict M ↔ ¬ ∃ x, Normal M x := by
    rw [normal_iff]
    exact ⟨fun ⟨v,hv⟩ => Alternative.excludes M v hv,Alternative.strict M⟩
  let : NeZero (matrix (encode cols rows M)).numRows :=
    ⟨Fin.pos_iff_nonempty.mpr (Nonempty.map e.symm inferInstance) |>.ne'⟩
  have hit := Outer.run_iff_strict_of_equiv (matrix (encode cols rows M))
    M e f hm (budget (encode cols rows M)) (by
      rw [budget_spec cols rows M hc mc hr mr]
      rintro ⟨v,hv⟩
      exact Alternative.Margin.quantitative (width_spec cols rows M mc mr) v hv)
  rw [test,Function.comp_apply,Function.comp_apply,Bool.not_eq_true',← Bool.not_eq_true,hit,hs,not_not]

end WTAP.Frontier.Hom

/- HomPrune.lean -/
/-!
Support deletion for normalized nonnegative kernel vectors. The rows
added to each query force exactly the discarded variables to zero.
Only a bit mask and a cursor survive from one query to the next.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Compress Turing.MultiTapeTM ComputableInPolyTime

def pruneQuery (z : Data) (mask : Tape) : Data :=
  (z.1,z.2 ++ (Prune.diagonal z.1 mask).map fun t => t.map fun b => if b then 1 else 0)

def pruneStep (oracle : Data → Bool) (z : Data) (s : ℕ × Tape) :=
  let trial := s.2.set s.1 true
  (s.1 + 1, if oracle (pruneQuery z trial) then trial else s.2)

def prune (oracle : Data → Bool) (z : Data) :=
  pruneQuery z (((pruneStep oracle z)^[z.1] (0,List.replicate z.1 false)).2)

theorem pruneQuery_time :
    ComputableInPolyTime (fun z : Data × Tape => pruneQuery z.1 z.2)
      (encProd dataEnc keyEnc) dataEnc := by
  have x := fst dataEnc keyEnc
  have bit : ComputableInPolyTime (fun b : Bool => if b then (1:ℤ) else 0) encBool encIntBin :=
    (id' (encIn := encBool)).ite (const 1) (const 0)
  have diag := (map (map bit)).comp (Prune.diagonal_time.comp (x.fst'.prod (snd _ _)))
  exact x.fst'.prod ((listAppend (encList encIntBin)).comp (x.snd'.prod diag))

variable {oracle : Data → Bool}

theorem pruneStep_time (ht : ComputableInPolyTime oracle dataEnc encBool) :
    ComputableInPolyTime (fun q : Data × (ℕ × Tape) => pruneStep oracle q.1 q.2)
      (encProd dataEnc Prune.stateEnc) Prune.stateEnc := by
  have s := snd dataEnc Prune.stateEnc
  have trial := listSetWithInput encBool s.snd' s.fst' (const true)
  have ok := ht.comp (pruneQuery_time.comp ((fst _ _).prod trial))
  exact (unary_succ.comp s.fst').prod (ok.ite trial s.snd')

theorem pruneStep_growth (z : Data) (s : ℕ × Tape) :
    (Prune.stateEnc (pruneStep oracle z s)).length ≤ (Prune.stateEnc s).length + 2 := by
  have h (xs : Tape) : (keyEnc xs).length = 3 * xs.length := by
    induction xs with
    | nil => simp [keyEnc]
    | cons b bs ih =>
      rw [keyEnc,length_encList,List.map_cons,List.sum_cons,← length_encList]
      change 2 * [b].length + 1 + (keyEnc bs).length = _
      rw [ih,List.length_cons]
      simp
      omega
  simp only [Prune.stateEnc,length_encProd,encUnary_apply,List.length_replicate,h,pruneStep]
  split
  · rw [List.length_set]; omega
  · omega

theorem prune_time (ht : ComputableInPolyTime oracle dataEnc encBool) :
    ComputableInPolyTime (prune oracle) dataEnc dataEnc := by
  have z := id' (encIn := dataEnc)
  have init : ComputableInPolyTime (fun x : Data => (0,List.replicate x.1 false))
      dataEnc Prune.stateEnc := (const 0).prod (replicate z.fst' (const false))
  have loop := iterateWith_of_bounded_growth (step := pruneStep oracle) z z.fst' init
    (pruneStep_time ht) (.const 2) pruneStep_growth
  exact pruneQuery_time.comp (z.prod loop.snd')

end WTAP.Frontier.Hom

/- HomPruneSpec.lean -/
/-!
A rejected deletion remains impossible on every smaller support. At
the end of the scan every surviving variable is therefore positive
in every normalized solution of the restricted system.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time BinarySystem Finset
open Prune (colsRows disabled)

variable {I J : Type} (cols : List I) (rows : List J) (M : I → J → ℤ)

private theorem map_cols {α : Type} {f : ℕ → α} {g : I → α}
    (h : ∀ i : Fin cols.length, f i.val = g (cols.get i)) :
    (List.range cols.length).map f = cols.map g := by
  rw [Codec.tabulate (g := g ∘ cols.get) h, ← List.map_ofFn,List.ofFn_get]

variable [DecidableEq I]

theorem pruneQuery_spec (hc : cols.Nodup) (S : Finset I) :
    pruneQuery (encode cols rows M) (disabled cols S) =
      encode cols (colsRows rows cols) (restrict M S) := by
  simp only [pruneQuery,encode,colsRows,ScheduleData.both,List.map_append,List.map_map,
    Function.comp_def,restrict,Sum.elim_inl,Sum.elim_inr,Prune.diagonal]
  refine congrArg (fun ds => (cols.length,(rows.map fun j => cols.map fun i => M i j) ++ ds)) ?_
  apply map_cols
  intro i
  apply map_cols
  intro j
  have he : cols[j.val] = cols[i.val] ↔ i.val = j.val := by
    change cols.get j = cols.get i ↔ _
    rw [(List.nodup_iff_injective_get.mp hc).eq_iff,Fin.ext_iff,eq_comm]
  unfold disabled
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  by_cases h : i.val = j.val
  · have h' : i = j := Fin.ext h
    subst j
    simp
  · simp [he,h]

variable [Fintype I] [Fintype J] [Nonempty I]
    {oracle : Data → Bool} (hd : Decides oracle)
    (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (mr : ∀ j, j ∈ rows)

include hd hc mc hr mr

theorem pruneTest (S : Finset I) :
    oracle (pruneQuery (encode cols rows M) (disabled cols S)) = true ↔ possible M S := by
  obtain ⟨hn,hm⟩ := Prune.colsRows_enum cols rows hc mc hr mr
  rw [pruneQuery_spec cols rows M hc,hd _ _ _ hc mc hn hm]
  exact exists_congr fun _ => restrict_iff

theorem pruneScan_spec (hf : ∃ x, Normal M x) (n : ℕ) (hn : n ≤ cols.length) :
    ∃ S, possible M S ∧
      (∀ x, Normal M x → pos x ⊆ S → ∀ i : Fin cols.length,
        i.val < n → cols.get i ∈ S → cols.get i ∈ pos x) ∧
      (pruneStep oracle (encode cols rows M))^[n] (0,List.replicate cols.length false) =
        (n,disabled cols S) := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hf
    exact ⟨univ,⟨x,hx,subset_univ _⟩,by simp,by rw [Prune.disabled_all]; rfl⟩
  | succ n ih =>
    obtain ⟨S,hS,hpos,he⟩ := ih (by omega)
    let k : Fin cols.length := ⟨n,hn⟩
    let T := S.erase (cols.get k)
    rw [Function.iterate_succ_apply',he]
    have hm : (disabled cols S).set n true = disabled cols T := Prune.disabled_set cols hc S k
    have ht := pruneTest cols rows M hd hc mc hr mr T
    by_cases h : possible M T
    · refine ⟨T,h,?_,?_⟩
      · intro x hx hsub i hi hit
        obtain ⟨hne,hiS⟩ := mem_erase.mp hit
        have hlt : i.val < n := by
          have hdiff : i.val ≠ n := fun e => hne (congrArg cols.get (Fin.ext e))
          omega
        exact hpos x hx (Subset.trans hsub (erase_subset _ _)) i hlt hiS
      · simp only [pruneStep,hm,ht.mpr h,ite_true]
    · refine ⟨S,hS,?_,?_⟩
      · intro x hx hsub i hi hiS
        by_cases hlt : i.val < n
        · exact hpos x hx hsub i hlt hiS
        have hik : i = k := Fin.ext (by change i.val = n; omega)
        rw [hik]
        by_contra hb
        exact h ⟨x,hx,fun j hj => mem_erase.mpr
          ⟨fun hje => hb (hje ▸ hj),hsub hj⟩⟩
      · simp only [pruneStep,hm,ht,h,ite_false]

theorem prune_spec (hf : ∃ x, Normal M x) :
    ∃ S, possible M S ∧
      (∀ x, Normal M x → pos x ⊆ S → ∀ i ∈ S, i ∈ pos x) ∧
      prune oracle (encode cols rows M) = encode cols (colsRows rows cols) (restrict M S) := by
  obtain ⟨S,hS,hpos,he⟩ := pruneScan_spec cols rows M hd hc mc hr mr hf cols.length le_rfl
  refine ⟨S,hS,?_,?_⟩
  · intro x hx hsub i hi
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (mc i)
    exact hpos x hx hsub k k.isLt hi
  · rw [prune,show (encode cols rows M).1 = cols.length from rfl,he]
    exact pruneQuery_spec cols rows M hc S

end WTAP.Frontier.Hom

/- HomRecoveryMath.lean -/
/-!
A minimal feasible support determines all coordinates. For each
positive coordinate use the same perturbation as in the quantitative
alternative. If that coordinate were free, support reduction would
produce a smaller feasible support. This proves uniqueness even for
signed solutions of the restricted equations.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Finset BinarySystem

variable {I J : Type} [Fintype I] [DecidableEq I]

theorem recovery (M : I → J → ℤ) (S : Finset I) (hp : possible M S)
    (hm : ∀ x, Normal M x → pos x ⊆ S → ∀ i ∈ S, i ∈ pos x) :
    ∃ x, Normal M x ∧ Normal (restrict M S) x ∧
      ∀ y : I → ℝ, (∑ i, y i) = 1 → (∀ j, ∑ i, (restrict M S i j : ℝ) * y i = 0) →
        y = x := by
  obtain ⟨x,hx,hs⟩ := hp
  have ht : Normal (restrict M S) x := restrict_iff.mpr ⟨hx,hs⟩
  refine ⟨x,hx,ht,?_⟩
  intro y hy he
  let g (i : I) := y i - x i
  have hg (j : J ⊕ I) : ∑ i, (restrict M S i j : ℝ) * g i = 0 := by
    simp only [g,mul_sub,sum_sub_distrib,he,ht.2.2,sub_self]
  have hoff (i : I) (hi : i ∉ pos x) : g i = 0 := by
    have hn : i ∉ S := fun h => hi (hm x hx hs i h)
    have h := hg (.inr i)
    rw [sum_eq_single i] at h
    · simpa [restrict,hn] using h
    · intro k _ hki
      simp [restrict,hki]
    · simp
  funext i
  apply sub_eq_zero.mp
  change g i = 0
  by_cases hi : i ∈ pos x
  · let T := fun j k => M k j
    have hlock : Alternative.Margin.Locked T i x := by
      by_contra hn
      obtain ⟨z,hz,hl⟩ := Alternative.Margin.shrink
        ⟨hx.1,hx.2.1,hx.2.2,(mem_filter.mp hi).2⟩ hn
      have hf : Normal M z := ⟨hz.1,hz.2.1,hz.2.2.1⟩
      exact hl.2 (Subset.trans hs (hm z hf (Subset.trans hl.1 hs)))
    exact hlock g hoff (by rw [show (∑ k, g k) = ∑ k, (y k - x k) from rfl,
      sum_sub_distrib,hy,hx.2.1,sub_self]) (fun j => hg (.inl j))
  · exact hoff _ hi

end WTAP.Frontier.Hom

/- HomRecoveryLinear.lean -/
/-!
Prepend the unit-sum equation to the signed kernel equations and
recover coordinates by rational elimination. The restricted system
has a unique solution even without the sign constraints.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput Cslib.LinearAlgebra.LinearSolveResult

def system (z : Data) : LinearSystemInput :=
  ⟨⟨z.2.length + 1,z.1,List.replicate z.1 1 :: z.2.map fun row =>
    row.map fun n : ℤ => (n : ℚ)⟩,
    1 :: List.replicate z.2.length 0⟩

def linear (z : Data) : List ℚ := Linear.output (system z)

private theorem system_time : ComputableInPolyTime system dataEnc LinearSystemInput.enc := by
  unfold dataEnc
  polytime [system]

theorem linear_time : ComputableInPolyTime linear dataEnc (encList encRat) := by
  have h := ratSolve_computableInPolyTime.comp system_time
  unfold linear Linear.output
  polytime

open Finset
variable {I J : Type} (cols : List I) (rows : List J) (M : I → J → ℤ)

private def table : LinearSystemInput :=
  ⟨⟨rows.length + 1,cols.length,List.replicate cols.length 1 ::
    rows.map fun j => cols.map fun i => (M i j : ℚ)⟩,
    1 :: List.replicate rows.length 0⟩

private theorem system_eq : system (encode cols rows M) = table cols rows M := by
  simp only [system,encode,table,List.length_map,List.map_map,Function.comp_def]

private theorem unit_entry (i : Fin cols.length) :
    (table cols rows M).matrix.toMatrix (0 : Fin (rows.length + 1)) i = 1 := by
  change (List.replicate cols.length (1 : ℚ)).getD i.val 0 = _
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_replicate]

private theorem entry (j : Fin rows.length) (i : Fin cols.length) :
    (table cols rows M).matrix.toMatrix j.succ i =
      (M (cols.get i) (rows.get j) : ℚ) := by
  change ((List.replicate cols.length (1 : ℚ) ::
    rows.map fun j => cols.map fun i => (M i j : ℚ)).getD (j.val + 1) []).getD i.val 0 = _
  rw [List.getD_cons_succ,List.getD_eq_getElem _ [] (by simp),List.getElem_map,
      List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  rfl

private theorem rhs (j : Fin rows.length) :
    (table cols rows M).rhs.getD j.succ.val 0 = 0 := by
  simp only [table,Fin.val_succ,List.getD_cons_succ]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_replicate]

variable [Fintype I]

private theorem equations (hn : cols.Nodup) (hc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (hd : ∀ j, j ∈ rows) (v : I → ℝ) :
    (∀ j : Fin (rows.length + 1), ∑ i : Fin cols.length,
      ((table cols rows M).matrix.toMatrix j i : ℝ) * v (cols.get i) =
      ((table cols rows M).rhs.getD j.val 0 : ℝ)) ↔
    (∑ i, v i) = 1 ∧ ∀ j, ∑ i, (M i j : ℝ) * v i = 0 := by
  rw [Fin.forall_fin_succ]
  apply and_congr
  · have h : (table cols rows M).rhs.getD 0 0 = 1 := rfl
    rw [← (Decision.enumeration cols hn hc).sum_comp]
    simp only [unit_entry,Fin.val_zero,h,Rat.cast_one,one_mul]
    rfl
  · rw [← (Decision.enumeration rows hr hd).forall_congr_right]
    apply forall_congr'
    intro j
    rw [rhs,Rat.cast_zero,← (Decision.enumeration cols hn hc).sum_comp]
    simp only [entry,Rat.cast_intCast]
    rfl

theorem linear_spec (hn : cols.Nodup) (hc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (hd : ∀ j, j ∈ rows)
    (x : I → ℝ) (hx : Normal M x)
    (hu : ∀ y : I → ℝ, (∑ i, y i) = 1 → (∀ j, ∑ i, (M i j : ℝ) * y i = 0) → y = x) :
    ∃ q : I → ℚ, linear (encode cols rows M) = cols.map q ∧ Schedule.System.cast q = x := by
  rw [linear,system_eq]
  let e := Decision.enumeration cols hn hc
  let w := Linear.output (table cols rows M)
  obtain ⟨hlen,hw⟩ := Linear.output_spec (table cols rows M) (fun i => x (cols.get i))
    ((equations cols rows M hn hc hr hd x).mpr hx.2)
  change w.length = cols.length at hlen
  let q := fun i => w.getD (e.symm i).val 0
  have hq (i : Fin cols.length) : q (cols.get i) = w.getD i.val 0 := by
    change w.getD (e.symm (e i)).val 0 = _
    rw [e.symm_apply_apply]
  refine ⟨q,?_,?_⟩
  · apply List.ext_getElem (show w.length = (cols.map q).length by rw [List.length_map, hlen])
    intro i hi hj
    rw [List.getElem_map]
    change w[i] = q (cols.get ⟨i,by omega⟩)
    rw [hq,List.getD_eq_getElem _ _ hi]
  · have h := (equations cols rows M hn hc hr hd (Schedule.System.cast q)).mp (by
      intro j
      simp only [Schedule.System.cast,hq]
      exact hw j)
    exact hu _ h.1 h.2

-- Fractional, redundant, signed, empty, and inconsistent systems.

end WTAP.Frontier.Hom

/- HomSolve.lean -/
/-!
Decide and solve the normalized nonnegative kernel problem over signed
integer matrices. The success branch recovers an exact rational vector.
The failure branch rules out even a real solution.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def answer (z : Data) : Bool × List ℚ :=
  if test z then (true,linear (prune test z)) else (false,[])

theorem answer_time : ComputableInPolyTime answer dataEnc (encProd encBool (encList encRat)) :=
  test_time.ite ((const true).prod (linear_time.comp (prune_time test_time))) (const (false,[]))

theorem answer_spec {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (cols : List I) (rows : List J) (M : I → J → ℤ)
    (hn : cols.Nodup) (hc : ∀ i, i ∈ cols) (hr : rows.Nodup) (hd : ∀ j, j ∈ rows) :
    (∃ q : I → ℚ, answer (encode cols rows M) = (true,cols.map q) ∧
      Normal M (Schedule.System.cast q)) ∨
    (answer (encode cols rows M) = (false,[]) ∧ ¬ ∃ x, Normal M x) := by
  classical
  have ht := test_spec cols rows M hn hc hr hd
  unfold answer
  split
  · next h =>
      obtain ⟨S,hS,hm,he⟩ := prune_spec cols rows M test_spec hn hc hr hd (ht.mp h)
      obtain ⟨x,hx,hxS,hu⟩ := recovery M S hS hm
      obtain ⟨hr',hd'⟩ := Prune.colsRows_enum cols rows hn hc hr hd
      obtain ⟨q,hq,hcast⟩ := linear_spec cols (Prune.colsRows rows cols)
        (restrict M S) hn hc hr' hd' x hxS hu
      exact Or.inl ⟨q,by rw [he,hq],by rwa [hcast]⟩
  · next h => exact Or.inr ⟨rfl,mt ht.mpr h⟩

end WTAP.Frontier.Hom
