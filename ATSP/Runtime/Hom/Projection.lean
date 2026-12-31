/-
SPDX-License-Identifier: Apache-2.0
Adapted from Alimi-Moemke-Research/wtap-lean, commit
6df0fc79ac653f3561065491e1ebe4af4421e2c4, Uniform/Frontier.
The ATSP project extracts the general solver, groups related modules,
and removes application-specific interfaces and diagnostic commands.
See THIRD_PARTY.md for the source mapping and contributors.
-/
module

public import ATSP.Runtime.Hom.Kernel
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination

@[expose] public section

/- Projection.lean -/
/-!
Project onto the column space of a rational matrix. Normal equations
always have a solution, even in rank-deficient or empty dimensions.
Only the projected vector must be unique. This is the projection
characterized by the two conclusions of Time.Rescale.ps.
-/
namespace WTAP.Frontier.Projection
open Cslib.LinearAlgebra Matrix

theorem normal_exists {J K : Type} [Fintype J] [Fintype K] (A : Matrix J K ℚ) (z : J → ℚ) :
    ∃ x, (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ z := by
  have eq : LinearMap.range (Aᵀ * A).mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [finrank_range_mulVecLin,finrank_range_mulVecLin,rank_transpose,rank_transpose_mul_self]
  have h : Aᵀ *ᵥ z ∈ LinearMap.range (Aᵀ * A).mulVecLin := eq.symm ▸
    (show Aᵀ *ᵥ z ∈ LinearMap.range Aᵀ.mulVecLin from ⟨z,rfl⟩)
  exact h

theorem unique {J K : Type} [Fintype J] [Fintype K] (A : Matrix J K ℚ) {x y : K → ℚ}
    (h : (Aᵀ * A) *ᵥ x = (Aᵀ * A) *ᵥ y) : A *ᵥ x = A *ᵥ y := by
  have hker : x - y ∈ LinearMap.ker (Aᵀ * A).mulVecLin := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,h,sub_self]
  rwa [ker_mulVecLin_transpose_mul_self,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,
    sub_eq_zero] at hker

def sum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
def get (z : List ℚ) (i : ℕ) := z.getD i 0
def gram (A : RatTable) (i j : ℕ) :=
  sum A.numRows fun k => A.entry k i * A.entry k j
def normal (A : RatTable) (z : List ℚ) : LinearSystemInput :=
  ⟨⟨A.numCols,A.numCols,(List.range A.numCols).map fun i =>
    (List.range A.numCols).map (gram A i)⟩,
   (List.range A.numCols).map fun i => sum A.numRows fun k => A.entry k i * get z k⟩
def coeff (A : RatTable) (z : List ℚ) :=
  (ratSolve (normal A z)).solution.getD []
def project (A : RatTable) (z : List ℚ) :=
  let v := coeff A z
  (List.range A.numRows).map fun i => sum A.numCols fun j => A.entry i j * get v j

theorem read_map {α : Type} {n : ℕ} (f : ℕ → α) (a : α) (i : Fin n) :
    ((List.range n).map f).getD i.val a = f i.val := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_range]

theorem sum_eq (n : ℕ) (f : ℕ → ℚ) : sum n f = ∑ j : Fin n, f j.val := by
  rw [sum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]

variable (A : RatTable) (z : List ℚ)
def vec (z : List ℚ) (n : ℕ) := fun i : Fin n => get z i.val

theorem gram_eq : (normal A z).matrix.toMatrix = A.toMatrixᵀ * A.toMatrix := by
  ext i j
  simp only [normal,Cslib.RowTable.toMatrix,Cslib.RowTable.entry,
    read_map,gram,sum_eq]
  rfl

theorem rhs_eq : vec (normal A z).rhs A.numCols = A.toMatrixᵀ *ᵥ vec z A.numRows := by
  funext i
  simp only [normal,vec,get,read_map,sum_eq,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  rfl

theorem coeff_spec : (A.toMatrixᵀ * A.toMatrix) *ᵥ vec (coeff A z) A.numCols =
    A.toMatrixᵀ *ᵥ vec z A.numRows := by
  have sol := ratSolve_spec (normal A z)
  have ex : ∃ v, (normal A z).matrix.toMatrix *ᵥ v = vec (normal A z).rhs A.numCols := by
    rw [gram_eq,rhs_eq]
    exact normal_exists _ _
  rw [← gram_eq A z,← rhs_eq]
  unfold coeff
  cases h : (ratSolve (normal A z)).solution with
  | none => exact (sol.2.mp h ex).elim
  | some v => exact (sol.1 v h).2

theorem project_eq : vec (project A z) A.numRows =
    A.toMatrix *ᵥ vec (coeff A z) A.numCols := by
  funext i
  simp only [vec,project,get,read_map,sum_eq,Matrix.mulVec,dotProduct]
  rfl

theorem project_spec :
    (∃ x, vec (project A z) A.numRows = A.toMatrix *ᵥ x) ∧
    A.toMatrixᵀ *ᵥ (vec z A.numRows - vec (project A z) A.numRows) = 0 := by
  rw [project_eq]
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [mulVec_sub,mulVec_mulVec,coeff_spec,sub_self]

/-- Equality with any projection satisfying the two sum identities
in Time.Rescale.ps. No side condition on the rank is needed. -/
theorem eq_of_spec (y : Fin A.numRows → ℚ)
    (hy : ∃ v : Fin A.numCols → ℚ, ∀ i, y i = ∑ j, A.toMatrix i j * v j)
    (ho : ∀ j, ∑ i, (vec z A.numRows i - y i) * A.toMatrix i j = 0) :
    vec (project A z) A.numRows = y := by
  obtain ⟨v,hv⟩ := hy
  have he : y = A.toMatrix *ᵥ v := funext hv
  have h : A.toMatrixᵀ *ᵥ (vec z A.numRows - y) = 0 := by
    rw [mulVec_transpose]
    exact funext ho
  rw [he,mulVec_sub,mulVec_mulVec,sub_eq_zero] at h
  rw [project_eq,he]
  exact unique _ ((coeff_spec A z).trans h)

end WTAP.Frontier.Projection

/- ProjectionTime.lean -/
/-!
Cost of forming and solving the normal equations, then multiplying
the original matrix by the selected rational coefficient vector.
-/
namespace WTAP.Frontier.Projection
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput Cslib.LinearAlgebra.LinearSolveResult

abbrev vectorEnc := encList encRat
abbrev inputEnc := encProd RatTable.enc vectorEnc

theorem normal_time : ComputableInPolyTime (fun z : RatTable × List ℚ => normal z.1 z.2)
    inputEnc LinearSystemInput.enc := by
  unfold inputEnc vectorEnc
  polytime [normal,gram,sum,get]

theorem coeff_time : ComputableInPolyTime (fun z : RatTable × List ℚ => coeff z.1 z.2)
    inputEnc vectorEnc := by
  have h := ratSolve_computableInPolyTime.comp normal_time
  unfold coeff
  polytime

theorem project_time : ComputableInPolyTime (fun z : RatTable × List ℚ => project z.1 z.2)
    inputEnc vectorEnc := by
  have h := coeff_time
  unfold inputEnc vectorEnc at h ⊢
  polytime [project,sum,get]

end WTAP.Frontier.Projection

/- LinearField.lean -/
/-!
CSLib's exact elimination detects consistency over the rationals. A real
solution of the same rational equations suffices. Apply a rational-linear
retraction to each coordinate to prove consistency. Only the executable
elimination is used to compute the returned coordinates.
-/
namespace WTAP.Frontier.Linear
open Cslib.LinearAlgebra Matrix

/-- Rational equations with a real solution have a rational solution. -/
theorem descend {I J : Type} [Fintype I] (A : Matrix J I ℚ) (b : J → ℚ)
    (x : I → ℝ) (hx : ∀ j, ∑ i, (A j i : ℝ) * x i = b j) :
    ∃ q, A *ᵥ q = b := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  have fixed (v : ℚ) : p (v : ℝ) = v := LinearMap.congr_fun hp v
  have mul (v : ℚ) (w : ℝ) : p ((v : ℝ) * w) = v * p w := by
    rw [← Rat.smul_def, p.map_smul, smul_eq_mul]
  refine ⟨fun i => p (x i), ?_⟩
  funext j
  change ∑ i, A j i * p (x i) = b j
  simpa only [map_sum,mul,fixed] using congrArg p (hx j)

def output (z : LinearSystemInput) := (ratSolve z).solution.getD []

theorem output_spec (z : LinearSystemInput) (x : Fin z.matrix.numCols → ℝ)
    (hx : ∀ j : Fin z.matrix.numRows,
      ∑ i, (z.matrix.toMatrix j i : ℝ) * x i = (z.rhs.getD j.val 0 : ℝ)) :
    (output z).length = z.matrix.numCols ∧
    ∀ j : Fin z.matrix.numRows, ∑ i, (z.matrix.toMatrix j i : ℝ) *
      ((output z).getD i.val 0 : ℝ) = (z.rhs.getD j.val 0 : ℝ) := by
  have sol := ratSolve_spec z
  have ex := descend z.matrix.toMatrix (fun j => z.rhs.getD j.val 0) x hx
  unfold output
  cases h : (ratSolve z).solution with
  | none => exact (sol.2.mp h ex).elim
  | some v =>
    obtain ⟨hlen,hv⟩ := sol.1 v h
    refine ⟨hlen, fun j => ?_⟩
    have eq : ∑ i, z.matrix.toMatrix j i * v.getD i.val 0 = z.rhs.getD j.val 0 := congrFun hv j
    simpa only [Rat.cast_sum,Rat.cast_mul,Option.getD_some] using congrArg (fun q : ℚ => (q : ℝ)) eq

end WTAP.Frontier.Linear

/- First.lean -/
/-!
Select the first successful test in increasing address order. The
default address is a parameter. This covers ties at bin boundaries,
empty scans and missing parents with the original scan semantics.
-/
namespace WTAP.Frontier.Selection
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

def first (n : ℕ) (f : ℕ → Bool) (d : ℕ) := ((List.range n).find? f).getD d

theorem first_bound (n : ℕ) (f : ℕ → Bool) (d : ℕ) : first n f d ≤ d + n := by
  unfold first
  cases h : (List.range n).find? f with
  | none => exact Nat.le_add_right _ _
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    exact hi.le.trans (Nat.le_add_left _ _)

theorem readFirst (xs : List ℕ) (f : ℕ → Bool) (d : ℕ) :
    ((xs.filter f ++ [d]).getD 0 0) = (xs.find? f).getD d := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a <;> simp [h,← ih]

theorem first_time {γ : Type} {src : γ ↪ Tape} {n d : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hf : ComputableInPolyTime (fun z : γ × ℕ => f z.1 z.2) (encProd src encUnary) encBool) :
    ComputableInPolyTime (fun z => first (n z) (f z) (d z)) src encUnary := by
  have xs := filterWithInput (test := f) (range.comp hn) hf
  have ys := (listAppend encUnary).comp (xs.prod ((cons encUnary).comp (hd.prod (const []))))
  apply (listGetDWithInput ys (const 0) 0).of_enc_eq
  intro z
  exact congrArg encUnary (readFirst (List.range (n z)) (f z) (d z)).symm

end WTAP.Frontier.Selection

/- RescaleCore.lean -/
/-!
The mathematical rescaling algorithm from Time.Rescale and Time.RescaleOuter.
A rational solution of the normal equations defines the specification of
the projection. The executable implementation can use any such solution
by WTAP.Frontier.Projection.eq_of_spec.
-/
noncomputable section
namespace WTAP.Time.Rescale
open Finset
variable {J K : Type} [Fintype J] [Fintype K]

abbrev Matrix (J K : Type) := J → K → ℤ
def val (A : Matrix J K) (v : K → ℝ) (i : J) := ∑ k, (A i k : ℝ) * v k
def strict (A : Matrix J K) := ∃ v, ∀ i, 0 < val A v i
def margin (A : Matrix J K) (B : ℕ) :=
  ∃ v, ∀ i, 1 ≤ val A v i ∧ val A v i ≤ 2^B

variable (A : Matrix J K)

open Matrix in
theorem proj_exists (z : J → ℕ) :
    ∃ y : J → ℚ, (∃ v : K → ℚ, ∀ j, y j = ∑ k, (A j k : ℚ) * v k) ∧
    ∀ k, ∑ j, ((z j : ℚ) - y j) * (A j k : ℚ) = 0 := by
  let M := _root_.Matrix.of fun (i : J) (k : K) => (A i k : ℚ)
  let c (i : J) := (z i : ℚ)
  obtain ⟨v,hv⟩ := WTAP.Frontier.Projection.normal_exists M c
  refine ⟨M *ᵥ v, ⟨v,fun _ => rfl⟩,?_⟩
  have h : Mᵀ *ᵥ (c - M *ᵥ v) = 0 := by
    rw [mulVec_sub,mulVec_mulVec,hv,sub_self]
  rw [mulVec_transpose] at h
  exact fun k => congrFun h k

def proj (z : J → ℕ) := (proj_exists A z).choose

theorem ps (z : J → ℕ) :
    (∃ v : K → ℚ, ∀ j, proj A z j = ∑ k, (A j k : ℚ) * v k) ∧
    ∀ k, ∑ j, ((z j : ℚ) - proj A z j) * (A j k : ℚ) = 0 :=
  (proj_exists A z).choose_spec

variable [LinearOrder J]

def inc (z : J → ℕ) (i j : J) := z j + if j = i then 1 else 0

variable [Nonempty J]

def heaviest (z : J → ℕ) : J :=
  ((univ.filter fun i => z i = univ.sup z).min' (by
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup univ univ_nonempty z
    exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩))

def rounds (J : Type) [Fintype J] := 4 * (Fintype.card J)^3

/-- Each increment makes one projection and the last iteration makes
the cut. A return value of none means a strict point was found. -/
def scan : ℕ → (J → ℕ) → Option J × ℕ
  | 0, z => (some (heaviest z),1)
  | r+1, z =>
    let y := proj A z
    let bad := univ.filter (fun j => y j ≤ 0)
    if h : bad.Nonempty then
      let out := scan r (inc z (bad.min' h))
      (out.1,1 + out.2)
    else (none,1)

def outcome (A : Matrix J K) : Option J → Prop
  | none => strict A
  | some i => ∀ v, (∀ j, 0 < val A v j ∧ val A v j ≤ 1) → val A v i ≤ 1/2

def scaled (a : J → ℕ) : Matrix J K := fun i k => 2^(a i) * A i k

def outer : ℕ → (J → ℕ) → Bool × ℕ
  | 0, _ => (false,0)
  | fuel+1, a =>
    let t := scan (scaled A a) (rounds J) (fun _ => 0)
    match t.1 with
    | none => (true,t.2)
    | some i =>
      let r := outer fuel (inc a i)
      (r.1,t.2+r.2)

def run (B : ℕ) := outer A (Fintype.card J*B + 1) (fun _ => 0)

end WTAP.Time.Rescale
end

/- RescaleSpec.lean -/
/-!
Rescaling correctness and projection count, ported from Time.RescaleCut,
Time.Rescale and Time.RescaleOuter. A bound on the margin under strict
feasibility suffices for completeness.
-/
noncomputable section
namespace WTAP.Time.Rescale
open Finset

theorem cut {J : Type} [Fintype J] (z : J → ℕ) (y : J → ℚ) (i : J)
    (hz : ∑ j, z j = 4 * (Fintype.card J)^3)
    (hy : ∑ j, (y j)^2 ≤ 4 * (Fintype.card J : ℚ)^3)
    (hi : ∀ j, z j ≤ z i)
    (p : J → ℝ) (hp : ∀ j, 0 < p j ∧ p j ≤ 1)
    (hdot : ∑ j, (z j : ℝ) * p j = ∑ j, (y j : ℝ) * p j) :
    p i ≤ 1/2 := by
  let n : ℝ := Fintype.card J
  have hn : 0 < n := by
    have := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨i⟩)
    unfold n; exact_mod_cast this
  have hzi : 4*n^2 ≤ z i := by
    have hs : ∑ j, z j ≤ Fintype.card J * z i := by
      simpa using sum_le_sum (s := (univ : Finset J)) (fun j _ => hi j)
    rw [hz] at hs
    have hu : 4*n^3 ≤ n * z i := by unfold n; exact_mod_cast hs
    apply (mul_le_mul_iff_right₀ hn).mp
    linarith only [hu]
  have hy' : ∑ j, (y j : ℝ)^2 ≤ 4*n^3 := by
    unfold n
    have h := (Rat.cast_le (K := ℝ)).mpr hy
    have hs : ((∑ j, y j ^ 2 : ℚ) : ℝ) = ∑ j, ((y j ^ 2 : ℚ) : ℝ) :=
      map_sum (Rat.castHom ℝ) (fun j => y j ^ 2) univ
    rw [hs] at h
    push_cast at h
    exact h
  have hp' : ∑ j, p j ^ 2 ≤ n := by
    have hl (j : J) : p j ^ 2 ≤ 1 := by
      nlinarith only [(hp j).1,(hp j).2]
    simpa [n] using sum_le_sum (s := (univ : Finset J)) (fun j _ => hl j)
  have hc := (sum_mul_sq_le_sq_mul_sq univ (fun j => (y j : ℝ)) p).trans
    (mul_le_mul hy' hp' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [← hdot] at hc
  have huv : (∑ j, (z j : ℝ) * p j) ≤ 2*n^2 := by
    nlinarith only [hc,sq_nonneg n]
  have hu := (mul_le_mul_of_nonneg_right hzi (hp i).1.le).trans
    (single_le_sum (f := fun j => (z j : ℝ)*p j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hp j).1.le) (mem_univ i))
  apply (mul_le_mul_iff_right₀ (show 0 < 4*n^2 by positivity)).mp
  linarith only [hu,huv]

variable {J K : Type} [Fintype J] [Fintype K] (A : Matrix J K)

section Inner

theorem identity (z w : J → ℕ) :
    ∑ i, (z i : ℚ) * proj A w i = ∑ i, proj A z i * proj A w i := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  obtain ⟨v,hv⟩ := (ps A w).1
  simp only [← sub_mul]
  simp only [hv,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by rw [← sum_mul, (ps A z).2, zero_mul]

theorem real_identity (z : J → ℕ) (v : K → ℝ) :
    ∑ i, (z i : ℝ) * val A v i = ∑ i, (proj A z i : ℝ) * val A v i := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp only [← sub_mul]
  simp only [val,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  have hs := congrArg (Rat.castHom ℝ) ((ps A z).2 k)
  simp only [map_sum,map_mul,map_sub,map_intCast,map_natCast,map_zero] at hs
  change (∑ j, ((z j : ℝ) - (proj A z j : ℝ)) * (A j k : ℝ)) = 0 at hs
  rw [← sum_mul,hs,zero_mul]

theorem success (z : J → ℕ) (h : ∀ i, 0 < proj A z i) : strict A := by
  obtain ⟨v,hv⟩ := (ps A z).1
  refine ⟨fun k => (v k : ℝ),fun i => ?_⟩
  have hh := (Rat.cast_pos (K := ℝ)).mpr (h i)
  rw [hv] at hh
  have hsum := map_sum (Rat.castHom ℝ) (fun k => (A i k : ℚ)*v k) univ
  change ((∑ k, (A i k : ℚ)*v k : ℚ) : ℝ) = ∑ k, ((↑(A i k)*v k : ℚ) : ℝ) at hsum
  rw [hsum] at hh
  push_cast at hh
  exact hh

def energy (z : J → ℕ) := ∑ i, proj A z i ^ 2

theorem init_energy : energy A (fun _ => 0) = 0 := by
  have h := identity A (fun _ => 0) (fun _ => 0)
  simpa [energy, sq] using h.symm

variable [LinearOrder J]

theorem inc_sum (z : J → ℕ) (i : J) :
    (∑ j, inc z i j) = (∑ j, z j) + 1 := by simp [inc,sum_add_distrib]

/-- If the projected count at i is nonpositive, one more copy of the
i-th coordinate increases squared norm by at most one. -/
theorem energy_step (z : J → ℕ) (i : J) (hi : proj A z i ≤ 0) :
    energy A (inc z i) ≤ energy A z + 1 := by
  let w := inc z i
  let t (j : J) : ℚ := if j = i then 1 else 0
  have he : (∑ j, ((proj A z j + t j) * proj A w j)) = energy A w := by
    simp only [add_mul,sum_add_distrib]
    rw [← identity A z w]
    simp only [energy,sq]
    rw [← identity A w w]
    simp [w,t,inc,add_mul,sum_add_distrib]
  have hpos : (∑ j, proj A w j ^ 2) ≤ (∑ j, (proj A z j + t j)^2) := by
    have hh := sum_nonneg (s := univ) (fun j _ => sq_nonneg
      ((proj A z j + t j) - proj A w j))
    simp only [sub_sq, mul_assoc, sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
    unfold energy at he
    linarith only [hh,he]
  refine hpos.trans ?_
  simp only [add_sq, sum_add_distrib]
  simp [energy,t]
  linarith

variable [Nonempty J]

theorem heaviest_max (z : J → ℕ) (j : J) : z j ≤ z (heaviest z) := by
  have hmem : heaviest z ∈ univ.filter (fun i => z i = univ.sup z) := min'_mem _ _
  have ht := (mem_filter.mp hmem).2
  rw [ht]
  exact le_sup (mem_univ _)

theorem scan_spec (r : ℕ) (z : J → ℕ)
    (ht : (∑ j, z j) + r = rounds J)
    (he : energy A z ≤ ((∑ j, z j : ℕ) : ℚ)) :
    outcome A (scan A r z).1 ∧ (scan A r z).2 ≤ r+1 := by
  induction r generalizing z with
  | zero =>
    simp only [scan,outcome,le_refl,and_true]
    intro v hv
    rw [Nat.add_zero] at ht
    rw [ht,rounds] at he
    push_cast at he
    exact cut z (proj A z) _ ht he (heaviest_max z) _ hv (real_identity A z v)
  | succ r ih =>
    rw [scan]; dsimp only
    split
    next h =>
      let i := (univ.filter (fun j => proj A z j ≤ 0)).min' h
      have hi : proj A z i ≤ 0 := (mem_filter.mp (min'_mem (univ.filter (fun j => proj A z j ≤ 0)) h)).2
      have hs := energy_step A z i hi
      obtain ⟨hg,hc⟩ := ih (inc z i) (by rw [inc_sum];omega)
        (by rw [inc_sum,Nat.cast_add,Nat.cast_one];exact hs.trans (add_le_add he le_rfl))
      exact ⟨hg,by change 1 + (scan A r (inc z i)).2 ≤ _; omega⟩
    next h =>
      refine ⟨success A z (fun i => ?_),by simp⟩
      exact lt_of_not_ge (fun hh => h ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)

end Inner

omit [Fintype J] in
theorem val_scaled (a : J → ℕ) (v : K → ℝ) (i : J) :
    val (scaled A a) v i = 2^(a i) * val A v i := by
  simp [scaled,val,mul_sum,mul_assoc]

omit [Fintype J] in
theorem unscale {a : J → ℕ} (h : strict (scaled A a)) : strict A := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v,fun j => ?_⟩
  have hh := hv j
  rw [val_scaled] at hh
  exact pos_of_mul_pos_right hh (by positivity)

def good (a : J → ℕ) (B : ℕ) :=
  ∀ v, (∀ j, 1 ≤ val A v j ∧ val A v j ≤ 2^B) →
        ∀ j, val (scaled A a) v j ≤ 2^B

omit [Fintype J] in
theorem good_zero (B : ℕ) : good A (fun _ => 0) B := by
  intro v hv j
  simpa [val_scaled] using (hv j).2

variable [LinearOrder J]
omit [Fintype J] in
theorem good_next {a : J → ℕ} {B : ℕ} (hg : good A a B) (i : J)
    (hi : outcome (scaled A a) (some i)) : good A (inc a i) B := by
  intro v hv j
  have hv' (k : J) : 0 < val (scaled A a) v k := by
    rw [val_scaled]
    exact mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hv k).1)
  have he (k : J) :
      val (scaled A a) (fun l => v l / 2^B) k = val (scaled A a) v k / 2^B := by
    simp only [val,div_eq_mul_inv,sum_mul,mul_assoc]
  have hcut : val (scaled A a) v i / 2^B ≤ 1/2 := by
    rw [← he]
    apply hi (fun l => v l / 2^B)
    intro k
    rw [he]
    exact ⟨div_pos (hv' k) (by positivity), (div_le_one (by positivity)).mpr (hg v hv k)⟩
  have hhalf := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^B)).mp hcut
  rw [val_scaled,inc]
  by_cases h : j = i
  · rw [h, ite_eq_left rfl,pow_succ]
    rw [val_scaled] at hhalf
    linarith only [hhalf]
  · rw [ite_eq_right h,Nat.add_zero,← val_scaled]
    exact hg v hv j

omit [LinearOrder J] in
theorem impossible {a : J → ℕ} {B : ℕ} (hg : good A a B)
    (hh : Fintype.card J * B < ∑ j, a j) : ¬margin A B := by
  rintro ⟨v,hv⟩
  apply hh.not_ge
  have hab (j : J) : a j ≤ B := by
    have h := hg v hv j
    rw [val_scaled] at h
    have hle : (2:ℝ)^(a j) ≤ 2^B :=
      (le_mul_of_one_le_right (by positivity) (hv j).1).trans h
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hle
  simpa using sum_le_sum (s := (univ : Finset J)) (fun j _ => hab j)

variable [Nonempty J]

theorem outer_spec {B : ℕ} (fuel : ℕ) (a : J → ℕ) (hg : good A a B)
    (hn : Fintype.card J * B < (∑ j, a j) + fuel) :
    ((outer A fuel a).1 = true → strict A) ∧
    (margin A B → (outer A fuel a).1 = true) ∧
    (outer A fuel a).2 ≤ fuel * (rounds J + 1) := by
  induction fuel generalizing a with
  | zero =>
    rw [Nat.add_zero] at hn
    simp [outer,impossible A hg hn]
  | succ fuel ih =>
    obtain ⟨hs,hc⟩ := scan_spec (scaled A a) (rounds J) (fun _ => 0)
      (by simp) (by simp [init_energy])
    rw [outer]
    dsimp only
    cases he : (scan (scaled A a) (rounds J) (fun _ => 0)).1 with
    | none =>
      rw [he] at hs
      exact ⟨fun _ => unscale A hs,fun _ => rfl,hc.trans
        (by rw [Nat.succ_mul];omega)⟩
    | some i =>
      rw [he] at hs
      obtain ⟨ha,hb,ht⟩ := ih (inc a i) (good_next A hg i hs) (by rw [inc_sum];omega)
      refine ⟨ha,hb,?_⟩
      rw [Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hc ht

theorem run_spec (B : ℕ) (h : strict A → margin A B) :
    ((run A B).1 = true ↔ strict A) ∧
    (run A B).2 ≤ (Fintype.card J*B + 1) * (4*(Fintype.card J)^3 + 1) := by
  obtain ⟨hs,hm,hc⟩ := outer_spec A (Fintype.card J*B + 1) (fun _ => 0)
    (good_zero A B) (by simp)
  exact ⟨⟨hs,hm ∘ h⟩,hc⟩

end WTAP.Time.Rescale
end
