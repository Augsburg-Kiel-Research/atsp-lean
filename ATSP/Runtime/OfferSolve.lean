/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OfferWidth
public import ATSP.Runtime.BoxSize

/-! # Exact local offers from one inequality query per branch

The only program call is to the rational inequality solver. A successful
vector is read as a plan directly. The signed test is built into the
branch, so infeasibility is exact even at zero reservation mass.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.OfferLP
open Finset Matrix Local Scaled
open ATSP.Runtime.Compact (Bits)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {k : ℕ}
    {E : BoxLP.Enumeration} {z : Input V} {u : Col V → ℚ}

def raw (E : BoxLP.Enumeration) (z : Input V) : Option (Col V → ℚ) :=
  BoxLP.solver E _ _ z.matrix z.rhs z.width

theorem raw_spec (E : BoxLP.Enumeration) (z : Input V) :
    (∃ u, raw E z = some u ∧ z.matrix *ᵥ u ≤ z.rhs) ∨
    (raw E z = none ∧ ¬∃ u, z.matrix *ᵥ u ≤ z.rhs) :=
  BoxLP.correct E z.matrix_bits z.rhs_bits

theorem raw_sound (h : raw E z = some u) : z.Rows u := by
  rcases raw_spec E z with ⟨w,hw,valid⟩|⟨he,_⟩
  · have eq := Option.some.inj (h.symm.trans hw)
    exact (z.matrix_iff u).mp (eq.symm ▸ valid)
  · rw [he] at h
    contradiction

def solve (E : BoxLP.Enumeration) (z : Input V) : Option (Plan z.cap z.τ) :=
  match h : raw E z with
  | none => none
  | some _ => some (raw_sound h).plan

theorem solve_spec (E : BoxLP.Enumeration) (z : Input V) :
    (∃ p, solve E z = some p ∧ z.Fits p ∧ raw E z = some (vector p)) ∨
    (solve E z = none ∧ ¬∃ p, z.Fits p) := by
  unfold solve
  split
  · next eq =>
    right
    refine ⟨rfl,fun h => ?_⟩
    obtain ⟨u,he,_⟩ := Optimize.solve_of_feasible (BoxLP.correct E) z.matrix_bits z.rhs_bits
      (z.feasible.mpr h)
    have bad : (none : Option (Col V → ℚ)) = some u := eq.symm.trans he
    contradiction
  · next u eq =>
    have h := raw_sound eq
    exact .inl ⟨h.plan,rfl,h.fits,by rw [h.vector_eq]; exact eq⟩

theorem sound {p : Plan z.cap z.τ} (h : solve E z = some p) : z.Fits p := by
  rcases solve_spec E z with ⟨q,hq,fit,_⟩|⟨he,_⟩
  · exact (Option.some.inj (hq.symm.trans h)) ▸ fit
  · rw [he] at h
    contradiction

theorem complete (E : BoxLP.Enumeration) (h : ∃ p, z.Fits p) :
    ∃ p, solve E z = some p ∧ z.Fits p := by
  obtain ⟨p,hp,fit,_⟩ := (solve_spec E z).resolve_right (fun b => b.2 h)
  exact ⟨p,hp,fit⟩

theorem accepts (E : BoxLP.Enumeration) (z : Input V) (p : Plan z.cap z.τ)
    (h : solve E z = some p) : z.Fits p :=
  sound h

theorem present (E : BoxLP.Enumeration) (z : Input V) (p : Plan z.cap z.τ)
    (h : z.Fits p) : (solve E z).isSome := by
  obtain ⟨_,eq,_⟩ := complete E ⟨p,h⟩
  rw [eq]
  rfl

theorem none_iff (E : BoxLP.Enumeration) (z : Input V) :
    solve E z = none ↔ ¬∃ p, z.Fits p := by
  constructor
  · intro hn h
    obtain ⟨_,he,_⟩ := complete E h
    rw [hn] at he
    contradiction
  · intro h
    exact ((solve_spec E z).resolve_left (fun ⟨p,_,fit,_⟩ => h ⟨p,fit⟩)).1

def extract (E : BoxLP.Enumeration) (z : Input V) (h : ∃ p, z.Fits p) :
    {p : Plan z.cap z.τ // z.Fits p} := by
  have pres : (solve E z).isSome := by
    obtain ⟨_,he,_⟩ := complete E h
    rw [he]
    rfl
  exact ⟨_,sound (Option.some_get pres).symm⟩

theorem solve_vector {p : Plan z.cap z.τ} (h : solve E z = some p) :
    raw E z = some (vector p) := by
  rcases solve_spec E z with ⟨q,hq,_,he⟩|⟨hn,_⟩
  · rw [Option.some.inj (h.symm.trans hq)]
    exact he
  · rw [hn] at h
    contradiction

def outputLength (n k : ℕ) := BoxLP.outputLength (rows n) (columns n) (4*k+2)

theorem common {p : Plan z.cap z.τ} (h : solve E z = some p) (hz : z.Small k) :
    Bound.Common (vector p) (outputLength (Fintype.card V) k) := by
  have h' := BoxLP.solver_common E z.matrix_bits z.rhs_bits (solve_vector h)
  rw [row_count,col_count] at h'
  exact h'.mono (BoxLP.outputLength_mono (z.width_bound hz))

theorem output_bits {p : Plan z.cap z.τ} (h : solve E z = some p) (hz : z.Small k)
    (q : Port V) (g : G V) :
    Bits (p.arrive q g) (outputLength (Fintype.card V) k) ∧
    Bits (p.depart q g) (outputLength (Fintype.card V) k) :=
  ⟨(common h hz).bits (true,q,g),(common h hz).bits (false,q,g)⟩

end ATSP.Runtime.OfferLP
