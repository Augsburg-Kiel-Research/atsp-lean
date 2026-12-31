/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TapeRead
public import ATSP.Runtime.TapeFrame
public import ATSP.Runtime.TapeScaleTime
public import ATSP.Runtime.BoxSize

/-! # Signed rational feasibility on a deterministic multitape machine

A query supplies the number of variables and a coefficient bit bound in
unary, followed by the rational rows and right hand sides in binary.
The number of variables must be present even when there are no rows.
All conversions and the decoding of the returned signed coordinates
are part of the polynomial time computation.
-/

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Tape
open Matrix Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier
open ATSP.Runtime.Compact (Bits)

abbrev Query := (ℕ × ℕ) × Rational
def queryEnc := encProd (encProd encUnary encUnary) rationalEnc

def compile (q : Query) : Hom.Data :=
  frame ((q.1.1,rad q.2.2.length q.1.1 q.1.2),clear q.2)

theorem compile_time : ComputableInPolyTime compile queryEnc Hom.dataEnc := by
  have x := fst (encProd encUnary encUnary) rationalEnc
  have y := snd (encProd encUnary encUnary) rationalEnc
  have m := (length_list encRat).comp y.snd'
  exact frame_time.comp ((x.fst'.prod (rad_time m x.fst' x.snd')).prod (clear_time.comp y))

def solve (q : Query) : Response :=
  decode (q.1.1,Hom.answer (compile q))

theorem solve_time : ComputableInPolyTime solve queryEnc responseEnc := by
  have x := fst (encProd encUnary encUnary) rationalEnc
  exact decode_time.comp (x.fst'.prod (Hom.answer_time.comp compile_time))

variable {I J : Type} (r : BoxLP.Order I) (s : BoxLP.Order J)

def query (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) : Query :=
  ((s.items.length,k),(r.items.map (fun i => s.items.map (A i)),r.items.map b))

variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

theorem compile_eq (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) :
    compile (query r s A b k) =
      BoxLP.input (BoxLP.columns r s).items (BoxLP.rows r s).items A b k := by
  simp only [compile,query,List.length_map,clear_eq A b _ _ r.nodup s.nodup r.full s.full]
  have he : rad r.items.length s.items.length k = BoxLP.radius I J k := by
    rw [rad,r.length,s.length]
    rfl
  rw [he]
  exact frame_eq r s (Bound.integerMatrix A b) (Bound.integerRhs A b) (BoxLP.radius I J k)

theorem solve_eq (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) :
    solve (query r s A b k) = response s (BoxLP.run r s A b k) := by
  rw [solve,compile_eq]
  exact read_eq r s A b k

variable {A : Matrix I J ℚ} {b : I → ℚ} {k : ℕ}

theorem solve_spec (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k) :
    (∃ x, solve (query r s A b k) = (true,s.items.map x) ∧ A *ᵥ x ≤ b) ∨
    (solve (query r s A b k) = (false,[]) ∧ ¬ ∃ x, A *ᵥ x ≤ b) := by
  rw [solve_eq]
  rcases BoxLP.run_spec r s ha hb with ⟨x,hx,h⟩|⟨hx,h⟩
  · exact .inl ⟨x,by rw [hx,response],h⟩
  · exact .inr ⟨by rw [hx,response],h⟩

end ATSP.Runtime.Tape
