/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TapeDecode
public import ATSP.Runtime.BoxRunner

/-! # Decoding a homogeneous solution in the requested variable order -/

@[expose] public section
namespace ATSP.Runtime.Tape
open BoxLP WTAP.Frontier

variable {I J : Type}

theorem values_eq (js : List J) (p q : J → ℚ) (t : ℚ) (tail : List ℚ) :
    (List.range js.length).map
      (value js.length (t :: (js.map p ++ (js.map q ++ tail)))) =
      js.map fun j => (p j - q j) / t := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hi' : i < js.length := by simpa using hi
  have hp : i < (js.map p).length := by simpa using hi'
  have hq : i < (js.map q).length := by simpa using hi'
  simp only [List.getElem_map,List.getElem_range,value]
  rw [List.getD_eq_getElem _ _ (by simp; omega),
    List.getD_eq_getElem _ _ (by simp; omega),List.getD_eq_getElem _ _ (by simp),
    List.getElem_cons_succ,List.getElem_cons_succ,List.getElem_cons_zero,
    List.getElem_append_left hp,List.getElem_append_right (by simp)]
  simp only [List.length_map,Nat.add_sub_cancel_left,List.getElem_append_left hq,
    List.getElem_map]

variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

def response (s : Order J) : Option (J → ℚ) → Response
  | none => (false,[])
  | some x => (true,s.items.map x)

theorem read_eq (r : Order I) (s : Order J) (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) :
    decode (s.items.length,Hom.answer (input (columns r s).items (rows r s).items A b k)) =
      response s (run r s A b k) := by
  rcases Hom.answer_spec (columns r s).items (rows r s).items (data A b k)
      (columns r s).nodup (columns r s).full (rows r s).nodup (rows r s).full with
    ⟨z,he,_⟩|⟨he,_⟩
  · simp only [run,BoxLP.solve,input,he,ite_true,parse_map _ z (columns r s).full,
      decode,response]
    simp only [columns,Order.sum,unitOrder,List.map_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,List.nil_append,List.cons_append]
    exact congrArg (Prod.mk true) (values_eq s.items (p z) (q z) (t z)
      (r.items.map fun i => z (.inr (.inr (.inr i)))))
  · simp [run,BoxLP.solve,input,he,decode,response]

end ATSP.Runtime.Tape
