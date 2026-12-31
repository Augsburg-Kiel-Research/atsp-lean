/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Propagation

/-! # The two original ends at each stage

Stage zero gives the physical segment. At stage k the tail and head
have crossed the selections of the first k deletion nodes. Thus there
are n+1 positions on each end and only one common physical segment. -/

@[expose] public section
namespace ATSP.Network.Stages

variable {V A G : Type*} {n : ℕ}

def input (k : Fin (n+1)) : Fin (n+n+1) := ⟨n + k.val,by omega⟩
def output (k : Fin (n+1)) : Fin (n+n+1) := ⟨n - k.val,by omega⟩

theorem middle : input (0 : Fin (n+1)) = output 0 := by
  ext
  simp [input,output]

theorem input_last : input (Fin.last n) = Fin.last (n+n) := rfl
theorem output_last : output (Fin.last n) = 0 := by ext; simp [output]

theorem in_before (i : Fin n) : input i.castSucc = (Fin.natAdd n i).castSucc := rfl
theorem in_after (i : Fin n) : input i.succ = (Fin.natAdd n i).succ := by
  ext
  simp [input,add_assoc]
  omega

theorem out_before (i : Fin n) : output i.castSucc = (Fin.castAdd n i.rev).succ := by
  ext
  simp [output,Fin.val_rev]
  omega

theorem out_after (i : Fin n) : output i.succ = (Fin.castAdd n i.rev).castSucc := by
  ext
  simp [output,Fin.val_rev]

namespace Line
variable [Fintype A] {L : Line V A G (n+n)} {z : Link A (n+n) → ℚ}

theorem input_bypass (h : Circulation L.wire z) (a : A) (i : Fin n)
    (hn : L.action a (Fin.natAdd n i) = none) :
    z (a,input i.castSucc) = z (a,input i.succ) := by
  rw [in_before,in_after,bypass h hn]

theorem output_bypass (h : Circulation L.wire z) (a : A) (i : Fin n)
    (hn : L.action a (Fin.castAdd n i.rev) = none) :
    z (a,output i.castSucc) = z (a,output i.succ) := by
  rw [out_before,out_after,bypass h hn]

theorem final_balance (h : Circulation L.wire z) (π : V → ℚ) :
    (∑ a, z (a,output (Fin.last n)) * π (L.arc a).1) =
    (∑ a, z (a,input (Fin.last n)) * π (L.arc a).2) := by
  rw [input_last,output_last]
  exact endpoints h π

end Line
end ATSP.Network.Stages
