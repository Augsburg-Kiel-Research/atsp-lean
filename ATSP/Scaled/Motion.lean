/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Tip
public import ATSP.Scaled.Quiet

/-! # The side of a gate facing a stopped subtree -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S W M : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512

variable {H : Fin n → Prop} {u v : V}
namespace Observation
variable (s : Observation F D M)

variable {b : Bool} {U : Finset V} {e d : D.E} {w : V} {a : D.Label}

def flow (b : Bool) (a : D.Label) := if b then s.ins a else s.outs a

theorem jump (ha : D.chooseGate i b a = none) :
    s.flow b a i.castSucc = s.flow b a i.succ := by
  cases b
  · exact s.output_bypass a i (by rw [D.tail_eq,ha]; rfl)
  · exact s.input_bypass a i (by rw [D.head_eq,ha]; rfl)

theorem port_after (ha : D.chooseGate i b a = some (core V,core V))
    (hf : s.flow b a i.succ ≠ 0) :
    ∃ e d, (D.line.wire e).2 = .inr (i,core V) ∧ (D.line.wire d).1 = .inr (i,core V) ∧
      s.r e ≠ 0 ∧ s.l d ≠ 0 ∧ inward b (D.right e,D.left d) = inward b a.1 := by
  cases b
  · obtain ⟨d,hd,hv⟩ := s.outgoing _ (s.required i)
    change s.l (a,output i.succ) ≠ 0 at hf
    rw [out_after,s.after_out] at hf
    exact ⟨_,d,(Ledger.tail_action ha).1,hd,hf,hv,D.tail_site _ _⟩
  · obtain ⟨e,he,hu⟩ := s.incoming _ (s.required i)
    change s.r (a,input i.succ) ≠ 0 at hf
    rw [in_after,← s.after_in] at hf
    exact ⟨e,_,he,(Ledger.head_action ha).2,hu,hf,
      (D.line.site _ _ _).trans (D.head_site _ _)⟩

theorem extend_path (sub : (f j).zone ⊆ (f i).zone)
    (only : (D.p j).Only b false) (he : (D.line.wire e).2 = .inr (j,core V))
    (hd : (D.line.wire d).1 = .inr (j,core V)) (hu : s.r e ≠ 0) (hv : s.l d ≠ 0)
    (hm : D.right e ∈ M) :
    ∃ l, Path.Route x ((f i).zone ∩ M) (D.right e) (D.left d) l ∧
      ((f j).i :: (f j).l).toFinset ⊆ (D.right e :: l).toFinset := by
  obtain ⟨l,r,ht,hc⟩ := s.joined _ _ _ he hd hu hv
  exact ⟨l,⟨r.walk,fun u h => mem_inter.mpr ⟨sub (r.stays u h),(hc u h).mp hm⟩⟩,
    ht (s.actual only).symm⟩

theorem hit (src : Tip x b ((f i).zone ∩ M) U)
    (sub : (f j).zone ⊆ (f i).zone) (only : (D.p j).Only b false)
    (ha : D.chooseGate j b a = some (core V,core V))
    (hf : s.flow b a j.succ ≠ 0) (ht : inward b a.1 ∈ U) : (f j).i ∈ U := by
  obtain ⟨e,d,he,hd,hu,hv,eq⟩ := s.port_after ha hf
  rw [← eq] at ht
  have hm := (mem_inter.mp (src.subset ht)).2
  have h : D.right e ∈ M := by
    cases b
    · exact hm
    · exact (s.joined_ends he hd hu hv).mpr hm
  obtain ⟨l,r,ht'⟩ := s.extend_path sub only he hd hu hv h
  exact Tip.filled src r ht (List.mem_toFinset.mp (ht' (by simp)))

end Observation

end ATSP.Scaled
