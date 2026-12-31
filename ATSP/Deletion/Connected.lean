/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Obstruction

/-! # Connectivity after integral rounding at scale two -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}


open Attachment

def Relaxed.flip (s : Relaxed F M) : Relaxed F (univ \ M) where
  p := s.p
  rules := s.rules
  left := s.left
  right := s.right
  active := s.active
  agree := s.agree
  valid := s.valid
  bal := s.bal
  color := by
    intro a h i hu hv
    simp only [mem_sdiff,mem_univ,true_and,s.color a h i hu hv]
  required := s.required
  incoming := s.incoming
  outgoing := s.outgoing
  entered := s.entered
  joined := by
    intro D g hg u v hu hv hu' hv'
    have comp {a b : V} (h : a ∈ M ↔ b ∈ M) : a ∈ univ \ M ↔ b ∈ univ \ M := by
      simp only [mem_sdiff,mem_univ,true_and,h]
    obtain ⟨he,hd,l,hr,ht,hc⟩ := s.joined g hg u v hu hv hu' hv'
    exact ⟨comp he,fun k hk => comp (hd k hk),l,hr,ht,fun k hk => comp (hc k hk)⟩

theorem Relaxed.uniform (s : Relaxed F M) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hs : Uniform M S) : Uniform M univ := by
  by_contra hn
  obtain ⟨W,hm|hm⟩ := marked F hn hs s.walks
  · exact s.impossible hm sys
  · exact s.flip.impossible hm sys

theorem expanded (h : Uniform M univ) (hs : S.Nonempty) : Attachment.Expansion M univ S := by
  refine .layer (k := 0) (child := Fin.elim0) (seed := Fin.elim0) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) ?_
  intro _ A hA
  have ha : Uniform A univ := by
    rcases hA with rfl|rfl
    · exact h
    · exact uniform_flip h
  obtain ⟨v,hv⟩ := hs
  refine ⟨0,⟨⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    ?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩⟩
  rintro ⟨u,hu,hm⟩
  exact .inl ⟨v,hv,ha _ hu _ (mem_univ _) hm⟩

theorem Control.plan {r : V} (F : Control f {r}) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {L : Fin n → ℚ} (diam : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i)) :
    ∃ Q : Plan V c, Q.price = 2 * price c.cost x +
      ∑ i, cap (f i).W (L i) (F.paidInput i) (F.e i) := by
  choose p hp using F.allocation
  apply Layout.plan p F.feasible sys r diam (Z := {r})
  intro z hz M hm
  let s : Trace F M := ⟨p,hp,L,diam,z,hz,hm⟩
  have hr : Uniform M {r} := by
    intro u hu v hv
    rw [mem_singleton.mp hu,mem_singleton.mp hv]
    exact id
  exact ⟨hr,expanded (s.relax.uniform sys hr) F.nonempty⟩

end ATSP.Deletion
