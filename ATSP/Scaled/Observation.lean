/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Seed

/-! # Tracing closed sets through the realized network -/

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

open Attachment

/-- An observation records the actual used wire ends. The central amount
may be different on the two ends of a crossing arc in the path construction.
For edges internal to one region these amounts always agree. -/
structure Observation (F : Control f S) (D : Ledger x (fun i => (f i).zone) σ τ)
    (M : Finset V) where
  l : D.E → ℚ
  r : D.E → ℚ
  nonneg : ∀ e, 0 ≤ l e ∧ 0 ≤ r e
  agree : ∀ e, (e.2 ≠ Layout.center n ∨ ∃ i, e.1.1.1 ∈ F.W i ∧ e.1.1.2 ∈ F.W i) → l e = r e
  valid : ∀ e, l e ≠ 0 ∨ r e ≠ 0 → 0 < D.line.amount e.1
  bal : ∀ p : D.port → ℚ, ∑ e, l e * p (D.line.wire e).1 = ∑ e, r e * p (D.line.wire e).2
  color : ∀ a : D.Label, r (a,input 0) ≠ 0 →
    ∀ i, a.1.1 ∈ F.W i → a.1.2 ∈ F.W i → (a.1.1 ∈ M ↔ a.1.2 ∈ M)
  host : Fin n → Local.G V
  used : Key V n → Prop
  required : ∀ i, used (i,core V)
  carries : ∀ i, used (i,host i)
  allowed : ∀ i, host i = core V ∨ host i = swing V
  incoming : ∀ g, used g → ∃ e, (D.line.wire e).2 = .inr g ∧ r e ≠ 0
  outgoing : ∀ g, used g → ∃ e, (D.line.wire e).1 = .inr g ∧ l e ≠ 0
  entered : ∀ g e, (D.line.wire e).2 = .inr g → r e ≠ 0 → used g
  departed : ∀ g e, (D.line.wire e).1 = .inr g → l e ≠ 0 → used g
  joined : ∀ g : Key V n, ∀ e d, (D.line.wire e).2 = .inr g → (D.line.wire d).1 = .inr g →
    r e ≠ 0 → l d ≠ 0 →
    ∃ a, Path.Route x (f g.1).zone (D.right e) (D.left d) a ∧
      (g.2 = host g.1 → ((f g.1).i :: (f g.1).l).toFinset ⊆ (D.right e :: a).toFinset) ∧
      ∀ k ∈ D.right e :: a, D.right e ∈ M ↔ k ∈ M

namespace Observation
variable (s : Observation F D M)

def flip : Observation F D (univ \ M) where
  l := s.l
  r := s.r
  nonneg := s.nonneg
  agree := s.agree
  valid := s.valid
  bal := s.bal
  color := by
    intro a h i hu hv
    simp only [mem_sdiff,mem_univ,true_and,s.color a h i hu hv]
  host := s.host
  used := s.used
  required := s.required
  carries := s.carries
  allowed := s.allowed
  incoming := s.incoming
  outgoing := s.outgoing
  entered := s.entered
  departed := s.departed
  joined := by
    intro g i j hi hj hu hv
    obtain ⟨l,r,ht,hc⟩ := s.joined g i j hi hj hu hv
    exact ⟨l,r,ht,fun k hk => by simp only [mem_sdiff,mem_univ,true_and,hc k hk]⟩

include s in
theorem walks : WalkMarks f M := by
  intro i
  obtain ⟨e,he,h⟩ := s.incoming _ (s.carries i)
  obtain ⟨d,hd,h'⟩ := s.outgoing _ (s.carries i)
  obtain ⟨l,_,hh,hc⟩ := s.joined _ _ _ he hd h h'
  intro u hu v hv
  exact (hc _ (List.mem_toFinset.mp (hh rfl hv))).mp ∘ (hc _ (List.mem_toFinset.mp (hh rfl hu))).mpr

end Observation

end ATSP.Scaled
