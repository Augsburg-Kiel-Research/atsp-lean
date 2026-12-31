/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Connected
public import ATSP.Local.Orientation
public import ATSP.Path.Reorient
import Mathlib.Tactic.Linarith

/-! # Proposition 1 on arbitrary finite directed metrics -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}


open Cslib.Algorithms.Lean.TSP ATSP.Path ATSP.Path.Rooted

omit [DecidableEq V] [Fintype V] in
theorem cost_snoc (c : DirectedMetric V) (s u v : V) (l : List V) :
    walkCost c.cost s (l ++ [u]) v = walkCost c.cost s l u + c.cost u v := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,walkCost,ih,add_assoc]

omit [DecidableEq V] [Fintype V] in
theorem reverse_cost (c : DirectedMetric V) (s t : V) (l : List V) :
    walkCost c.cost s l.reverse t = walkCost (reverseMetric c).cost t l s := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,cost_snoc,ih,add_comm]
    rfl

omit [DecidableEq V] [Fintype V] in
theorem reverse_hamiltonian {s t : V} {l : List V} (h : Hamiltonian s t l) :
    Hamiltonian t s l.reverse :=
  ⟨fun v hv hu => List.mem_reverse.mpr (h.1 _ hu hv),by simpa using h.2.1,
    fun hv => h.2.2.2 (List.mem_reverse.mp hv),fun hv => h.2.2.1 (List.mem_reverse.mp hv)⟩

theorem two_orientations {r : V} (F : Control f {r})
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {L : Fin n → ℚ} (hd : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i)) :
    ∃ l k, Hamiltonian r r l ∧ Hamiltonian r r k ∧
      walkCost c.cost r l r ≤ 2 * price c.cost x + expense F L ∧
      walkCost c.cost r k r ≤ 2 * price c.cost x + expense (opposite F) L := by
  have hd' : ∀ i, Diameter (Rank.rev x) Y ((turn ∘ f) i).zone ((turn ∘ f) i).i
      ((turn ∘ f) i).j (L i) := fun i => turn_diameter (hd i)
  obtain ⟨P,hP⟩ := F.plan sys hd
  obtain ⟨Q,hQ⟩ := (opposite F).plan (Local.reverse_system sys F.feasible) hd'
  obtain ⟨l,hl,h⟩ := P.tour r
  obtain ⟨k,hk,h'⟩ := Q.tour r
  have he : price (reverseMetric c).cost (Rank.rev x) = price c.cost x := reverse_price _ _
  rw [he] at hQ
  exact ⟨l,k.reverse,hl,reverse_hamiltonian hk,h.trans_eq hP,
    (reverse_cost c r r k).trans_le (h'.trans_eq hQ)⟩

theorem scale_two_tour (c : DirectedMetric V) (r : V) : ∃ xs, Cover.Guarantee c r xs 6 := by
  obtain ⟨x,hx,opt,Y,π,sys,eq⟩ := Prices.tour c r
  obtain ⟨n,f,hf,ho⟩ := ordinary sys {r}
  choose W hw using fun i => ((f i).block.owner sys).exists
  obtain ⟨φ,sp⟩ := hf.splits sys hx
  let F : Control f {r} := ⟨hf,singleton_nonempty _,hx,W,hw,φ,fun U => (sp U).1⟩
  choose L hd using fun i => (ho i).farthest
  obtain ⟨l,k,hl,hk,h,h'⟩ := two_orientations F sys hd
  have sum := expense_pair F sys.nonneg ho hd
  have hz : paid Y {r} = 0 := sum_eq_zero fun R _ => ite_eq_left R.property.2
  rw [hf.identity,hz,eq] at sum
  rcases le_total (walkCost c.cost r l r) (walkCost c.cost r k r) with le|le
  · exact ⟨l,hl,fun u hu => by linarith only [h,h',le,sum,opt u hu]⟩
  · exact ⟨k,hk,fun u hu => by linarith only [h,h',le,sum,opt u hu]⟩

end ATSP.Deletion
