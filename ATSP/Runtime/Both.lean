/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Direction
public import ATSP.Runtime.Lists

/-! # One pivot in both orientations -/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Pivot
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank Local
open Process (Walk)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {s : Scales.Row}
    {R W : Table.Labels (V × V) T s} {G : Table.Geometry T}
    {solver : Optimize.Solver}

def both (solver : Optimize.Solver) (L : List V) (As : List (Finset V)) (x : Amount V)
    (vs : List T) (Y : A → ℚ) (d : T → T → ℚ) (v : T) : List (Walk V) :=
  match lists solver L x T v As with
  | none => []
  | some (P,Q) =>
    direction L As x vs v Y d P Q ++
      (direction L As (rev x) vs v Y (fun i j => d j i) Q P).map turn

variable (b : Board x T A) (ok : Optimize.Correct solver)
include ok

theorem both_spec (h : Instance x T Y G.length)
    (input : Labels x T R.loc R.total) (output : Labels (rev x) T W.loc W.total)
    (M : Table.Model R W G) (v : T) :
    let C := both solver b.L b.shores x b.order Y G.length v
    let m := count (Fintype.card V) T.card
    C.length ≤ m + m ∧
    ∀ i j ξ, (∀ w ∈ C, Low x T Y ξ w) →
      ∀ r, Table.PivotValid ((M.value i j v).arms s ξ r) := by
  have hs : Shores x T b.shores.toFinset := b.enum.symm ▸ h.shores
  have he : ∀ U ∈ b.shores.toFinset, incoming x U = 1 := b.enum.symm ▸ h.tight
  obtain ⟨P,Q,eq,hp,hq,pair⟩ :=
    lists_spec ok b.full h.tour h.proper v.property hs he
  rw [b.enum] at hp hq pair
  simp only [both,eq,List.length_append,List.length_map]
  refine ⟨Nat.add_le_add (direction_size b Y G.length hp hq)
    (direction_size b.swap Y (fun i j => G.length j i) hq hp),?_⟩
  intro i j ξ bad
  obtain ⟨l,pl,hl⟩ := b.side h.length hp input (M.input_bound i j v)
    (M.input_far i j v) (M.input_marginals i j v)
  obtain ⟨r,pr,hr⟩ := b.swap.side h.length.reverse hq output (M.output_bound i j v)
    (M.output_far i j v) (M.output_marginals i j v)
  intro z
  cases z with
  | false =>
    exact direction_spec b (a := (M.value i j v).arms s ξ false) l r hl hr
      h.inhabited h.nonneg pair pl (fun w hw => bad _ (List.mem_append_left _ hw))
  | true =>
    have swap (U) (hu : U ∈ A) (hn : v.val ∉ U) : Q.visit U + P.visit U ≤ 1 :=
      (add_comm _ _).le.trans (pair _ hu hn)
    exact direction_spec b.swap (a := (M.value i j v).arms s ξ true) r l hr hl
      h.inhabited h.nonneg swap pr (fun w hw =>
        low_turn (bad _ (List.mem_append_right _ (List.mem_map_of_mem hw))))

end ATSP.Runtime.Pivot
