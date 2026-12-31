/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Block
public import ATSP.Deletion.Regions

/-! # Computing the owner of the next deletion block

Only positive shores that already meet the visited set participate.
Their intersection, restricted to those containing the block, is the
unique owner. If there are no such shores, the entire vertex set owns it.
-/

@[expose] public section
namespace ATSP.Runtime.Reach
open Finset Deletion Prices

variable {V : Type*} [Fintype V] [DecidableEq V] {B S T : Finset V}
    {x : Amount V} {s : V} {Y : Shore B → ℚ} {A : Finset (Finset V)}
    {π : V → ℚ} {c : DirectedMetric V}

def opened (A : Finset (Finset V)) (S : Finset V) :=
  insert univ (A.filter fun R => ¬ Disjoint R S)

theorem opened_eq (ha : Active A Y) (S : Finset V) : opened A S = retained Y S := by
  ext W
  rw [opened,mem_insert,mem_filter,mem_retained,ha W]
  apply or_congr_right
  constructor
  · rintro ⟨⟨R,rfl,hp⟩,hn⟩
    exact ⟨R,hp,hn,rfl⟩
  · rintro ⟨R,hp,hn,rfl⟩
    exact ⟨⟨R,rfl,hp⟩,hn⟩

theorem opened_count (p : Compact.Point V) (B S : Finset V) :
    (opened (active p B) S).card ≤ Fintype.card V ^ 2 + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_le_card (filter_subset _ _)).trans (active_spec p B).1) _)

def region (A : Finset (Finset V)) (S T : Finset V) : Finset V :=
  -- Force a scan of the supplied shores, avoiding the finite type of all subsets.
  letI : DecidablePred (fun v : V => ∀ W ∈ opened A S, T ⊆ W → v ∈ W) :=
    fun _ => Finset.decidableDforallFinset
  univ.filter fun v => ∀ W ∈ opened A S, T ⊆ W → v ∈ W

theorem region_spec (ha : Active A Y) (h : System 0 (arcCost c) x Y π)
    (ht : Block x Y S T) : Owner Y S T (region A S T) := by
  let _ : DecidablePred (fun v : V => ∀ W ∈ opened A S, T ⊆ W → v ∈ W) :=
    fun _ => Finset.decidableDforallFinset
  obtain ⟨W,ho⟩ := (ht.owner h).exists
  have eq : region A S T = W := by
    ext v
    rw [region,mem_filter,opened_eq ha]
    exact ⟨fun a => a.2 W ho.1 ho.2.1,fun hv =>
      ⟨mem_univ _,fun D hd sub => ho.2.2 D hd sub hv⟩⟩
  rwa [eq]

def locate (L : List V) (x : Amount V) (A : Finset (Finset V)) (S : Finset V) :=
  (L.find? (fun v => decide (v ∉ S))).map fun i =>
    let T := block x A S i
    (T,region A S T)

theorem locate_spec {L : List V} (full : ∀ i, i ∈ L) (ha : Active A Y)
    (h : System 0 (arcCost c) x Y π) (hs : S ≠ univ) :
    ∃ T W, locate L x A S = some (T,W) ∧ Block x Y S T ∧ Owner Y S T W := by
  unfold locate
  cases he : L.find? (fun v => decide (v ∉ S)) with
  | none =>
    apply False.elim
    apply hs
    apply eq_univ_of_forall
    intro v
    simpa using List.find?_eq_none.mp he v (full v)
  | some i =>
    have hi : i ∉ S := by simpa using List.find?_some he
    have ht := block_spec (x := x) ha hi
    exact ⟨_,_,rfl,ht,region_spec ha h ht⟩

end ATSP.Runtime.Reach
