/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Generator
public import ATSP.Runtime.DecisionPicker

/-! # From the pivot generator to an executable special walk

Enumerate the positive price levels, retain the unvisited shores inside
the current block, and evaluate prices only on this list. The maximizing
envelope is used in the proof. The actual picker tests the gate codes
individually using the marginal evaluator.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point)

variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {p : Point V} {L : List V} {s : Scales.Row}
    {gen : Pivot.Generator V}

def shores (L : List V) (p : Point V) (B S T : Finset V) :=
  (Paths.remaining L p B S).filter fun R => decide (R ⊆ T)

theorem shores_count (L : List V) (p : Point V) (B S T : Finset V) :
    (shores L p B S T).length ≤ L.length * L.length :=
  (List.length_filter_le _ _).trans (Paths.remaining_count L p B S)

theorem shores_eq (full : ∀ i, i ∈ L) (p : Point V) (B S T : Finset V) :
    (shores L p B S T).toFinset = Local.prices (Prices.Compact.prices p B) S T := by
  ext R
  rw [shores,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
    Paths.remaining_mem full,Local.prices,mem_image]
  constructor
  · rintro ⟨⟨U,rfl,hp⟩,hsub⟩
    exact ⟨U,mem_filter.mpr ⟨mem_univ _,hp,hsub⟩,rfl⟩
  · rintro ⟨U,hu,rfl⟩
    obtain ⟨hp,hsub⟩ := (mem_filter.mp hu).2
    exact ⟨⟨U,rfl,hp⟩,hsub⟩

def source (gen : Pivot.Generator V) (L : List V) (x : Amount V) (p : Point V)
    (B : Finset V) : Source V :=
  fun S T _ =>
    let As := shores L p B S T
    let A := As.toFinset
    let D := Paths.level L x T (Sparse.edge p B)
    let Y := fun R : A => rawPrice (Prices.Compact.prices p B) S R.val / D
    gen L As x T (vertices T L) A Y (normalized L x T (Sparse.edge p B) D)

theorem Request.level_eq (q : Request x φ p B S T) :
    Paths.level q.order x T (Sparse.edge p B) = q.diameter := by
  have he : Paths.farthest q.order x T (Sparse.edge p B) = some q.endpoints :=
    (Option.some_get q.pair_present).symm
  rw [Paths.level,he]
  rfl

theorem source_eq (gen : Pivot.Generator V) (q : Request x φ p B S T)
    (hw : q.probe = some s) :
    source gen q.order x p B S T φ =
      gen q.order (shores q.order p B S T) x T (vertices T q.order)
        (Local.prices (Prices.Compact.prices p B) S T)
        (localPrice (Prices.Compact.prices p B) S T q.diameter) (q.localData hw).G.length := by
  simp only [source,q.level_eq]
  exact congrArg (fun A : Finset (Finset V) =>
    gen q.order (shores q.order p B S T) x T (vertices T q.order) A
      (fun R => rawPrice (Prices.Compact.prices p B) S R.val / q.diameter)
      (normalized q.order x T (Sparse.edge p B) q.diameter)) (shores_eq q.full p B S T)

theorem source_spec (hex : ∀ s ∈ Scales.rows, Table.Excluded s) (h : Pivot.Adequate gen)
    (L : List V) (x : Amount V) (p : Point V) (B : Finset V) :
    Covers L x p B (source gen L x p B) := by
  intro S T φ q eq s hw
  subst L
  let d := q.localData hw
  let P := load s (incoming φ T) (outgoing φ T)
  have hu := d.model.envelope_dominates P
  have hv := (vertices_nodup T q.nodup).length_le_card
  rw [Fintype.card_coe] at hv
  obtain ⟨le,H,mem,ok⟩ := h (R := d.R) (W := d.W) (G := d.G)
    q.full (shores_eq q.full p B S T) (vertices_full q.full) hv
    d.localInstance d.input d.output d.model
    (hu.nonneg (Table.bounds_of_mem d.member) (Table.offset_pos.trans d.positive).le) P
    (hu.reject (hex s d.member) d.member d.positive d.level)
  obtain ⟨i,j,r,k,attain⟩ := d.model.envelope_attained P H.start H.stop
  rw [source_eq gen q hw]
  refine ⟨le,H,mem,i,j,r,k,?_⟩
  rw [Candidate.Good,attain] at ok
  exact ok

def special (gen : Pivot.Generator V) (default : V) (L : List V) (full : ∀ i, i ∈ L)
    (x : Amount V) (p : Point V) (B : Finset V) : Process.Picker V :=
  picker default L full x p B (source gen L x p B) (source gen L (rev x) p B)

theorem special_spec (hex : ∀ s ∈ Scales.rows, Table.Excluded s) (hg : Pivot.Adequate gen)
    (default : V) (full : ∀ i, i ∈ L) (nd : L.Nodup) {c : DirectedMetric V} {π : V → ℚ}
    (h : System 0 (arcCost c) x (Prices.Compact.prices p B) π) (hx : TourFeasible x) :
    Process.Special x (Prices.Compact.prices p B) (special gen default L full x p B) :=
  picker_spec default full nd h hx (source_spec hex hg _ _ _ _) (source_spec hex hg _ _ _ _)

end ATSP.Runtime.Decision
