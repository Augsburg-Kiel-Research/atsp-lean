/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeTariffRaw

/-! # The raw tariff agrees with the model attached to the winning trial -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Decision
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point prices)

variable {m : ℕ} {B S T : Finset (Fin m)} {x φ : Amount (Fin m)}
    {p : Point (Fin m)} {s : Scales.Row}

def rawRates (r : Fin m) (L : List (Fin m)) (full : ∀ i, i ∈ L) (x φ : Amount (Fin m))
    (p : Point (Fin m)) (B S T : Finset (Fin m)) (F : Source (Fin m))
    (Q : Finset ℚ) (o : Bool) :=
  ratesPair L full x φ p B S T ((F S T φ).filterMap (certify x T)) Q o
    ((Paths.farthest L x T (Sparse.edge p B)).getD (r,r))

namespace Request
variable (q : Request x φ p B S T)

theorem mapped_row (hw : q.probe = some s)
    (C : List (Candidate x T)) (hc : C.length ≤ budget (Fintype.card (Fin m)) T.card)
    (Q : Finset ℚ) (o : Bool) :
    let M := q.localData hw
    (q.onRow hw hc).map (fun d => Retain.specialLines p d Q o) =
      (search M.toGenericData (Reach.active p B) C (vertices T q.order)).map
        (tariff (Table.bounds_of_mem M.member) M.R M.W M.G p B S q.diameter φ Q o) := by
  intro M
  unfold onRow build
  split
  · next h => rw [show search M.toGenericData _ C _ = none from h]; rfl
  · next a h =>
    conv_rhs => rw [show search M.toGenericData _ C _ = some a from h]
    rfl

theorem raw_rates (r : Fin m) (hw : q.probe = some s) (F : Source (Fin m))
    (hc : ((F S T φ).filterMap (certify x T)).length ≤ budget (Fintype.card (Fin m)) T.card)
    (Q : Finset ℚ) (o : Bool) :
    rawRates r q.order q.full x φ p B S T F Q o =
      (q.run ((F S T φ).filterMap (certify x T)) hc).map (fun d => Retain.specialLines p d Q o) := by
  obtain ⟨hi,hj,hd⟩ := q.diameter_spec
  obtain ⟨hr,hl,hp,he,hg⟩ := q.probe_iff.mp hw
  have farEq : Paths.farthest q.order x T (Sparse.edge p B) = some q.endpoints :=
    (Option.some_get q.pair_present).symm
  have h := qualified hp q.cmp he hr hg
  have spec := normalized_spec q.order q.full (Sparse.edge p B) (Sparse.edge_eq p B) q.block
    q.sys q.feasible q.proper hi hj hd hl
  have g := checkGeometry_eq q.order q.full T (normalized q.order x T (Sparse.edge p B)
    (Paths.dist q.order x T (Sparse.edge p B) q.endpoints))
    (fun u v => ⟨spec.1.length.nn u v,spec.1.length.le u v⟩)
  have f := checkPorts_eq (s := s) q.feasible hi q.proper q.nn q.le
    h.2.1 (q.cmp.trans h.2.2.1)
  have b := checkPorts_eq (s := s) (φ := rev φ) (rev_feasible q.feasible) hi q.proper
    (fun _ => q.nn _) (fun _ => q.le _) (h.2.1.trans q.cmp) h.2.2.1
  rw [row_eq q hw hc,mapped_row,rawRates,farEq,Option.getD_some,ratesPair,dite_eq_left hi,
    hr,ratesAt,dite_eq_left h.1,ite_eq_left ⟨hp,q.cmp,he,hg⟩,g,f,b]
  rfl

theorem winner_rates (r : Fin m) {F : Source (Fin m)} (hf : Covers q.order x p B F)
    (hn : Needs x φ (prices p B) T) (Q : Finset ℚ) (o : Bool) :
    rawRates r q.order q.full x φ p B S T F Q o =
      some (Retain.specialLines p (Retain.winner q hf hn).val Q o) := by
  obtain ⟨s,hw⟩ := q.needed.mpr hn
  have hc : ((F S T φ).filterMap (certify x T)).length ≤ budget (Fintype.card (Fin m)) T.card :=
    (List.length_filterMap_le _ _).trans (hf q rfl hw).1
  rw [raw_rates q r hw F hc]
  have ok : (q.run ((F S T φ).filterMap (certify x T)) hc).isSome := by
    obtain ⟨_,H,mem,i,j,r,k,h⟩ := hf q rfl hw
    have hh := List.mem_filterMap.mpr ⟨Decision.walk H,mem,Decision.certify_walk H⟩
    obtain ⟨_,eq,_⟩ := q.run_spec hw hc ⟨H,hh,i,j,r,k,h⟩
    rw [eq]
    rfl
  exact congrArg (Option.map (fun d => Retain.specialLines p d Q o)) (Option.some_get ok).symm

end Request
end ATSP.Runtime.Decision
