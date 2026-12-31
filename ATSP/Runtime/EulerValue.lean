/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCertify

/-! # Evaluating a candidate from the active shore family -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact Finset
open Process.Journal (describe)

section
variable {n : ℕ} (p : Point (Fin n)) (A : Finset (Finset (Fin n))) (d : ℚ)

def priceRows :=
  (ordered (Machine.pack (vertex n)) A).map fun S => (Machine.pack (vertex n) S,rate p S / d)

theorem priceRows_eq (i j : Fin n) :
    tollAt (priceRows p A d) i.val j.val =
      Local.tariff (A := A) (fun S => rate p S.val / d) i j := by
  rw [tollAt,priceRows,List.map_map,← List.sum_toFinset _ (ordered_nodup _ _),
    ordered_set,Local.tariff]
  simp only [Function.comp_def,enter_eq]
  exact (Finset.sum_attach A
    (fun S => rate p S / d * (Prices.enters S (i,j) + Prices.enters S (j,i)) / 2)).symm

theorem active_value {x : Amount (Fin n)} (B S T : Finset (Fin n)) (H : Local.Candidate x T) :
    let U := relevant (active p B) S T
    value (active p B) (prices p B) S d H =
      Local.score (A := U) (fun i => rate p i.val / d) H.start H.trail := by
  intro U
  have h : (fun i : U => Local.rawPrice (prices p B) S i.val / d) =
      fun i : U => rate p i.val / d := by
    funext i
    obtain ⟨hi,hd,_⟩ := Finset.mem_filter.mp i.property
    obtain ⟨R,hr,_⟩ := ((active_spec _ _).2 i.val).mp hi
    rw [← hr,Local.raw_eq,Deletion.residual,ite_eq_left (hr.symm ▸ hd)]
    rfl
  exact congrArg (fun y => Local.score y H.start.val H.trail) h
end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (Fin (n t))} {B S T : ∀ t, Finset (Fin (n t))}
    {p : ∀ t, Point (Fin (n t))} {A : ∀ t, Finset (Finset (Fin (n t)))}
    {d : Ω → ℚ} {v : ∀ t, Fin (n t)} {l : ∀ t, List (Fin (n t))}

theorem relevant_time (ha : HasFamily e A) (hs : HasVertices e S) (ht : HasVertices e T) :
    HasFamily e (fun t => relevant (A t) (S t) (T t)) := by
  let z := setRead A e (fun t => Machine.pack (vertex (n t)))
  have i : HasVertices z (fun t => t.item) := HasSet.item
  have a : HasVertices z (fun t => S t.w) := hs.capture
  have b : HasVertices z (fun t => T t.w) := ht.capture
  exact ha.filter (fun t R => Disjoint R (S t) ∧ R ⊆ T t) ((disjoint_time i a).conj (i.subset b))

theorem rows_time (hp : HasHeights e p) (ha : HasFamily e A) (hd : Runs e d) :
    Runs e (fun t => priceRows (p t) (A t) (d t)) := by
  refine ha.scan.map _ ((Runs.item _ _ _).pair ?_)
  exact (HasHeights.value (e := setRead A e (fun t => Machine.pack (vertex (n t))))
    (p := fun u => p u.w) (S := fun u => u.item) hp.capture HasSet.item).div hd.capture

theorem fare_time (hp : HasHeights e p) (ha : HasFamily e A) (hd : Runs e d)
    (hv : Runs e (fun t => (v t).val)) (hl : HasOrder e l) :
    Runs e (fun t => Local.fare (A := A t) (fun i => rate (p t) i.val / d t) (v t) (l t)) := by
  apply (EulerPaths.charge_time (EulerPaths.toll_grid_time hp.fst (rows_time hp ha hd)) hv hl).congr
  intro t
  exact EulerPaths.fee_map (f := vertex (n t))
    (fun i j => (EulerPaths.grid_value _ i j).trans (priceRows_eq (p t) (A t) (d t) i j))
    (v t) (l t)

theorem weighted_time (hp : HasHeights e p) (ha : HasFamily e A) (hd : Runs e d)
    (hv : Runs e (fun t => (v t).val)) (hl : HasOrder e l) :
    Runs e (fun t => Local.weighted (A := A t) (fun i => rate (p t) i.val / d t)
      (Local.see (v t) (l t))) := by
  have vs : HasOrder e (fun t => v t :: l t) := hv.cons hl
  let z := setRead A e (fun t => Machine.pack (vertex (n t)))
  have ht : HasVertices z (fun t => (v t.w :: l t.w).toFinset) :=
    (vs.toSet (a := fun t => vertex (n t))).capture
  have i : HasVertices z (fun t => t.item) := HasSet.item
  have r := HasHeights.value (e := z) (p := fun u => p u.w) hp.capture i
  have a := (disjoint_time ht i).branch (Runs.const (0 : ℚ)) (.const 1)
  apply (ha.sum (fun t i => rate (p t) i / d t * Local.see (v t) (l t) i)
    ((r.div hd.capture).mul a)).congr
  intro t
  exact (Finset.sum_attach (A t) _).symm

theorem value_time {H : ∀ t, Local.Candidate (x t) (T t)}
    (hp : HasHeights e p) (hb : HasVertices e B) (hs : HasVertices e S)
    (ht : HasVertices e T) (hd : Runs e d) (hh : Runs e (fun t => candidateCode (H t))) :
    Runs e (fun t => value (active (p t) (B t)) (prices (p t) (B t)) (S t) (d t) (H t)) := by
  have ha := relevant_time (active_time hp hb) hs ht
  have hv : Runs e (fun t => (H t).start.val.val) := hh.fst
  have hl : HasOrder e (fun t => (H t).trail) := hh.snd.snd
  have w := weighted_time hp ha hd hv hl
  have f := fare_time hp ha hd hv hl
  exact (((Runs.const Certificate.Tour.B).mul w).sub f).congr
    (fun t => (active_value (p t) (d t) (B t) (S t) (T t) (H t)).symm)

end ATSP.Runtime.Decision
