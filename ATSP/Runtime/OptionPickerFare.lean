/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionReach
public import ATSP.Runtime.OptionPickerSaving
public import ATSP.Runtime.ReturnTimeThresholds
public import ATSP.Runtime.ReturnTimeMarks
public import ATSP.Runtime.ReturnTimeDistance

/-! # Computing normalized fares from the subdivided price ledger -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)
open Finset
section
variable {m : ℕ} {S T : Finset (V m)} {x φ : Amount (V m)}
    {Y : Prices.Shore ({none} : Finset (V m)) → ℚ} {L : List (V m)}
    {edge : V m → V m → ℚ} {As : List (Finset (V m))} {book : Pricing.Ledger}

def rate (book : Pricing.Ledger) (d : ℚ) (U : Finset (V m)) :=
  ReturnTime.raw book (Machine.pack (vertex m) U) / d

def priceRows (book : Pricing.Ledger) (A : Finset (Finset (V m))) (d : ℚ) :=
  (Machine.ordered (Machine.pack (vertex m)) A).map fun S =>
    (Machine.pack (vertex m) S,rate book d S)

theorem rows_eq (book : Pricing.Ledger) (A : Finset (Finset (V m))) (d : ℚ) (i j : V m) :
    Pricing.tollAt (priceRows book A d) (vertex m i) (vertex m j) =
      Local.tariff (A := A) (fun S => rate book d S.val) i j := by
  rw [Pricing.tollAt,priceRows,List.map_map,← List.sum_toFinset _ (ordered_nodup _ _),
    ordered_set,Local.tariff]
  have h (S : Finset (V m)) (a b : V m) :
      Pricing.entersList (Machine.pack (vertex m) S) (vertex m a) (vertex m b) =
        Prices.enters S (a,b) := by simp [Pricing.entersList,Prices.enters]
  simp only [Function.comp_def,h]
  exact (Finset.sum_attach A
    (fun S => rate book d S * (Prices.enters S (i,j) + Prices.enters S (j,i)) / 2)).symm

theorem rate_eq (ha : Reach.Active As.toFinset Y)
    (hy : ∀ U, ReturnTime.raw book (Machine.pack (vertex m) U.val) = Y U)
    (S T : Finset (V m)) (d : ℚ) :
    (fun U : Decision.relevant As.toFinset S T => rate book d U.val) =
      fun U => Local.rawPrice Y S U.val / d := by
  funext U
  obtain ⟨hi,hd,_⟩ := Finset.mem_filter.mp U.property
  obtain ⟨R,hr,_⟩ := (ha U.val).mp hi
  rw [← hr,Local.raw_eq,Deletion.residual,ite_eq_left (hr.symm ▸ hd),rate,hy R]
end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (V (n t))} {S T : ∀ t, Finset (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {d : Ω → ℚ} {v : ∀ t, V (n t)} {l L : ∀ t, List (V (n t))}
    {edge : ∀ t, V (n t) → V (n t) → ℚ} {book : Ω → Pricing.Ledger}
    {Q : Ω → Finset ℚ} {H : ∀ t, Local.Candidate (x t) (T t)}
    {W Z : ∀ t, Table.Labels (V (n t) × V (n t)) (T t) Short.row}
    {G : ∀ t, Table.Geometry (T t)}

theorem relevant_time (ha : HasFamily e A) (hs : HasVertices e S) (ht : HasVertices e T) :
    HasFamily e (fun t => Decision.relevant (A t) (S t) (T t)) := by
  let z := setRead A e (fun t => Machine.pack (vertex (n t)))
  have i : HasVertices z (fun t => t.item) := HasSet.item
  have a : HasVertices z (fun t => S t.w) := hs.capture
  have b : HasVertices z (fun t => T t.w) := ht.capture
  exact ha.filter (fun t R => Disjoint R (S t) ∧ R ⊆ T t) ((disjoint_time i a).conj (i.subset b))

theorem rows_time (hb : Runs e book) (ha : HasFamily e A) (hd : Runs e d) :
    Runs e (fun t => priceRows (book t) (A t) (d t)) := by
  refine ha.scan.map _ ((Runs.item _ _ _).pair ?_)
  exact (ReturnTime.raw_time (e := setRead A e (fun t => Machine.pack (vertex (n t))))
    hb.capture (Runs.item _ _ _)).div hd.capture

theorem fare_time (hn : Runs e n) (hb : Runs e book) (ha : HasFamily e A) (hd : Runs e d)
    (hv : Runs e (fun t => vertex (n t) (v t))) (hl : HasOrder e l) :
    Runs e (fun t => Local.fare (A := A t) (fun i => rate (book t) (d t) i.val) (v t) (l t)) := by
  apply (EulerPaths.charge_time (EulerPaths.toll_grid_time (hn.plus (.const 1)) (rows_time hb ha hd)) hv hl).congr
  intro t
  exact EulerPaths.fee_map (f := vertex (n t))
    (fun i j => (grid_cost _ i j).trans (rows_eq (book t) (A t) (d t) i j))
    (v t) (l t)

theorem weighted_time (hb : Runs e book) (ha : HasFamily e A) (hd : Runs e d)
    (hv : Runs e (fun t => vertex (n t) (v t))) (hl : HasOrder e l) :
    Runs e (fun t => Local.weighted (A := A t) (fun i => rate (book t) (d t) i.val)
      (Local.see (v t) (l t))) := by
  have vs : HasOrder e (fun t => v t :: l t) := hv.cons hl
  let z := setRead A e (fun t => Machine.pack (vertex (n t)))
  have ht : HasVertices z (fun t => (v t.w :: l t.w).toFinset) :=
    (vs.toSet (a := fun t => vertex (n t))).capture
  have i : HasVertices z (fun t => t.item) := HasSet.item
  have r := ReturnTime.raw_time (e := z) hb.capture i
  have a := (disjoint_time ht i).branch (Runs.const (0 : ℚ)) (.const 1)
  apply (ha.sum (fun t i => rate (book t) (d t) i * Local.see (v t) (l t) i)
    ((r.div hd.capture).mul a)).congr
  intro t
  exact (Finset.sum_attach (A t) _).symm

end ATSP.Runtime.OptionTape.ShortPick
