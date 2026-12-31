/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DecisionRun
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! # Shortening support candidates before running the gate search

Retain the first visit to each required vertex, in order, and connect
successive retained vertices by shortest support paths. The original
endpoint is retained even if it appeared earlier. The new walk earns at
least the old score, and the same reference vertices and codes still work.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Path ATSP.Local Prices Deletion Network ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point)

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {p : Point V} {Y : Shore B → ℚ} {s : Scales.Row}
    {a b t : V} {order w l : List V}

def trim (order : List V) (x : Amount V) (T : Finset V) (edge : V → V → ℚ) (t : V) :
    Finset V → V → List V → List V
  | _, a, [] => (Paths.shortest order x T edge a t).getD []
  | R, a, i :: l =>
    if i ∈ R then
      (Paths.shortest order x T edge a i).getD [] ++ trim order x T edge t (R.erase i) i l
    else trim order x T edge t R a l

omit [DecidableEq V] [Fintype V] in
theorem empty_route (ha : a ∈ T) : Route x T a a [] :=
  ⟨⟨List.isChain_singleton _,rfl⟩,by simp [ha]⟩

theorem trim_spec (full : ∀ i, i ∈ order) (hn : ∀ R, 0 ≤ Y R)
    (R : Finset V) (h : Route x T a b w) (g : Route x T b t l) :
    let m := trim order x T (toll Y) t R a l
    Route x T a t m ∧ (∀ i ∈ R, i ∈ l → i ∈ a :: m) ∧
      charge (toll Y) a m ≤ charge (toll Y) a (w ++ l) ∧
      m.length ≤ (R.card+1)*Fintype.card V := by
  induction l generalizing a b w R with
  | nil =>
    obtain ⟨m,hm,le⟩ := Paths.shortest_bound full hn (h.append g)
    obtain ⟨hr,len⟩ := Paths.shortest_route hm
    simp only [trim,hm,Option.getD_some]
    refine ⟨hr,by simp,le,?_⟩
    rw [Nat.add_mul,one_mul]
    exact len.le.trans (Nat.le_add_left _ _)
  | cons i l ih =>
    have step : Route x T a i (w ++ [i]) :=
      h.append ((empty_route g.tail.start).cons g.start g.walk.1.rel)
    by_cases hi : i ∈ R
    · obtain ⟨m,hm,le⟩ := Paths.shortest_bound full hn step
      obtain ⟨hr,len⟩ := Paths.shortest_route hm
      obtain ⟨hu,keep,cost,size⟩ := ih (R.erase i) (empty_route g.tail.start) g.tail
      simp only [trim,ite_eq_left hi,hm,Option.getD_some]
      refine ⟨hr.append hu,?_,?_,?_⟩
      · intro j hj hj'
        rw [← List.cons_append,List.mem_append]
        by_cases he : j = i
        · subst j
          exact .inl (List.mem_of_getLast? hr.last)
        have hj'' := keep j (mem_erase.mpr ⟨he,hj⟩) ((List.mem_cons.mp hj').resolve_left he)
        exact .inr ((List.mem_cons.mp hj'').resolve_left he)
      · rw [hr.walk.charge_append,show w ++ (i :: l) = (w ++ [i]) ++ l by simp,
          step.walk.charge_append]
        exact add_le_add le cost
      · rw [List.length_append,Nat.add_mul,one_mul,add_comm]
        rw [card_erase_add_one hi] at size
        exact Nat.add_le_add size len.le
    · obtain ⟨hu,keep,cost,size⟩ := ih R step g.tail
      simp only [trim,ite_eq_right hi]
      refine ⟨hu,fun j hj hj' => keep j hj ?_,?_,size⟩
      · exact (List.mem_cons.mp hj').resolve_left (fun he => hi (he ▸ hj))
      · simpa using cost

namespace Request
variable (q : Request x φ p B S T)

def shorten (H : Candidate x T) : Candidate x T :=
  ⟨H.start,H.stop,trim q.order x T (Sparse.edge p B) H.stop univ H.start H.trail,by
    rw [Sparse.edge_eq]
    exact (trim_spec q.full q.sys.nonneg univ (empty_route H.path.start) H.path).1⟩

def maxLength (n : ℕ) := (n+1)*n

theorem short (H : Candidate x T) :
    (q.shorten H).trail.length ≤ maxLength (Fintype.card V) ∧
    (H.start.val :: H.trail).toFinset ⊆ (H.start.val :: (q.shorten H).trail).toFinset ∧
    charge (toll (Prices.Compact.prices p B)) H.start (q.shorten H).trail ≤
      charge (toll (Prices.Compact.prices p B)) H.start H.trail := by
  obtain ⟨_,keep,le,size⟩ := trim_spec q.full q.sys.nonneg univ (empty_route H.path.start) H.path
  rw [card_univ] at size
  simp only [shorten,Sparse.edge_eq]
  refine ⟨size,fun i hi => List.mem_toFinset.mpr ?_,le⟩
  rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with rfl|h
  · exact List.mem_cons_self
  exact keep i (mem_univ i) h

theorem score_le (hw : q.probe = some s) (H : Candidate x T) :
    let Y := localPrice (Prices.Compact.prices p B) S T q.diameter
    H.value Y ≤ (q.shorten H).value Y := by
  obtain ⟨_,sub,cost⟩ := q.short H
  have hp := (q.probe_iff.mp hw).2.1
  have mono (R : Finset V) :
      hit R H.start H.trail ≤ hit R H.start (q.shorten H).trail := by
    by_cases hd : Disjoint (H.start.val :: (q.shorten H).trail).toFinset R
    · rw [hit,ite_eq_left (disjoint_of_subset_left sub hd)]
      exact hit_nonneg _ _ _
    exact (hit_le _ _ _).trans_eq (ite_eq_right hd).symm
  dsimp only [Candidate.value,Local.score]
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ (by norm_num [Certificate.Tour.B])) ?_
  · exact sum_le_sum fun R _ =>
      mul_le_mul_of_nonneg_left (mono R.val) (local_nonneg q.sys.nonneg hp.le R)
  · rw [restrict_fare q.block q.sys (q.shorten H).path,restrict_fare q.block q.sys H.path]
    exact div_le_div_of_nonneg_right cost hp.le

theorem preserve (hw : q.probe = some s) {H : Candidate x T} {i j : T}
    {r : Table.ArmChoice} {k : Table.Code} (ok : (q.localData hw).succeeds H i j r k) :
    (q.localData hw).succeeds (q.shorten H) i j r k := by
  unfold GenericData.succeeds Candidate.Good at *
  exact le_trans ok (q.score_le hw H)

/-- The existential input for the special branch can satisfy both a
total trial count bound and a uniform bound on every walk in the list. -/
theorem exists_short_input (hex : ∀ s ∈ Scales.rows, Table.Excluded s)
    (need : Needs x φ (Prices.Compact.prices p B) T) :
    ∃ (C : List (Candidate x T)) (hc : C.length ≤ budget (Fintype.card V) T.card),
      (∀ H ∈ C, H.trail.length ≤ maxLength (Fintype.card V)) ∧
      (trials C (vertices T q.order)).length ≤ limit (Fintype.card V) T.card ∧
      ∃ a, q.run C hc = some a ∧ a.H ∈ C := by
  obtain ⟨s,hw⟩ := q.needed.mpr need
  obtain ⟨D,hD,H,hH,i,j,r,k,ok⟩ := (q.localData hw).choose (hex s (q.localData hw).member)
  let C := D.toList.map q.shorten
  have hc : C.length ≤ budget (Fintype.card V) T.card := by
    unfold C
    rwa [List.length_map,length_toList]
  have hin : q.shorten H ∈ C := List.mem_map.mpr ⟨H,mem_toList.mpr hH,rfl⟩
  obtain ⟨a,hs,hmem,_⟩ := q.run_spec hw hc ⟨_,hin,i,j,r,k,q.preserve hw ok⟩
  refine ⟨C,hc,?_,(q.size hc).2,a,hs,hmem⟩
  intro W hW
  obtain ⟨G,_,rfl⟩ := List.mem_map.mp hW
  exact (q.short G).1

end Request
end ATSP.Runtime.Decision
