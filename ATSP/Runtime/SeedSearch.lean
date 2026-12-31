/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Sparse
public import ATSP.Cover.Routes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Searching for a closed support walk satisfying equation (23)

Each test joins two or three supplied paths. A final empty path represents
the two-path case. Nested searches stop on the first successful test and
do not construct a list of all triples. Only the compact table contributes
to the price sums used by the search.
-/

set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.SeedSearch
open Finset Path Network Cover Cover.Marks Cover.Interval
open Prices.Compact (Point prices)

abbrev Walk (V : Type*) := V × List V

variable {V : Type*} [DecidableEq V]

def check (x : Amount V) (t : V) :
    (s : V) → (l : List V) → Decidable (SupportWalk x s t l)
  | s, [] => decidable_of_iff (s = t)
      ⟨fun h => ⟨List.isChain_singleton _,h⟩,fun h => h.2⟩
  | s, u :: l =>
    letI := check x t u l
    decidable_of_iff (0 < x (s,u) ∧ SupportWalk x u t l) (by
      simp only [SupportWalk,List.isChain_cons_cons,finish,and_assoc])

def join (a b d : Walk V) : Walk V := (a.1,a.2 ++ b.2 ++ d.2)

variable [Fintype V] {x : Amount V} {p : Point V} {B : Finset V}
    {c : DirectedMetric V} {L : List (Walk V)} {π : V → ℚ}

def Good (x : Amount V) (p : Point V) (B : Finset V) (c : DirectedMetric V) (w : Walk V) :=
  SupportWalk x w.1 w.1 w.2 ∧ w.2.length ≤ 3 * Fintype.card V ∧
    saving (Fintype.card V) (∑ R, prices p B R) ≤
      3585 / 1000 * covered Subtype.val (prices p B) (w.1 :: w.2).toFinset -
        charge c.cost w.1 w.2

def trial (x : Amount V) (p : Point V) (B : Finset V) (c : DirectedMetric V)
    (a b d : Walk V) : Option (Walk V) :=
  let w := join a b d
  letI := check x w.1 w.1 w.2
  if finish a.1 a.2 = b.1 ∧ finish b.1 b.2 = d.1 ∧ finish d.1 d.2 = a.1 ∧
      SupportWalk x w.1 w.1 w.2 ∧ w.2.length ≤ 3 * Fintype.card V ∧
      saving (Fintype.card V) (Sparse.collected p B univ) ≤
        3585 / 1000 * Sparse.collected p B (w.1 :: w.2).toFinset - charge c.cost w.1 w.2
    then some w else none

def scan (x : Amount V) (p : Point V) (B : Finset V) (c : DirectedMetric V)
    (L : List (Walk V)) : Option (Walk V) :=
  L.findSome? fun a => L.findSome? fun b =>
    ((a.1,[]) :: L).findSome? (trial x p B c a b)

def select (x : Amount V) (p : Point V) (B : Finset V) (c : DirectedMetric V)
    (L : List (Walk V)) (r : V) : Walk V :=
  (scan x p B c L).getD (r,[])

theorem trial_eq (a b d : Walk V) {w : Walk V} :
    trial x p B c a b d = some w ↔
      finish a.1 a.2 = b.1 ∧ finish b.1 b.2 = d.1 ∧ finish d.1 d.2 = a.1 ∧
      Good x p B c (join a b d) ∧ join a b d = w := by
  have total : Sparse.collected p B univ = ∑ R, prices p B R := by
    rw [Sparse.collected_eq,Deletion.paid_univ]
  dsimp only [trial]
  split
  next ok =>
    obtain ⟨ab,bd,da,supp,size,score⟩ := ok
    rw [total,Sparse.collected_eq] at score
    have hg : Good x p B c (join a b d) := ⟨supp,size,score⟩
    simp [ab,bd,da,hg]
  next bad =>
    constructor
    · intro h
      contradiction
    · rintro ⟨ab,bd,da,hg,_⟩
      exfalso
      apply bad
      refine ⟨ab,bd,da,hg.1,hg.2.1,?_⟩
      rw [total,Sparse.collected_eq]
      exact hg.2.2

theorem sound {w : Walk V} (he : scan x p B c L = some w) : Good x p B c w := by
  obtain ⟨a,_,he⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨b,_,he⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨d,_,he⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨_,_,_,good,rfl⟩ := (trial_eq a b d).mp he
  exact good

theorem present {a b d : Walk V} (ha : a ∈ L) (hb : b ∈ L) (hd : d ∈ (a.1,[]) :: L)
    (hab : finish a.1 a.2 = b.1) (hbd : finish b.1 b.2 = d.1) (hda : finish d.1 d.2 = a.1)
    (good : Good x p B c (join a b d)) : (scan x p B c L).isSome := by
  unfold scan
  refine List.findSome?_isSome_iff.mpr ⟨a,ha,List.findSome?_isSome_iff.mpr
    ⟨b,hb,List.findSome?_isSome_iff.mpr ⟨d,hd,?_⟩⟩⟩
  rw [(trial_eq a b d).mpr ⟨hab,hbd,hda,good,rfl⟩]
  rfl

/-- Count tests along the prefix inspected by a first-success search. -/
def probes {α β : Type*} (run : α → Option β) (cost : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: as => cost a + if (run a).isSome then 0 else probes run cost as

theorem probes_bound {α β : Type*} (run : α → Option β) (cost : α → ℕ) (as : List α)
    {k : ℕ} (bound : ∀ a, cost a ≤ k) : probes run cost as ≤ as.length * k := by
  induction as with
  | nil => simp [probes]
  | cons a as ih =>
    rw [probes,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add _ (bound a)
    split
    · exact Nat.zero_le _
    · exact ih

def tests (x : Amount V) (p : Point V) (B : Finset V) (c : DirectedMetric V) (L : List (Walk V)) :=
  let step (a b : Walk V) := ((a.1,[]) :: L).findSome? (trial x p B c a b)
  let count (a b : Walk V) := probes (trial x p B c a b) (fun _ => 1) ((a.1,[]) :: L)
  probes (fun a => L.findSome? (step a)) (fun a => probes (step a) (count a) L) L

theorem tests_bound (x : Amount V) (p : Point V) (B : Finset V) (c : DirectedMetric V)
    (L : List (Walk V)) : tests x p B c L ≤ L.length * (L.length * (L.length + 1)) := by
  unfold tests
  refine probes_bound _ _ _ (fun a => probes_bound _ _ _ (fun b => ?_))
  simpa only [List.length_cons,Nat.mul_one] using
    probes_bound (trial x p B c a b) (fun _ => 1) ((a.1,[]) :: L) (k := 1) (fun _ => le_rfl)

/-- The witness condition supplied by interval path enumeration. -/
def routes (x : Amount V) (p : Point V) (B : Finset V) (L : List (Walk V))
    (u v : V) (X : Finset V) : Prop :=
  ∃ l, (u,l) ∈ L ∧ SupportWalk x u v l ∧
    (∀ R ∈ family (prices p B), Valid R u l) ∧ (u :: l).toFinset = X

variable {H : Cover.Marks.Paths V} {s t : V} {l : List V}

theorem extract (hx : TourFeasible x)
    (h : Prices.System 0 (Prices.arcCost c) x (prices p B) π)
    (eq : H.route = routes x p B L) {X : Finset V} (hr : H.route s t X) :
    ∃ l, (s,l) ∈ L ∧ SupportWalk x s t l ∧ (s :: l).toFinset = X ∧
      charge c.cost s l = pathToll Subtype.val (prices p B) s X + (π s - π t) ∧
      l.length < Fintype.card V := by
  rw [eq] at hr
  obtain ⟨l,mem,hl,hv,rfl⟩ := hr
  have bound := card_le_univ (s :: l).toFinset
  rw [List.toFinset_card_of_nodup (Cover.Interval.nodup hx hl hv),List.length_cons] at bound
  refine ⟨l,mem,hl,rfl,?_,bound⟩
  rw [accounting h hl,pathToll]
  congr 1
  refine sum_congr rfl fun R _ => ?_
  rcases (h.nonneg R).eq_or_lt with hz | hp
  · simp [← hz,Marks.toll,met]
  · exact (toll_eq (hv _ (mem_family.mpr (.inl ⟨R,hp,rfl⟩))) _).symm

omit [Fintype V] in
theorem visits_append (hl : SupportWalk x s t l) (m : List V) :
    (s :: (l ++ m)).toFinset = (s :: l).toFinset ∪ (t :: m).toFinset := by
  ext v
  rw [← List.cons_append,List.mem_toFinset,List.mem_append,mem_union,List.mem_toFinset,
      List.mem_toFinset,List.mem_cons (a := v) (b := t)]
  have he : v = t → v ∈ s :: l := fun hv => hv.symm ▸ last_mem hl
  tauto

theorem complete (hx : TourFeasible x)
    (h : Prices.System 0 (Prices.arcCost c) x (prices p B) π)
    (eq : H.route = routes x p B L) {X : Finset V} {W : ℚ}
    (seed : Seed H Subtype.val (prices p B) X W)
    (hs : saving (Fintype.card V) (∑ R, prices p B R) ≤
      3585 / 1000 * covered Subtype.val (prices p B) X - W) : (scan x p B c L).isSome := by
  cases seed with
  | @pair u _ _ _ hu hv =>
    obtain ⟨a,ma,ha,ea,ca,na⟩ := extract hx h eq hu
    obtain ⟨b,mb,hb,eb,cb,nb⟩ := extract hx h eq hv
    refine present ma mb (d := (u,[])) List.mem_cons_self ha.2 hb.2 rfl ?_
    simp only [Good,join,List.append_nil]
    refine ⟨ha.append hb,?_,?_⟩
    · rw [List.length_append]
      omega
    · rw [visits_append ha,ea,eb,ha.charge_append,ca,cb]
      linarith only [hs]
  | @triple u _ _ _ _ _ hu hv hw =>
    obtain ⟨a,ma,ha,ea,ca,na⟩ := extract hx h eq hu
    obtain ⟨b,mb,hb,eb,cb,nb⟩ := extract hx h eq hv
    obtain ⟨d,md,hd,ed,cd,nd⟩ := extract hx h eq hw
    refine present ma mb (List.mem_cons_of_mem _ md) ha.2 hb.2 hd.2 ?_
    change Good x p B c (u,a ++ b ++ d)
    refine ⟨(ha.append hb).append hd,?_,?_⟩
    · change (a ++ b ++ d).length ≤ _
      simp only [List.length_append]
      omega
    · change _ ≤ 3585 / 1000 *
        covered Subtype.val (prices p B) (u :: (a ++ b ++ d)).toFinset -
        charge c.cost u (a ++ b ++ d)
      rw [visits_append (ha.append hb),visits_append ha,ea,eb,ed,
        (ha.append hb).charge_append,ha.charge_append,ca,cb,cd]
      linarith only [hs]

/-- Equation (23) for the actual walk returned by the search. -/
theorem select_spec (r : V) (hx : TourFeasible x)
    (h : Prices.System 0 (Prices.arcCost c) x (prices p B) π) (hn : 14 ≤ Fintype.card V)
    (paths : ∃ H : Cover.Marks.Paths V, H.route = routes x p B L) :
    let w := select x p B c L r
    SupportWalk x w.1 w.1 w.2 ∧ w.2.length ≤ 3 * Fintype.card V ∧
      saving (Fintype.card V) (∑ R, prices p B R) ≤
        3585 / 1000 * covered Subtype.val (prices p B) (w.1 :: w.2).toFinset -
          charge c.cost w.1 w.2 := by
  obtain ⟨H,eq⟩ := paths
  obtain ⟨X,W,seed,hs⟩ := seed_saving H (fun R => R.property.1) h.nonneg hn
  have ok := complete hx h eq seed hs
  change Good x p B c (select x p B c L r)
  unfold select
  cases he : scan x p B c L with
  | none => rw [he] at ok; contradiction
  | some w => exact sound he

end ATSP.Runtime.SeedSearch
