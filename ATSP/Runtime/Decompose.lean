/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Normalize
public import ATSP.Local.Flow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Computing the inward flow decomposition for Lemma 6

Each step computes a single table of support paths to the pivot and
selects a positive crossing arc with a reachable head. The minimum over
the remaining demand and all arc capacities along this path gives the
mass to remove. A nonfinal step deletes at least one positive arc.
-/

@[expose] public section
namespace ATSP.Runtime.Decompose
open Finset Local

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset V} {v : V}
    {L : List V} {f : Amount V} {m : ℚ} {p : Piece V}

def candidates (L : List V) (f : Amount V) (T : Finset V) (v : V) :=
  L.product (Paths.table f T v (fun _ _ => 0) L (Fintype.card V))

theorem candidate_count (L : List V) (f : Amount V) (T : Finset V) (v : V) :
    (candidates L f T v).length ≤ L.length * L.length :=
  (List.length_product L _).trans_le (Nat.mul_le_mul_left _ Paths.table_size)

def test (f : Amount V) (T : Finset V) (q : V × V × List V) :=
  decide (q.1 ∉ T ∧ 0 < f (q.1,q.2.1))

def pick (L : List V) (f : Amount V) (T : Finset V) (v : V) : Option (Piece V) :=
  ((candidates L f T v).find? (test f T)).map fun q =>
    ⟨q.1,q.2.1,Paths.prune q.2.1 q.2.2⟩

theorem pick_spec (full : ∀ i, i ∈ L) (hv : v ∈ T) (h : Demand f T v m) (hp : 0 < m) :
    ∃ p, pick L f T v = some p ∧ Inward f T v p ∧ (p.start :: p.tail).Nodup := by
  cases he : (candidates L f T v).find? (test f T) with
  | none =>
    obtain ⟨q,hq,nd⟩ := h.path hv hp
    obtain ⟨l,hl,_⟩ := Paths.optimal (c := fun _ _ => 0) full hq.inside nd.length_le_card
    have hc : (q.outside,q.start,l) ∈ candidates L f T v :=
      List.mem_product.mpr ⟨full _,hl⟩
    exact ((List.find?_eq_none.mp he _ hc) (decide_eq_true ⟨hq.exterior,hq.port⟩)).elim
  | some q =>
    have hq := List.find?_some he
    rw [test,decide_eq_true_eq] at hq
    obtain ⟨hout,hpos⟩ := hq
    have ht := (List.mem_product.mp (List.mem_of_find?_eq_some he)).2
    obtain ⟨hr,nd,_⟩ := Paths.prune_spec (Paths.sound ht).1
    exact ⟨⟨q.1,q.2.1,Paths.prune q.2.1 q.2.2⟩,by rw [pick,he]; rfl,⟨hout,hpos,hr⟩,nd⟩

def limits (f : Amount V) (p : Piece V) (m : ℚ) : Finset ℚ :=
  insert m ((positive p.arcs).image (fun e => f e / p.arcs e))

def bottleneck (f : Amount V) (p : Piece V) (m : ℚ) :=
  (limits f p m).min' (insert_nonempty _ _)

theorem peel_spec (h : Demand f T v m) (hp : 0 < m) (hh : Inward f T v p) :
    let a := bottleneck f p m
    0 < a ∧ a ≤ m ∧ Demand (f - a • p.arcs) T v (m-a) ∧
      (a < m → positive (f - a • p.arcs) ⊂ positive f) := by
  let a := bottleneck f p m
  have ha : a = m ∨ ∃ e ∈ positive p.arcs, f e / p.arcs e = a :=
    (mem_insert.mp (show a ∈ limits f p m from min'_mem _ _)).imp_right mem_image.mp
  have pos : 0 < a := by
    rcases ha with he|⟨e,he,eq⟩
    · exact hp.trans_eq he.symm
    · have hpos := (mem_filter.mp he).2
      exact (div_pos (hh.along hpos) hpos).trans_eq eq
  refine ⟨pos,min'_le _ _ (mem_insert_self _ _),⟨?_,?_⟩,?_⟩
  · intro i
    change 0 ≤ f i - a * p.arcs i
    apply sub_nonneg.mpr
    rcases (p.nn i).eq_or_lt with hz|ht
    · rw [← hz,mul_zero]
      exact h.nn _
    have hi : f i / p.arcs i ∈ limits f p m :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ht⟩))
    exact (le_div_iff₀ ht).mp (min'_le _ _ hi)
  · intro i hi
    have eq : div (f - a • p.arcs) i = div f i - a * div p.arcs i := by
      simp only [div,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
      ring
    change div (f - a • p.arcs) i = _
    rw [eq,h.net i hi,hh.net hi]
    split <;> ring
  · intro ht
    refine ⟨fun i hi => ?_,fun sub => ?_⟩
    · have hpos : 0 < f i - a * p.arcs i := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,hpos.trans_le
        (sub_le_self _ (mul_nonneg pos.le (p.nn _)))⟩
    · obtain ⟨e,he,eq⟩ := ha.resolve_left ht.ne
      have he' := (mem_filter.mp he).2
      have hit : e ∈ positive f := mem_filter.mpr ⟨mem_univ _,hh.along he'⟩
      have hbad : 0 < f e - a * p.arcs e := (mem_filter.mp (sub hit)).2
      rw [← eq,div_mul_cancel₀ _ he'.ne',sub_self] at hbad
      exact (lt_irrefl _ hbad)

abbrev Rows (V : Type*) := List (Piece V × ℚ)

def peel (L : List V) (T : Finset V) (v : V) : ℕ → Amount V → ℚ → Rows V
  | 0, _, _ => []
  | k+1, f, m =>
    if 0 < m then
      match pick L f T v with
      | none => []
      | some p =>
        let a := bottleneck f p m
        (p,a) :: peel L T v k (f - a • p.arcs) (m-a)
    else []

def run (L : List V) (f : Amount V) (T : Finset V) (v : V) (m : ℚ) :=
  peel L T v (Fintype.card V * Fintype.card V + 1) f m

structure Valid (f : Amount V) (T : Finset V) (v : V) (m : ℚ) (P : Rows V) : Prop where
  size : P.length ≤ (positive f).card + 1
  good : ∀ z ∈ P, 0 < z.2 ∧ Inward f T v z.1 ∧ (z.1.start :: z.1.tail).Nodup
  mass : (P.map Prod.snd).sum = m
  capacity : ∀ e, (P.map fun z => z.2 * z.1.arcs e).sum ≤ f e

theorem peel_zero (L : List V) (T : Finset V) (v : V) (k : ℕ) (f : Amount V) :
    peel L T v k f 0 = [] := by
  cases k <;> simp [peel]

theorem peel_valid (full : ∀ i, i ∈ L) (hv : v ∈ T) (h : Demand f T v m) (hp : 0 < m)
    {k : ℕ} (hk : (positive f).card < k) : Valid f T v m (peel L T v k f m) := by
  induction k generalizing f m with
  | zero => omega
  | succ k ih =>
    obtain ⟨p,he,hp',nd⟩ := pick_spec full hv h hp
    obtain ⟨ha,le,hd,sm⟩ := peel_spec h hp hp'
    let a := bottleneck f p m
    let g := f - a • p.arcs
    let Q := peel L T v k g (m-a)
    have tail : Valid g T v (m-a) Q ∧ Q.length ≤ (positive f).card := by
      rcases le.eq_or_lt with eq|lt
      · have hz : m-a = 0 := sub_eq_zero.mpr eq.symm
        have hn := hd.nn
        simp only [Q,hz,peel_zero]
        exact ⟨⟨Nat.zero_le _,by simp,by simp,fun e => by simpa only [List.map_nil,List.sum_nil] using hn e⟩,Nat.zero_le _⟩
      have hc : (positive g).card < (positive f).card := card_lt_card (sm lt)
      have good := ih hd (sub_pos.mpr lt) (by change (positive g).card < k; omega)
      exact ⟨good,good.size.trans hc⟩
    obtain ⟨good,size⟩ := tail
    rw [peel,ite_eq_left hp,he]
    change Valid f T v m ((p,a) :: Q)
    refine ⟨Nat.succ_le_succ size,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨ha,hp',nd⟩
      obtain ⟨hw,hin,hnd⟩ := good.good _ hz
      exact ⟨hw,hin.mono fun e => sub_le_self _ (mul_nonneg ha.le (p.nn e)),hnd⟩
    · simp [good.mass]
    · intro e
      simp only [List.map_cons,List.sum_cons]
      have hle : (Q.map fun z => z.2 * z.1.arcs e).sum ≤ f e - a * p.arcs e :=
        good.capacity e
      linarith only [hle]

theorem run_spec (full : ∀ i, i ∈ L) (hv : v ∈ T) (h : Demand f T v m) (hp : 0 < m) :
    Valid f T v m (run L f T v m) := by
  have hc := card_le_univ (positive f)
  rw [Fintype.card_prod] at hc
  exact peel_valid full hv h hp (Nat.lt_succ_of_le hc)

def row (P : Rows V) (i : Fin P.length) := (P.get i).1
def weight (P : Rows V) (i : Fin P.length) := (P.get i).2

omit [DecidableEq V] [Fintype V] in
theorem indexed (P : Rows V) (w : Piece V × ℚ → ℚ) :
    ∑ i, w (P.get i) = (P.map w).sum := by
  rw [← Fin.sum_ofFn]
  have he : List.ofFn P.get = P := List.ofFn_getElem
  exact congrArg List.sum ((List.map_ofFn (f := P.get) (g := w)).symm.trans
    (congrArg (List.map w) he))

/-- The indexed form for the list construction in Lemma 6. -/
theorem decompose_spec (full : ∀ i, i ∈ L) (hv : v ∈ T) (h : Demand f T v m) (hp : 0 < m) :
    let P := run L f T v m
    P.length ≤ (positive f).card + 1 ∧
    (∀ i, 0 < weight P i ∧ Inward f T v (row P i)) ∧ (∑ i, weight P i = m) ∧
    ∀ e, ∑ i, weight P i * (row P i).arcs e ≤ f e := by
  let P := run L f T v m
  have hh := run_spec full hv h hp
  refine ⟨hh.size,fun i => ?_,(indexed P Prod.snd).trans hh.mass,fun e => ?_⟩
  · have hg := hh.good _ (P.get_mem i)
    exact ⟨hg.1,hg.2.1⟩
  · exact (indexed P (fun z => z.2 * z.1.arcs e)).trans_le (hh.capacity e)

end ATSP.Runtime.Decompose
