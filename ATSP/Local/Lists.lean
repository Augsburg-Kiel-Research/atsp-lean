/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Supply
public import ATSP.Local.Repair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Lemma 6, paths through a true vertex

Both lists are stored with the pivot last. The second runs in the reversed
graph, with its labels transposed. The two capacity tests are on original
port labels. For each noncentral price the visit bound is obtained at a
maximal noncentral ancestor and then inherited by inclusion.
-/

@[expose] public section
namespace ATSP.Local
open Finset Path Network Prices Rank

variable {V : Type*} [DecidableEq V] [Fintype V] {T R M : Finset V} {v : V}
    {x f : Amount V} {A : Finset (Finset V)} {p : Piece V}

structure Bundle (V : Type*) where
  n : ℕ
  row : Fin n → Piece V
  weight : Fin n → ℚ

def Bundle.visit (L : Bundle V) (R : Finset V) : ℚ :=
  ∑ i, L.weight i * (L.row i).indicator R

def Bundle.load (L : Bundle V) (e : V × V) : ℚ :=
  ∑ i, if (L.row i).label = e then L.weight i else 0

structure Valid (x : Amount V) (T : Finset V) (v : V) (A : Finset (Finset V))
    (L : Bundle V) : Prop where
  size : L.n ≤ Fintype.card V * Fintype.card V + 1
  positive : ∀ i, 0 < L.weight i
  unit : ∑ i, L.weight i = 1
  port : ∀ e, L.load e ≤ x e
  inward : ∀ i, Inward x T v (L.row i)
  simple : ∀ i, ((L.row i).start :: (L.row i).tail).Nodup
  once : ∀ i R, R ∈ A → Once R (L.row i).start (L.row i).tail

theorem fix_piece (h : Supply x f T v) (hs : Shores x T A)
    (ht : ∀ R ∈ A, incoming x R = 1) (hp : Inward f T v p) :
    ∃ q, Inward x T v q ∧ (q.start :: q.tail).Nodup ∧ q.label = p.label ∧
      (∀ R ∈ A, Once R q.start q.tail) ∧
      ∀ M ∈ remote A v, Outer (remote A v) M → q.indicator M ≤ incoming p.arcs M := by
  obtain ⟨l,hl,nd,once,le⟩ := repair (hs.remote v) (hp.mono h.le).inside
  let q : Piece V := ⟨p.outside,p.start,l⟩
  refine ⟨q,⟨hp.exterior,(hp.mono h.le).port,hl⟩,nd,rfl,?_,?_⟩
  · intro R hr
    by_cases hv : v ∈ R
    · have h₀ := once_of_closed hp.inside (R := R)
        (fun _ _ => h.closed (hs.inside _ hr) hv (ht _ hr))
      exact (le R (hs.central hr hv)).trans h₀
    exact once _ (mem_filter.mpr ⟨hr,hv⟩)
  · intro M hm ho
    have sub := hs.inside M (mem_filter.mp hm).1
    have out : p.outside ∉ M := fun he => hp.exterior (sub he)
    rw [Piece.incoming]
    change hit M p.start l ≤ enters M (p.outside,p.start) + _
    rw [hit_eq (once _ hm)]
    simp only [enters,out,not_false_eq_true,and_true]
    exact add_le_add_right (le _ ho) _

/-- Price a simultaneous family of path vectors on one entering cut. -/
theorem sum_incoming {n : ℕ} (q : Fin n → Piece V) (w : Fin n → ℚ)
    (cap : ∀ e, ∑ i, w i * (q i).arcs e ≤ f e) (M : Finset V) :
    ∑ i, w i * incoming (q i).arcs M ≤ incoming f M := by
  simp only [incoming,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact sum_le_sum fun j _ => cap (j,i)

theorem one_list (hv : v ∈ T) (h : Supply x f T v) (hs : Shores x T A)
    (ht : ∀ R ∈ A, incoming x R = 1) :
    ∃ L, Valid x T v A L ∧ ∀ M ∈ remote A v, Outer (remote A v) M →
      L.visit M ≤ incoming f M := by
  obtain ⟨n,q,w,sz,good,tot,cap⟩ := decompose hv h.toDemand zero_lt_one
  choose z hz nd eq once le using fun i => fix_piece h hs ht (good i).2
  let L : Bundle V := ⟨n,z,w⟩
  refine ⟨L,⟨?_,fun i => (good i).1,tot,?_,hz,nd,once⟩,?_⟩
  · have hh := card_le_univ (positive f)
    rw [Fintype.card_prod] at hh
    exact sz.trans (Nat.add_le_add_right hh _)
  · intro e
    refine le_trans ?_ ((cap e).trans (h.le e))
    change (∑ i, if (z i).label = e then w i else 0) ≤ _
    refine sum_le_sum fun i _ => ?_
    have hw := (good i).1.le
    rw [eq]
    split
    · rename_i he
      subst e
      exact le_mul_of_one_le_right hw (q i).used
    · exact mul_nonneg hw ((q i).nn e)
  · intro M hm ho
    refine le_trans ?_ (sum_incoming q w cap M)
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i M hm ho) (good i).1.le

theorem Valid.mono {L : Bundle V} (h : Valid x T v A L) (sub : R ⊆ M) :
    L.visit R ≤ L.visit M :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hit_mono sub _ _) (h.positive i).le

theorem Valid.forward {L : Bundle V} (h : Valid (rev x) T v A L) (i : Fin L.n) :
    let p := L.row i
    p.outside ∉ T ∧ 0 < x (p.start,p.outside) ∧
    ∃ l, Route x T v p.start l ∧ (v :: l).Nodup ∧
      (∀ R ∈ A, Once R v l) ∧ ∀ R, hit R v l = p.indicator R :=
  ⟨(h.inward i).exterior,(h.inward i).port,
    reverse_valid (h.inward i).inside (h.simple i) (h.once i)⟩

/-- Lemma 6. The exterior need not be a singleton, and the block itself
may be a priced set. Output labels in Q use the head-tail order. -/
theorem lemma_six (hx : TourFeasible x) (ht : T ≠ univ) (hv : v ∈ T)
    (hs : Shores x T A) (he : ∀ R ∈ A, incoming x R = 1) :
    ∃ P Q, Valid x T v A P ∧ Valid (rev x) T v A Q ∧
      ∀ R ∈ A, v ∉ R → P.visit R + Q.visit R ≤ 1 := by
  obtain ⟨f,g,hf,hg,balance⟩ := supply_pair hx ht hv
  obtain ⟨P,hP,hp⟩ := one_list hv hf hs he
  have tight (R) (hr : R ∈ A) : incoming (rev x) R = 1 :=
    (cut_balance hx.balance R).trans (he R hr)
  obtain ⟨Q,hQ,hq⟩ := one_list hv hg hs.reversed tight
  refine ⟨P,Q,hP,hQ,fun R hr hn => ?_⟩
  obtain ⟨M,hm,sub,ho⟩ := (hs.remote v).maximal (mem_filter.mpr ⟨hr,hn⟩)
  have heq := balance M (hs.inside M (mem_filter.mp hm).1) (mem_filter.mp hm).2
  exact ((add_le_add (hP.mono sub) (hQ.mono sub)).trans
    (add_le_add (hp _ hm ho) (hq _ hm ho))).trans_eq (heq.trans (he M (mem_filter.mp hm).1))

/-- The residual shores of a deletion block. -/
def prices {B : Finset V} (Y : Shore B → ℚ) (S T : Finset V) : Finset (Finset V) :=
  (univ.filter fun R => 0 < Deletion.residual Y S R ∧ R.val ⊆ T).image Subtype.val

theorem block_lists {B S : Finset V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    (hx : TourFeasible x) (h : System 0 (arcCost c) x Y π)
    (ht : T ≠ univ) (hv : v ∈ T) :
    ∃ P Q, Valid x T v (prices Y S T) P ∧ Valid (rev x) T v (prices Y S T) Q ∧
      ∀ R ∈ prices Y S T, v ∉ R → P.visit R + Q.visit R ≤ 1 := by
  have mem (R) (hr : R ∈ prices Y S T) :
      ∃ U : Shore B, U.val = R ∧ 0 < Y U ∧ R ⊆ T := by
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hr
    have hh := (mem_filter.mp hu).2
    exact ⟨U,rfl,(Deletion.residual_pos.mp hh.1).1,hh.2⟩
  apply lemma_six hx ht hv
  · refine ⟨?_,?_,?_⟩
    · intro R hr
      obtain ⟨_,_,_,sub⟩ := mem R hr
      exact sub
    · intro R hr
      obtain ⟨U,rfl,hp,_⟩ := mem R hr
      exact h.strong _ hp
    · intro R hr M hm
      obtain ⟨U,rfl,hp,_⟩ := mem R hr
      obtain ⟨W,rfl,hq,_⟩ := mem M hm
      exact h.laminar U W hp hq
  · intro R hr
    obtain ⟨U,rfl,hp,_⟩ := mem R hr
    exact h.tight _ hp

end ATSP.Local
