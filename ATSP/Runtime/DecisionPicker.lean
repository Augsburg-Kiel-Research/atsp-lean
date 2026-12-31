/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DecisionRaw
public import ATSP.Runtime.Walk

/-! # A special picker from two candidate generators

The input lists are ordinary triples of vertices and paths. Invalid
triples are discarded. The only required property of each generator
is that its bounded list contains one successful trial in that orientation.
Every further search is implemented here, including reversal of a walk.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point)
open Process (Walk Picker)

variable {V : Type} [DecidableEq V] {B S T : Finset V}
    {x φ : Amount V} {p : Point V} {L : List V}

def routeCheck (x : Amount V) (T : Finset V) (t : V) :
    (s : V) → (l : List V) → Decidable (Route x T s t l)
  | s, [] => decidable_of_iff (s = t ∧ s ∈ T) (by
      constructor
      · rintro ⟨rfl,hs⟩
        exact ⟨⟨List.isChain_singleton _,rfl⟩,by simp [hs]⟩
      · exact fun h => ⟨h.walk.2,h.start⟩)
  | s, u :: l =>
    letI := routeCheck x T t u l
    decidable_of_iff (s ∈ T ∧ 0 < x (s,u) ∧ Route x T u t l)
      ⟨fun h => h.2.2.cons h.1 h.2.1,fun h => ⟨h.start,h.walk.1.rel,h.tail⟩⟩

def certify (x : Amount V) (T : Finset V) (w : Walk V) : Option (Candidate x T) :=
  letI := routeCheck x T w.2.1 w.1 w.2.2
  if h : Route x T w.1 w.2.1 w.2.2 then
    some ⟨⟨w.1,h.start⟩,⟨w.2.1,h.stop⟩,w.2.2,h⟩
  else none

def walk (H : Candidate x T) : Walk V := (H.start,H.stop,H.trail)

theorem certify_walk (H : Candidate x T) : certify x T (walk H) = some H := by
  unfold certify walk
  dsimp only
  rw [dite_eq_left H.path]

abbrev Source (V : Type) := Finset V → Finset V → Amount V → List (Walk V)

variable [Fintype V] {F R : Source V}

def Covers (L : List V) (x : Amount V) (p : Point V) (B : Finset V) (F : Source V) : Prop :=
  ∀ {S T φ} (q : Request x φ p B S T), q.order = L → ∀ {s}, ∀ hw : q.probe = some s,
    (F S T φ).length ≤ budget (Fintype.card V) T.card ∧
    ∃ H, walk H ∈ F S T φ ∧ ∃ i j r k, (q.localData hw).succeeds H i j r k

def choose (L : List V) (full : ∀ i, i ∈ L) (x φ : Amount V) (p : Point V)
    (B S T : Finset V) (F : Source V) :=
  raw L full x φ p B S T ((F S T φ).filterMap (certify x T))

theorem choose_spec (full : ∀ i, i ∈ L) (hf : Covers L x p B F) (q : Request x φ p B S T)
    (he : q.order = L) (hn : Needs x φ (Prices.Compact.prices p B) T) :
    ∃ a : Local.Decision x φ (Prices.Compact.prices p B) S T,
      choose L full x φ p B S T F = some ⟨a.H,a.x₀,a.y₀,a.r,a.k⟩ ∧
      (trials ((F S T φ).filterMap (certify x T)) (vertices T L)).length ≤
        limit (Fintype.card V) T.card := by
  subst L
  obtain ⟨s,hw⟩ := q.needed.mpr hn
  obtain ⟨bound,H,mem,i,j,r,k,ok⟩ := hf q rfl hw
  let C := (F S T φ).filterMap (certify x T)
  have hc : C.length ≤ budget (Fintype.card V) T.card :=
    (List.length_filterMap_le _ _).trans bound
  have hh : H ∈ C := List.mem_filterMap.mpr ⟨walk H,mem,certify_walk H⟩
  obtain ⟨a,_,_,found⟩ := q.run_spec hw hc ⟨H,hh,i,j,r,k,ok⟩
  exact ⟨a,(q.raw_eq hw C).trans found,(q.size hc).2⟩

def picker (default : V) (L : List V) (full : ∀ i, i ∈ L) (x : Amount V)
    (p : Point V) (B : Finset V) (F R : Source V) : Picker V :=
  fun S T φ _ =>
    if Paths.needs L x φ T (Sparse.edge p B) then
      ((choose L full x φ p B S T F).map fun a => walk a.H).getD (default,default,[])
    else
      ((choose L full (rev x) (rev (x-φ)) p B S T R).map fun a =>
        (a.H.stop.val,a.H.start.val,(a.H.start.val :: a.H.trail).reverse.tail)).getD
        (default,default,[])

theorem picker_spec (default : V) (full : ∀ i, i ∈ L) (nd : L.Nodup)
    {c : DirectedMetric V} {π : V → ℚ}
    (h : System 0 (arcCost c) x (Prices.Compact.prices p B) π) (hx : TourFeasible x)
    (hf : Covers L x p B F) (hr : Covers L (rev x) p B R) :
    Process.Special x (Prices.Compact.prices p B) (picker default L full x p B F R) := by
  intro S T ht proper W φ sp sub need
  have cmp := Paths.compact_test full h.nonneg ht φ
  by_cases hn : Needs x φ (Prices.Compact.prices p B) T
  · let q : Request x φ p B S T :=
      ⟨L,full,nd,c,π,h,hx,ht,proper,sp.nonneg,sp.le,sp.input_le_exit sub⟩
    obtain ⟨a,hs,_⟩ := choose_spec full hf q rfl hn
    refine ⟨_,_,_,?_,a.H.path,.inr ⟨trivial,.inl ⟨a,rfl,rfl,rfl⟩⟩⟩
    rw [picker,ite_eq_left (cmp.mpr hn),hs]
    rfl
  · have sr := sp.reversed hx
    let q : Request (rev x) (rev (x-φ)) p B S T :=
      ⟨L,full,nd,_,_,reverse_system h hx,rev_feasible hx,reverse_block ht,proper,
        sr.nonneg,sr.le,sr.input_le_exit sub⟩
    obtain ⟨a,hs,_⟩ := choose_spec full hr q rfl (need.resolve_left hn)
    obtain ⟨G,hi,hj,eq,_⟩ := reverse_candidate a.H (Prices.Compact.prices p B) S
    refine ⟨_,_,_,?_,G.path,.inr ⟨trivial,.inr ⟨a,congrArg Subtype.val hi,congrArg Subtype.val hj,
      eq⟩⟩⟩
    rw [picker,ite_eq_right (mt cmp.mp hn),hs]
    simp only [Option.map_some,Option.getD_some,← eq,List.tail_cons,hi,hj]

end ATSP.Runtime.Decision
