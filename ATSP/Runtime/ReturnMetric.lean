/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnOrder
public import ATSP.Runtime.ReturnTrials
public import ATSP.Runtime.Diameter
public import ATSP.Runtime.PathNormalize
public import ATSP.Path.Returns

/-! # Internal distances and the simple path table

The distances use shortest support walks. The separate table used to
select the middle walks applies interval normalization before scoring
coverage. All three prices are evaluated on the compact LP point.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Prices Prices.Compact

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {vs : List V} {p : Point V} {π : V → ℚ} {c : DirectedMetric V}

def half (p : Point V) (B : Finset V) (i : V) :=
  ∑ A ∈ Sparse.shores p B, if i ∈ A.val then prices p B A / 2 else 0

def covered (p : Point V) (B : Finset V) (i : V) (l : List V) :=
  ∑ A ∈ Sparse.shores p B, prices p B A * hit A.val i l

theorem half_eq (p : Point V) (B : Finset V) : half p B = halfPrice (prices p B) := by
  funext i
  exact Sparse.sum p B (fun A y => if i ∈ A.val then y / 2 else 0) (by simp)

theorem covered_eq (p : Point V) (B : Finset V) : covered p B = coverage (prices p B) := by
  funext i l
  exact Sparse.sum p B (fun A y => y * hit A.val i l) (by simp)

def distance (vs : List V) (x : Amount V) (s t : V) (p : Point V) (v : V)
    (i j : component x v) :=
  Paths.dist vs x (region x v) (Sparse.edge p {s,t}) (i.val,j.val)

theorem distance_eq (full : ∀ i, i ∈ vs) {d : Metrics x}
    (hn : ∀ A, 0 ≤ prices p {s,t} A) (hd : Internal (prices p {s,t}) d) (v : V) :
    distance vs x s t p v = (d v).cost := by
  funext i j
  rw [distance,region_eq,Sparse.edge_eq]
  obtain ⟨⟨m,hm,he⟩,le⟩ := Paths.dist_spec full hn (strong_component x v) i.property j.property
  obtain ⟨l,hl,hc⟩ := hd.leg v i j
  exact le_antisymm ((le l hl).trans_eq hc) ((Route.dist_bound hd hm).trans_eq he)

def metrics (full : ∀ i, i ∈ vs) (x : Amount V) (hn : ∀ A, 0 ≤ prices p {s,t} A) :
    Metrics x :=
  fun v =>
  { cost := distance vs x s t p v
    nonneg := by
      obtain ⟨d,h⟩ := internal_metrics x hn
      rw [distance_eq full hn h]
      exact (d v).nonneg
    diag := by
      obtain ⟨d,h⟩ := internal_metrics x hn
      rw [distance_eq full hn h]
      exact (d v).diag
    triangle := by
      obtain ⟨d,h⟩ := internal_metrics x hn
      rw [distance_eq full hn h]
      exact (d v).triangle }

theorem metrics_spec (full : ∀ i, i ∈ vs) (x : Amount V) (hn : ∀ A, 0 ≤ prices p {s,t} A) :
    Internal (prices p {s,t}) (metrics full x hn) := by
  obtain ⟨d,h⟩ := internal_metrics x hn
  have eq : metrics full x hn = d := by
    funext v
    have hc : (metrics full x hn v).cost = (d v).cost := distance_eq full hn h v
    generalize metrics full x hn v = a, d v = b at hc ⊢
    cases a; cases b; cases hc; rfl
  rw [eq]
  exact h

def segment (vs : List V) (x : Amount V) (s t : V) (p : Point V) (v : V)
    (a : component x v × component x v) :=
  PathPack.interval vs x s t p (region x v) a.1.val a.2.val

theorem segment_spec (full : ∀ i, i ∈ vs)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π)
    (v : V) (a : component x v × component x v) :
    let l := segment vs x s t p v a
    Route x (component x v) a.1.val a.2.val l ∧ (a.1.val :: l).Nodup ∧
      l.length < Fintype.card V ∧ ∀ A, 0 < prices p {s,t} A → Once A.val a.1.val l := by
  have hs : Saturated (prices p {s,t}) (component x v) := by
    rintro A ha ⟨i,hi,hi'⟩
    exact shore_inside H ha hi' hi
  simp only [segment,region_eq]
  exact PathPack.interval_spec full H a.1.property
    (strong_component x v _ a.1.property _ a.2.property) hs

def table (full : ∀ i, i ∈ vs)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π) :
    Path.Table x (prices p {s,t}) where
  route v a := ⟨a.1,a.2,segment vs x s t p v a,(segment_spec full H v a).1⟩
  start _ _ := rfl
  stop _ _ := rfl
  simple v a := (segment_spec full H v a).2.1
  once v a := (segment_spec full H v a).2.2.2

variable (T : Path.Table x (prices p {s,t}))

def extreme (full : ∀ i, i ∈ vs) (v : V) : component x v × component x v :=
  let w : component x v := ⟨v,self_component x v⟩
  maximize (L := internal vs x v ×ˢ internal vs x v)
    (fun _ => List.mem_product.mpr ⟨internal_full full _ _ _,internal_full full _ _ _⟩)
    ⟨w,w⟩ (fun a => covered p {s,t} (T.route v a).start.val (T.route v a).path)

theorem extreme_spec (full : ∀ i, i ∈ vs) (v : V) :
    (T.route v (extreme T full v)).covers (prices p {s,t}) = T.diameter v := by
  refine le_antisymm (T.bound v _) ?_
  unfold Path.Table.diameter extreme Middle.covers
  rw [covered_eq]
  exact maximize_spec _ _ (fun a => (T.route v a).covers (prices p {s,t})) (T.maximum v).choose

def diameter (full : ∀ i, i ∈ vs) (v : V) :=
  let m := T.route v (extreme T full v)
  covered p {s,t} m.start.val m.path

theorem diameter_eq (full : ∀ i, i ∈ vs) : diameter T full = T.diameter := by
  funext v
  simp only [diameter,covered_eq]
  exact extreme_spec T full v

end ATSP.Runtime.Return
