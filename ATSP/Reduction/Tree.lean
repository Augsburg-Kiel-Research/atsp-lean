/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Table
import Mathlib.Tactic.Linarith

/-!
# Dynamic programming over a bounded family of profiles

The input contains the known path's state space and the tour algorithm.
The comparison path and its decomposition occur only in the proof.
-/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} [DecidableEq V]

def leaves (solve : Finset V → V → List V) (states : List (State V)) :=
  states.map (fun k => Entry.mk k.1 (repair solve k.1 k.2))

def graft (a b : Entry V) :=
  (splices a.walks b.walks).map (fun ws => Entry.mk (a.group ∪ b.group) ws)

def layer (old : List (Entry V)) := old.flatMap (fun a => old.flatMap (graft a))

def table (c : DirectedMetric V) (solve : Finset V → V → List V)
    (states : List (State V)) : ℕ → List (Entry V)
  | 0 => prune c states (leaves solve states)
  | n+1 =>
    let old := table c solve states n
    prune c states (leaves solve states ++ layer old)

inductive Decomp (c : DirectedMetric V) (states : List (State V)) :
    Finset V → List (Piece V) → ℚ → Prop where
  | leaf {U ps d} (allowed : (U,ports ps) ∈ states)
      (within : Within U ps) (covers : Covers U ps) (hd : RangeBound c U d) :
      Decomp c states U ps (ps.length*d)
  | fork {U A B ps xs ys u v} (allowed : (U,ports ps) ∈ states)
      (union_eq : A ∪ B = U) (ltA : A.card < U.card) (ltB : B.card < U.card)
      (split : Split ps xs ys)
      (left : Decomp c states A xs u) (right : Decomp c states B ys v) :
      Decomp c states U ps (u+v)

variable {c : DirectedMetric V} {solve : Finset V → V → List V} {states : List (State V)}
    {U : Finset V} {ps : List (Piece V)} {α w : ℚ} {n : ℕ}

theorem table_fits {e : Entry V} (h : e ∈ table c solve states n) :
    e.key ∈ states ∧ Covers e.group e.walks := by
  cases n <;> rw [table] at h <;> exact prune_fits h

theorem table_length : (table c solve states n).length ≤ states.length := by
  cases n <;> rw [table] <;> exact prune_length

theorem leaf_le (ho : TourOracle c α solve) (hk : (U,ports ps) ∈ states)
    (hw : Within U ps) (hc : Covers U ps) :
    ∃ f ∈ table c solve states n, f.key = (U,ports ps) ∧
      bill c f.walks ≤ bill c (repair solve U (ports ps)) := by
  let e := Entry.mk U (repair solve U (ports ps))
  have he : e ∈ leaves solve states :=
    List.mem_map.mpr ⟨_,hk,rfl⟩
  have hf : e.Fits (U,ports ps) := by
    refine ⟨Prod.ext rfl (repair_ports _),?_⟩
    change Covers U (repair solve U (ports ps))
    cases ps with
    | nil => exact hc
    | cons p ps => exact repair_covers (e := p.ends) ho hw.start _
  cases n with
  | zero => rw [table]; exact prune_le (c := c) (es := leaves solve states) (e := e) hk he hf
  | succ n => rw [table]; exact prune_le (c := c) (es := leaves solve states ++ layer (table c solve states n)) (e := e) hk (List.mem_append_left _ he) hf

theorem table_bound (ho : TourOracle c α solve) (ha : 1 ≤ α)
    (tree : Decomp c states U ps w) (hn : U.card ≤ n) :
    ∃ f ∈ table c solve states n, f.key = (U,ports ps) ∧
      bill c f.walks ≤ α*bill c ps + (α+1)*w := by
  induction tree generalizing n with
  | leaf hk hw hc hd =>
    obtain ⟨e,he,hk,hl⟩ := leaf_le (n := n) ho hk hw hc
    refine ⟨e,he,hk,hl.trans ?_⟩
    rw [← mul_assoc]
    exact repair_bound ho (le_trans zero_le_one ha) hd hw hc
  | @fork U A B ps xs ys u v hk hu hA hB split left right ihA ihB =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,ma,ka,la⟩ := ihA (n := n) (by omega)
      obtain ⟨b,mb,kb,lb⟩ := ihB (n := n) (by omega)
      obtain ⟨ga,pa⟩ : a.group = A ∧ ports a.walks = ports xs := Prod.mk.inj ka
      obtain ⟨gb,pb⟩ : b.group = B ∧ ports b.walks = ports ys := Prod.mk.inj kb
      obtain ⟨zs,hz,hp,hl⟩ := split.substitute c pa pb
      let g := Entry.mk (a.group ∪ b.group) zs
      have hm : g ∈ layer (table c solve states n) :=
        List.mem_flatMap.mpr ⟨_,ma,List.mem_flatMap.mpr ⟨_,mb,List.mem_map.mpr ⟨_,hz,rfl⟩⟩⟩
      have hf : g.Fits (U,ports ps) :=
        ⟨Prod.ext (by change a.group ∪ b.group = U; rw [ga,gb,hu]) hp,
          (mem_splices.mp hz).covers (table_fits ma).2 (table_fits mb).2⟩
      obtain ⟨e,he,ke,le⟩ := prune_le (c := c) hk
        (List.mem_append_right (leaves solve states) hm) hf
      rw [table]
      refine ⟨e,he,ke,le.trans ?_⟩
      change bill c zs ≤ _
      linarith only [la,lb,hl,mul_le_mul_of_nonneg_left (split.bill_le c) (sub_nonneg.mpr ha)]

end ATSP.Reduction
