/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PathPair
public import ATSP.Runtime.GateTimeKeys
public import ATSP.Runtime.EulerRegions

/-! # Uniform construction of the block labels in the packing instance -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices.Compact Finset

abbrev Key := List ℕ × Bool
abbrev Slot := Option ℕ × Key
abbrev Tags := List (ℕ × Key)

variable {m : ℕ}

def key (b : Block (Fin m)) : Key := (pack (vertex m) b.1,b.2)

theorem key_inj : Function.Injective (key (m := m)) := by
  rintro ⟨s,a⟩ ⟨t,b⟩
  simp [key]

def slot {A : Finset (Block (Fin m))} : Twins.Node A → Slot
  | .inl i => (some i.val,default)
  | .inr j => (none,key j.val)

theorem slot_inj (A : Finset (Block (Fin m))) : Function.Injective (slot (A := A)) := by
  rintro (a|a) (b|b) <;> simp [slot,key_inj.eq_iff,Fin.val_inj]

def containing (s t : Fin m) (p : Point (Fin m)) (i : Fin m) :=
  (Reach.active p {s,t}).filter fun U => i ∈ U

theorem containing_spec (s t : Fin m) (p : Point (Fin m)) (i : Fin m) :
    PathPack.block s t p i = insert i ((containing s t p i).biUnion id) ∧
      (0 < (PathPack.active s t p i).card ↔ 0 < (containing s t p i).card) := by
  have he (U) : U ∈ containing s t p i ↔ ∃ R ∈ PathPack.active s t p i, R.val = U := by
    rw [containing,mem_filter,(Reach.active_spec _ _).2]
    constructor
    · rintro ⟨⟨R,rfl,hp⟩,hi⟩
      exact ⟨R,PathPack.mem_active.mpr ⟨hp,hi⟩,rfl⟩
    · rintro ⟨R,hr,rfl⟩
      obtain ⟨hp,hi⟩ := PathPack.mem_active.mp hr
      exact ⟨⟨R,rfl,hp⟩,hi⟩
  constructor
  · ext j
    simp only [PathPack.block,mem_insert,mem_biUnion,he,id_eq]
    exact or_congr_right
      ⟨fun ⟨R,hr,hj⟩ => ⟨_,⟨R,hr,rfl⟩,hj⟩,fun ⟨_,⟨R,hr,rfl⟩,hj⟩ => ⟨R,hr,hj⟩⟩
  · rw [card_pos,card_pos]
    exact ⟨fun ⟨R,hr⟩ => ⟨_,(he _).mpr ⟨R,hr,rfl⟩⟩,
      fun ⟨_,hu⟩ => by obtain ⟨R,hr,_⟩ := (he _).mp hu; exact ⟨R,hr⟩⟩

abbrev copies (m : ℕ) := GateTape.items (Fin m × Bool)

def tags (s t : Fin m) (p : Point (Fin m)) : Tags :=
  (copies m).map fun q => (q.1.val,key (PathPack.tag s t p q.1 q.2))

theorem tags_iff {s t : Fin m} {p : Point (Fin m)} {v : ℕ × Key} :
    v ∈ tags s t p ↔ ∃ i b, (i.val,key (PathPack.tag s t p i b)) = v := by
  rw [tags,List.mem_map]
  exact ⟨fun ⟨q,_,h⟩ => ⟨q.1,q.2,h⟩,
    fun ⟨i,b,h⟩ => ⟨(i,b),(inferInstance : Order (Fin m × Bool)).full _,h⟩⟩

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t i : ∀ x, Fin (n x)} {p : ∀ x, Point (Fin (n x))} {b : Ω → Bool}

theorem terminals_time (hs : Runs e (fun x => (s x).val))
    (ht : Runs e (fun x => (t x).val)) :
    HasVertices e (fun x => {s x,t x}) := by
  have first : HasVertices e (fun x => insert (t x) ∅) :=
    HasSet.empty.insert (i := t) ht
  simpa only [insert_empty_eq] using first.insert (i := s) hs

theorem tag_time (hp : HasHeights e p) (hs : Runs e (fun x => (s x).val))
    (ht : Runs e (fun x => (t x).val)) (hi : Runs e (fun x => (i x).val)) (hb : Runs e b) :
    Runs e (fun x => key (PathPack.tag (s x) (t x) (p x) (i x) (b x))) := by
  let a := fun x => Reach.active (p x) {s x,t x}
  have ha := Reach.active_time hp (terminals_time hs ht)
  have f : Reach.HasFamily e (fun x => containing (s x) (t x) (p x) (i x)) := by
    refine ha.filter (fun x U => i x ∈ U) ?_
    have h : HasVertices (setRead a e (fun x => pack (vertex (n x)))) (fun q => q.item) :=
      HasSet.item
    exact h.mem (i := fun u => i u.w) hi.capture
  have h : HasVertices e (fun x => PathPack.block (s x) (t x) (p x) (i x)) := by
    simp only [(containing_spec _ _ _ _).1]
    exact HasSet.insert (i := i) (f.biUnion (fun _ => id) HasSet.item) hi
  refine Runs.pair h ?_
  apply (((hi.equal hs).disj ((hi.equal ht).disj ((Runs.const 0).ltN f.card))).branch
    (.const true) hb).congr
  intro x
  simp only [PathPack.tag,Fin.val_inj,(containing_spec _ _ _ _).2]

theorem tags_time (hp : HasHeights e p) (hs : Runs e (fun x => (s x).val))
    (ht : Runs e (fun x => (t x).val)) :
    Runs e (fun x => tags (s x) (t x) (p x)) := by
  let L := fun x => copies (n x)
  let a := fun x (q : Fin (n x) × Bool) => (q.1.val,q.2)
  have h : Scan e L a := GateTape.product (GateTape.verts hp.fst) GateTape.bools
  have u := Runs.item L e a
  exact h.map (fun x q => (q.1.val,key (PathPack.tag (s x) (t x) (p x) q.1 q.2)))
    (u.fst.pair (tag_time (e := read L e a) (p := fun v => p v.w)
      (s := fun v => s v.w) (t := fun v => t v.w) (i := fun v => v.item.1)
      hp.capture hs.capture ht.capture u.fst u.snd))

@[instance_reducible] def labels (s t : Fin m) (p : Point (Fin m)) :=
  PathPack.order s t p (finOrder m)

theorem labels_time (h : Runs e (fun x => tags (s x) (t x) (p x))) :
    Scan e (fun x => (labels (s x) (t x) (p x)).items) (fun _ i => key i.val) := by
  apply (h.select (fun _ q => q.2) Runs.slot.snd).dedup.congr
  intro x
  let f (z : Fin (n x) × Bool) : PathPack.vertices (s x) (t x) (p x) :=
    ⟨PathPack.tag (s x) (t x) (p x) z.1 z.2,PathPack.tag_mem _ _ _ _ _⟩
  let k := fun i : PathPack.vertices (s x) (t x) (p x) => key i.val
  have inj : Function.Injective k := key_inj.comp Subtype.val_injective
  change _ = (((copies (n x)).map f).dedup.map k)
  rw [← List.dedup_map_of_injective inj, List.map_map,tags,List.map_map]
  rfl

theorem augmented_time (h : Runs e (fun x => tags (s x) (t x) (p x))) :
    Scan e (fun x => (Twins.augmented (labels (s x) (t x) (p x))).items) (fun _ => slot) := by
  apply ((Runs.const (e := e) ((List.finRange 2).map
    (fun i => (some i.val,(default : Key))))).append
    ((labels_time h).map (fun _ j => ((none : Option ℕ),key j.val))
      ((Runs.const none).pair (Runs.item _ _ _)))).congr
  intro x
  change _ = (((List.finRange 2).map Sum.inl ++
    (labels (s x) (t x) (p x)).items.map Sum.inr).map slot)
  rw [List.map_append,List.map_map,List.map_map]
  rfl

end ATSP.Runtime.ReturnTime
