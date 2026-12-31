/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTicketArms
public import ATSP.Runtime.ReturnTimeTicketLinks

/-! # The entire ordered table of labeled return arcs -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact


theorem either_time {Ω : Type} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {I J : Ω → Type} {l : ∀ t, List (I t)} {r : ∀ t, List (J t)}
    {f : ∀ t, (I t ⊕ J t) → A}
    (h : Scan e l (fun t i => f t (.inl i))) (g : Scan e r (fun t j => f t (.inr j))) :
    Scan e (fun t => Return.either (l t) (r t)) f := by
  apply (Runs.append h g).congr
  intro t
  simp only [Return.either,List.map_append,List.map_map,Function.comp_def]

namespace Available
variable {Ω : Type} {R A : Type} [Code R] [Code A] {e : Ω → R} {z : Ω → Packet A}

theorem crossings (h : Available e z) : Scan e (fun t => (z t).crossings) (fun _ => crossCode) :=
  crossings_time (feas := fun t => (z t).feas) h.core h.roots

theorem ends (h : Available e z) : Scan e (fun t => (z t).ends) (fun t => (z t).endCode) :=
  product_time (members_time h.core.graph.fst h.roots)
    (Runs.const _ : Scan e (fun _ => [false,true]) (fun _ i => i))

theorem info (h : Available e z) : Scan e (fun t => (z t).tickets) (fun t => (z t).info) := by
  let L := fun t => (z t).crossings
  let M := fun t => (z t).members
  let N := fun t => (z t).couplings
  have ha := Runs.item L e (fun _ => crossCode)
  have hc : Available (read L e (fun _ => crossCode)) (fun q => z q.w) :=
    h.base Cursor.w (Runs.input _).fst
  have hd := h.crossings.mapTo (J := fun t => Option (z t).X) (fun _ => some)
    (fun t i => (z t).info (.inl i)) (hc.direct_record (a := fun q => q.item) ha)
  have he := h.crossings.map (fun t i => (z t).info (.inr (.inl i)))
    (hc.entry_record (a := fun q => q.item) ha)
  have hf := h.crossings.map (fun t i => (z t).info (.inr (.inr (.inl i))))
    (hc.exit_record (a := fun q => q.item) ha)
  have hm := (members_time h.core.graph.fst h.roots).map
    (fun t v => (z t).info (.inr (.inr (.inr (.inl v)))))
    (middle_record (Ω := Cursor M) (z := fun q => z q.w) (v := fun q => q.item)
      (h.base Cursor.w (Runs.input _).fst) (Runs.item _ _ _))
  have hk := (couplings_time (feas := fun t => (z t).feas) h.core h.roots
    (fun t => (z t).rep)).map (fun t a => (z t).info (.inr (.inr (.inr (.inr a)))))
      (coupling_record (Ω := Cursor N) (z := fun q => z q.w) (a := fun q => q.item)
        (h.base Cursor.w (Runs.input _).fst) (Runs.item _ _ _))
  apply (Runs.append (h.first_record.cons hd) (Runs.append he (Runs.append hf
    (Runs.append hm hk)))).congr
  intro t
  simp only [Packet.tickets,Return.tickets,Return.either,List.map_append,List.map_map,
    Function.comp_def,List.map_cons]

theorem closing (h : Available e z) :
    Runs e (fun t => ticketCode (C := (z t).C) (.inl (Return.close (z t).crossings))) :=
  closing_time (feas := fun t => (z t).feas) h.core h.roots (fun t => (z t).rep)

end Available

end ATSP.Runtime.ReturnTime
