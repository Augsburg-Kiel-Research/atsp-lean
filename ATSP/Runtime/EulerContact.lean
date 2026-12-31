/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Placement

/-!
# Gate endpoints from labelled incidence records

An ordinary incidence needs no gate name. A gate incidence carries its
name, the rational flow and the physical vertex at that end of the wire.
Scan both sides in the wire order, preserving the supplied default vertex
for an unused side.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack
open Placement

abbrev WireEnd (J A : Type*) := Option J × ℚ × A

variable {V U E G A J : Type*}

def atGate (key : G ↪ J) : U ⊕ G → Option J
  | .inl _ => none
  | .inr g => some (key g)

def incidence (name : V ↪ A) (key : G ↪ J) (d : E → U ⊕ G) (x : E → ℚ)
    (w : E → V) (es : List E) : List (WireEnd J A) :=
  es.map fun i => (atGate key (d i),x i,name (w i))

variable [DecidableEq J]

def endpoint (r : A) (g : J) (l : List (WireEnd J A)) : A :=
  ((l.filter fun v => decide (v.1 = some g ∧ v.2.1 ≠ 0)).map (fun v => v.2.2)).headD r

def contacts (r : A) (ks : List J) (ins outs : List (WireEnd J A)) :=
  ks.map fun g => (g,endpoint r g ins,endpoint r g outs)

variable [DecidableEq U] [DecidableEq G]

theorem endpoint_eq (name : V ↪ A) (key : G ↪ J) (d : E → U ⊕ G) (x : E → ℚ)
    (w : E → V) (r : V) (es : List E) (g : G) :
    endpoint (name r) (key g) (incidence name key d x w es) =
      name (locate d x w r es g) := by
  induction es with
  | nil => rfl
  | cons i l ih =>
    unfold endpoint incidence locate at ih ⊢
    rw [scan,List.map_cons,List.filter_cons]
    have eq : atGate key (d i) = some (key g) ↔ d i = .inr g := by
      cases d i <;> simp [atGate,key.injective.eq_iff]
    by_cases h : d i = .inr g ∧ x i ≠ 0
    · simp [h.1,h.2,atGate]
    · simp only [decide_eq_true_eq,eq,h,ite_false]
      exact ih

theorem contacts_eq (name : V ↪ A) (key : G ↪ J) (di do' : E → U ⊕ G) (x : E → ℚ)
    (wi wo : E → V) (r : V) (es : List E) (ks : List G) :
    contacts (name r) (ks.map key) (incidence name key di x wi es)
      (incidence name key do' x wo es) =
    ks.map fun g => (key g,name (locate di x wi r es g),name (locate do' x wo r es g)) := by
  simp only [contacts,List.map_map,Function.comp_def,endpoint_eq]

end ATSP.Runtime.EulerStack
