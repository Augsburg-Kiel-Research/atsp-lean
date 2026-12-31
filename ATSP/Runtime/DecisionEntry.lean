/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Envelope

/-! # Evaluating the gate table from two marginal distributions

The analytical model uses four independent labels. The actual entry
only calls the means at the two lower ports. Using their marginals
avoids traversing the product of all four label spaces.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Certificate.Tour ATSP.Certificate.Tour.Table

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}
    {L : Labels I V s} {R : Labels O V s} {G : Geometry V}
    (M : Model L R G) (x₀ y₀ : V)

def point : ℕ → ℚ := assign 0 0 fun loc => match loc with
  | .centre .u => Profile.mean L.lower fun i => M.value x₀ y₀ (L.loc i)
  | .centre .t => Profile.mean R.lower fun i => M.value x₀ y₀ (R.loc i)
  | _ => ⟨0⟩

theorem point_u :
    profile (point M x₀ y₀) u = profile ((M.names x₀ y₀).point 0 0) u := by
  rw [point,assigned,Names.point_profile]
  apply congrArg Profile.mk
  funext n
  exact (M.port_average x₀ y₀ (fun a => (M.value x₀ y₀ a).data n) .u).symm

theorem point_t :
    profile (point M x₀ y₀) t = profile ((M.names x₀ y₀).point 0 0) t := by
  rw [point,assigned,Names.point_profile]
  apply congrArg Profile.mk
  funext n
  exact (M.port_average x₀ y₀ (fun a => (M.value x₀ y₀ a).data n) .t).symm

private theorem cells {p q : ℕ → ℚ} {v : Location} (he : profile p v = profile q v)
    (n : ℕ) (hn : n < 17) : (v.cell n).eval p = (v.cell n).eval q :=
  congrArg (fun w : Profile => w.data ⟨n,hn⟩) he

theorem charge_eq (i j : Profile) (k : Code) :
    xAt (point M x₀ y₀) i j k = xAt ((M.names x₀ y₀).point 0 0) i j k := by
  cases k <;> simp (disch := decide) only [xAt,D1,D2,Vz,Vs,Vw,Expr.eval_add,
    Location.a,Location.b,Location.f,Location.k,Location.d,Location.o,Location.S,
    cells (point_u M x₀ y₀),cells (point_t M x₀ y₀)]

def entry (p : ℚ) (i j x₀ y₀ : V) (r : ArmChoice) (k : Code) :=
  scoreAt s (point M x₀ y₀) (M.value x₀ y₀ i) (M.value x₀ y₀ j) r k p

theorem entry_eq (p : ℚ) (i j x₀ y₀ : V) (r : ArmChoice) (k : Code) :
    entry M p i j x₀ y₀ r k = M.entry p i j x₀ y₀ r k := by
  rw [entry,Model.entry,scoreAt,scoreAt,charge_eq]

end ATSP.Runtime.Decision
