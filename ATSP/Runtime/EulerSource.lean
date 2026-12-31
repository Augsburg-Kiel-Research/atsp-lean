/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSelector
public import ATSP.Runtime.DecisionPicker

/-! # The uniform interface for candidate generators -/

@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact Process.Journal
variable {Ω : Type} {R : Type} [ATSP.Machine.Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ u, List (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {B : ∀ u, Finset (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {r : ∀ u, Fin (n u)} {F G : ∀ u, Source (Fin (n u))}

def SourceTime (e : Ω → R) {n : Ω → ℕ} (F : ∀ u, Source (Fin (n u))) : Prop :=
  ∀ {Γ D : Type} [ATSP.Machine.Code D] {z : Γ → D} (f : Γ → Ω)
    {U V : ∀ t, Finset (Fin (n (f t)))} {q : ∀ t, Amount (Fin (n (f t)))},
    Runs z (fun t => e (f t)) → HasVertices z U → HasVertices z V → HasGraph z q →
      Scan z (fun t => F (f t) (U t) (V t) (q t)) (fun _ => describe)

end ATSP.Runtime.Decision
