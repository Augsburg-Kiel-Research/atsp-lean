/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Block
public import ATSP.Runtime.DecisionEntry
public import ATSP.Local.Choices

/-! # Executable search for the special walk at a deletion node

The caller supplies the candidate list and the local geometric and
port data. The search enumerates the two reference vertices and both
gate codes. The score uses only the explicit active shores of the
compact price table. List order determines the first successful trial.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Local ATSP.Prices Deletion ATSP.Certificate.Tour
open ATSP.Certificate.Tour.Table (ArmChoice Code)

variable {V : Type*} [DecidableEq V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {A : Finset (Finset V)} {L : ℚ} {s : Scales.Row}

def relevant (A : Finset (Finset V)) (S T : Finset V) :=
  A.filter fun R => Disjoint R S ∧ R ⊆ T

theorem relevant_count (A : Finset (Finset V)) (S T : Finset V) :
    (relevant A S T).card ≤ A.card :=
  card_le_card (filter_subset _ _)

/-- The only indexing set used by the walk evaluator is a subfamily
of the explicit input, even though the abstract prices index all shores. -/
def value (A : Finset (Finset V)) (Y : Shore B → ℚ) (S : Finset V) (L : ℚ)
    (H : Candidate x T) : ℚ :=
  H.value (A := relevant A S T) (fun R => rawPrice Y S R.val / L)

variable [Fintype V]

theorem relevant_eq (ha : Reach.Active A Y) (S T : Finset V) :
    relevant A S T = Local.prices Y S T := by
  ext R
  rw [relevant,mem_filter,ha,Local.prices,mem_image]
  constructor
  · rintro ⟨⟨U,rfl,hp⟩,hd,hsub⟩
    exact ⟨U,mem_filter.mpr ⟨mem_univ _,residual_pos.mpr ⟨hp,hd⟩,hsub⟩,rfl⟩
  · rintro ⟨U,hu,rfl⟩
    obtain ⟨hp,hsub⟩ := (mem_filter.mp hu).2
    exact ⟨⟨U,rfl,(residual_pos.mp hp).1⟩,(residual_pos.mp hp).2,hsub⟩

theorem value_eq (ha : Reach.Active A Y) (S : Finset V) (L : ℚ)
    (H : Candidate x T) :
    value A Y S L H = H.value (localPrice Y S T L) := by
  unfold value
  rw [relevant_eq ha]
  rfl

structure Trial (x : Amount V) (T : Finset V) where
  H : Candidate x T
  x₀ : T
  y₀ : T
  r : ArmChoice
  k : Code

def arms : List ArmChoice := [.P,.S,.Z]
def codes : List Code := [.P,.Q,.v,.w,.r,.s,.h,.b,.m,.a,.c]

theorem arms_full (r : ArmChoice) : r ∈ arms := by cases r <;> simp [arms]
theorem codes_full (k : Code) : k ∈ codes := by cases k <;> simp [codes]

def trials (C : List (Candidate x T)) (vs : List T) : List (Trial x T) :=
  (C ×ˢ (vs ×ˢ (vs ×ˢ (arms ×ˢ codes)))).map fun a =>
    ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩

def count (c m : ℕ) := c * (m * (m * (3*11)))

omit [Fintype V] [DecidableEq V] in
theorem trials_count (C : List (Candidate x T)) (vs : List T) :
    (trials C vs).length = count C.length vs.length := by
  simp only [trials,List.length_map,List.length_product]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem trials_mem {C : List (Candidate x T)} {vs : List T} {a : Trial x T} :
    a ∈ trials C vs ↔ a.H ∈ C ∧ a.x₀ ∈ vs ∧ a.y₀ ∈ vs := by
  rw [trials,List.mem_map]
  constructor
  · rintro ⟨⟨H,i,j,r,k⟩,h,rfl⟩
    simp only [List.mem_product] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · rintro ⟨h,i,j⟩
    refine ⟨(a.H,a.x₀,a.y₀,a.r,a.k),?_,rfl⟩
    simp only [List.mem_product]
    exact ⟨h,i,j,arms_full _,codes_full _⟩

def limit (n m : ℕ) := count (budget n m) m

omit [DecidableEq V] in
theorem trials_bound {C : List (Candidate x T)} {vs : List T}
    (hc : C.length ≤ budget (Fintype.card V) T.card) (hv : vs.Nodup) :
    (trials C vs).length ≤ limit (Fintype.card V) T.card := by
  have hh := hv.length_le_card
  rw [Fintype.card_coe] at hh
  rw [trials_count]
  exact Nat.mul_le_mul hc (Nat.mul_le_mul hh (Nat.mul_le_mul_right _ hh))

variable (m : GenericData x φ Y S T L s)

def test (A : Finset (Finset V)) (a : Trial x T) : Bool :=
  let p := load s (incoming φ T) (outgoing φ T)
  decide (2+p+1/100000000 - entry m.model p a.H.start a.H.stop a.x₀ a.y₀ a.r a.k ≤
    value A Y S L a.H)

theorem test_iff (ha : Reach.Active A Y) (a : Trial x T) :
    test m A a = true ↔ m.succeeds a.H a.x₀ a.y₀ a.r a.k := by
  simp only [test,decide_eq_true_eq,value_eq ha,entry_eq]
  rfl

def search (A : Finset (Finset V)) (C : List (Candidate x T)) (vs : List T) :=
  (trials C vs).find? (test m A)

variable {C : List (Candidate x T)} {vs : List T} {a : Trial x T}

theorem sound (ha : Reach.Active A Y) (he : search m A C vs = some a) :
    a.H ∈ C ∧ a.x₀ ∈ vs ∧ a.y₀ ∈ vs ∧ m.succeeds a.H a.x₀ a.y₀ a.r a.k := by
  obtain ⟨h,i,j⟩ := trials_mem.mp (List.mem_of_find?_eq_some he)
  exact ⟨h,i,j,(test_iff m ha a).mp (List.find?_some he)⟩

theorem none_iff (ha : Reach.Active A Y) (hv : ∀ i, i ∈ vs) :
    search m A C vs = none ↔
      ∀ H ∈ C, ∀ i j r k, ¬m.succeeds H i j r k := by
  rw [search,List.find?_eq_none]
  constructor
  · intro hn H hH i j r k ok
    let a : Trial x T := ⟨H,i,j,r,k⟩
    exact hn a (trials_mem.mpr ⟨hH,hv _,hv _⟩) ((test_iff m ha a).mpr ok)
  · intro hn a h help
    exact hn _ (trials_mem.mp h).1 _ _ _ _ ((test_iff m ha a).mp help)

theorem complete (ha : Reach.Active A Y) (hv : ∀ i, i ∈ vs)
    (ok : ∃ H ∈ C, ∃ i j r k, m.succeeds H i j r k) :
    ∃ a, search m A C vs = some a ∧ a.H ∈ C ∧ m.succeeds a.H a.x₀ a.y₀ a.r a.k := by
  cases he : search m A C vs with
  | none =>
    obtain ⟨H,hh,i,j,r,k,hs⟩ := ok
    exact False.elim ((none_iff m ha hv).mp he H hh i j r k hs)
  | some a =>
    have h := sound m ha he
    exact ⟨a,rfl,h.1,h.2.2.2⟩

/-- All earlier trials in list order failed. The prefix length plus
one is the exact number tested by the successful search. -/
theorem first (ha : Reach.Active A Y) (he : search m A C vs = some a) :
    ∃ before after, trials C vs = before ++ a :: after ∧
      (∀ w ∈ before, ¬m.succeeds w.H w.x₀ w.y₀ w.r w.k) ∧
      before.length + 1 ≤ count C.length vs.length := by
  obtain ⟨_,before,after,hs,hb⟩ := List.find?_eq_some_iff_append.mp he
  refine ⟨before,after,hs,fun w hw ok => ?_,?_⟩
  · have hh := hb w hw
    rw [(test_iff m ha w).mpr ok] at hh
    contradiction
  · rw [← trials_count C vs,hs,List.length_append,List.length_cons]
    omega

/-- The nonconstructive candidate bound applies to an actual list
on which the executable search succeeds. It makes no claim that an
arbitrary list contains an eligible walk. -/
theorem exists_list (d : Data x φ Y S T L s) (hex : Table.Excluded s)
    (ha : Reach.Active A Y) (hv : ∀ i, i ∈ vs) (hn : vs.Nodup) :
    ∃ C : List (Candidate x T), C.length ≤ budget (Fintype.card V) T.card ∧
      (trials C vs).length ≤ limit (Fintype.card V) T.card ∧
      ∃ a, search d.toGenericData A C vs = some a ∧
        a.H ∈ C ∧ d.succeeds a.H a.x₀ a.y₀ a.r a.k := by
  obtain ⟨D,hD,H,hH,i,j,r,k,ok⟩ := d.choose hex
  have hc : D.toList.length ≤ budget (Fintype.card V) T.card := by
    rwa [length_toList]
  exact ⟨D.toList,hc,trials_bound hc hn,complete _ ha hv
    ⟨H,mem_toList.mpr hH,i,j,r,k,ok⟩⟩

end ATSP.Runtime.Decision
