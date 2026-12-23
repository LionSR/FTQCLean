/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Finset.Option

/-!
# Horn-SAT: least models and forward chaining

A **Horn clause** has at most one positive literal; we write it as `body → head` with
`head : Option V` (`none` for a goal clause `¬ body`). An assignment `a` satisfies it if `a` makes
the head true whenever it makes the whole body true.

* `HornSat.least`: the intersection of all sets closed under the rules is closed — the **least
  model** (Horn formulas are closed under intersection of models).
* `HornSat.fc`: forward chaining, `M ↦ M ∪ {head | body ⊆ M}` iterated from `∅`;
  `HornSat.fc_card_eq_least`: after `|V|` rounds it reaches exactly the least model.
* `HornSat.satisfiable_iff`: a Horn formula is satisfiable iff no goal clause has its body
  inside the forward-chaining closure — the linear-time decision procedure for Horn-SAT.

## References

* W. F. Dowling, J. H. Gallier, *Linear-time algorithms for testing the satisfiability of
  propositional Horn formulae*, J. Logic Programming 1 (1984).
-/

namespace HornSat

open Finset

variable {V : Type*} [DecidableEq V]

/-- A Horn clause `body → head`. -/
structure Clause (V : Type*) where
  body : Finset V
  head : Option V

/-- `M` is closed under the rules of `F`. -/
def Closed (F : Finset (Clause V)) (M : Set V) : Prop :=
  ∀ c ∈ F, (↑c.body : Set V) ⊆ M → ∀ h, c.head = some h → h ∈ M

/-- The least closed set. -/
def least (F : Finset (Clause V)) : Set V := ⋂₀ {M | Closed F M}

omit [DecidableEq V] in
lemma least_closed (F : Finset (Clause V)) : Closed F (least F) := by
  intro c hc hb h hh
  exact Set.mem_sInter.mpr fun M hM => hM c hc (hb.trans (Set.sInter_subset_of_mem hM)) h hh

/-- One round of forward chaining. -/
def step (F : Finset (Clause V)) (M : Finset V) : Finset V :=
  M ∪ (F.filter fun c => c.body ⊆ M).biUnion fun c => c.head.toFinset

/-- `n` rounds of forward chaining from `∅`. -/
def fc (F : Finset (Clause V)) (n : ℕ) : Finset V := (step F)^[n] ∅

lemma fc_succ (F : Finset (Clause V)) (n : ℕ) : fc F (n + 1) = step F (fc F n) :=
  Function.iterate_succ_apply' _ _ _

lemma fc_mono (F : Finset (Clause V)) (n : ℕ) : fc F n ⊆ fc F (n + 1) := by
  rw [fc_succ]; exact subset_union_left

/-- Forward chaining stays inside the least model. -/
lemma fc_subset_least (F : Finset (Clause V)) (n : ℕ) : (↑(fc F n) : Set V) ⊆ least F := by
  induction n with
  | zero => simp [fc]
  | succ n ih =>
    rw [fc_succ]
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact ih h
    · obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp h
      obtain ⟨hcF, hb⟩ := mem_filter.mp hc
      exact least_closed F c hcF ((coe_subset.mpr hb).trans ih) v (Option.mem_toFinset.mp hvc)

/-- A fixed point of forward chaining is closed, hence contains the least model. -/
lemma least_subset_of_fixed (F : Finset (Clause V)) {M : Finset V} (hM : step F M = M) :
    least F ⊆ ↑M := by
  refine Set.sInter_subset_of_mem fun c hc hb h hh => ?_
  rw [← hM]
  refine mem_union_right _ (mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨hc, coe_subset.mp hb⟩, ?_⟩)
  exact Option.mem_toFinset.mpr hh

/-- Forward chaining stabilises within `|V|` rounds. -/
lemma fc_fixed [Fintype V] (F : Finset (Clause V)) :
    step F (fc F (Fintype.card V)) = fc F (Fintype.card V) := by
  by_contra hne
  -- otherwise the chain grows strictly at every round up to `|V|`
  have hgrow : ∀ n ≤ Fintype.card V, n ≤ (fc F n).card := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt : fc F n ⊂ fc F (n + 1) := by
        refine ⟨fc_mono F n, fun hsub => ?_⟩
        have heq : fc F (n + 1) = fc F n := subset_antisymm hsub (fc_mono F n)
        -- once stationary, stationary forever
        have hstat : ∀ k, fc F (n + k) = fc F n := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk => rw [← add_assoc, fc_succ, ihk, ← fc_succ, heq]
        apply hne
        rw [← fc_succ, show Fintype.card V + 1 = n + (Fintype.card V + 1 - n) by omega, hstat,
          show Fintype.card V = n + (Fintype.card V - n) by omega, hstat]
      exact (ih (by omega)).trans_lt (card_lt_card hlt)
  -- one more strict step would exceed `|V|`
  have hlt : fc F (Fintype.card V) ⊂ step F (fc F (Fintype.card V)) :=
    ⟨subset_union_left, fun hsub => hne (subset_antisymm hsub subset_union_left)⟩
  have := (hgrow _ le_rfl).trans_lt (card_lt_card hlt)
  have := card_le_univ (step F (fc F (Fintype.card V)))
  omega

/-- **Forward chaining computes the least model** in `|V|` rounds. -/
theorem fc_card_eq_least [Fintype V] (F : Finset (Clause V)) :
    (↑(fc F (Fintype.card V)) : Set V) = least F :=
  Set.Subset.antisymm (fc_subset_least F _) (least_subset_of_fixed F (fc_fixed F))

/-- An assignment satisfies a Horn formula. -/
def SatF (a : V → Bool) (F : Finset (Clause V)) : Prop :=
  ∀ c ∈ F, (∀ v ∈ c.body, a v = true) → ∃ h, c.head = some h ∧ a h = true

/-- **Horn-SAT is decided by forward chaining.** -/
theorem satisfiable_iff [Fintype V] (F : Finset (Clause V)) :
    (∃ a, SatF a F) ↔ ∀ c ∈ F, c.head = none → ¬ c.body ⊆ fc F (Fintype.card V) := by
  have hleast := fc_card_eq_least F
  constructor
  · rintro ⟨a, ha⟩ c hc hnone hb
    -- the true variables of a model form a closed set
    have hcl : Closed F {v | a v = true} := by
      intro c' hc' hb' h hh
      obtain ⟨h', hh', ha'⟩ := ha c' hc' fun v hv => hb' hv
      rw [hh] at hh'
      cases hh'
      exact ha'
    have hsub : (↑(fc F (Fintype.card V)) : Set V) ⊆ {v | a v = true} :=
      hleast ▸ Set.sInter_subset_of_mem hcl
    obtain ⟨h, hh, -⟩ := ha c hc fun v hv => hsub (hb hv)
    rw [hnone] at hh
    cases hh
  · intro hgoal
    classical
    refine ⟨fun v => decide (v ∈ fc F (Fintype.card V)), fun c hc hb => ?_⟩
    have hb' : c.body ⊆ fc F (Fintype.card V) := fun v hv => by simpa using hb v hv
    cases hhead : c.head with
    | none => exact absurd hb' (hgoal c hc hhead)
    | some h =>
      refine ⟨h, rfl, ?_⟩
      have hcl := least_closed F c hc (hleast ▸ coe_subset.mpr hb') h hhead
      rw [← hleast] at hcl
      simpa using hcl

end HornSat
