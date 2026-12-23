/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Familywise error control: closed testing and Holm's procedure

A finite probability space `Ω` (weights `w ≥ 0`) carries `m` hypotheses; `T` is the (unknown)
set of true null hypotheses. A procedure *makes a false rejection* if it rejects some `i ∈ T`;
its **familywise error rate** (FWER) is the probability of that event.

* `ClosedTesting.fwer_le` (**the closed testing principle**, Marcus–Peritz–Gabriel): given a
  *local* level-`α` test `φ_S` of each intersection hypothesis `H_S = ⋂_{i ∈ S} H_i`, reject
  `H_i` iff `φ_S` rejects for every `S ∋ i`. This controls the FWER at level `α`, with no
  assumption on the dependence between the tests.
* `ClosedTesting.holm` (**Holm's step-down procedure**): closed testing with the Bonferroni
  local tests `min_{j ∈ S} p_j ≤ α/|S|`; for valid p-values (`P(p_j ≤ u) ≤ u` under the null)
  it controls the FWER at `α` (`ClosedTesting.holm_fwer_le`), and it rejects everything the
  Bonferroni procedure `pᵢ ≤ α/m` rejects (`ClosedTesting.bonferroni_le_holm`).

## References

* S. Holm, *A simple sequentially rejective multiple test procedure*, Scand. J. Statist. 6
  (1979), 65–70.
* R. Marcus, E. Peritz, K. R. Gabriel, *On closed testing procedures with special reference to
  ordered analysis of variance*, Biometrika 63 (1976), 655–660.
-/

open Finset

namespace ClosedTesting

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

open Classical in
/-- The probability of an event. -/
noncomputable def prob (w : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ ω, if E ω then w ω else 0

theorem prob_mono {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob w E ≤ prob w F := by
  unfold prob
  refine sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h ω h1) h2
  · exact hw ω
  · exact le_rfl

theorem prob_false (w : Ω → ℝ) : prob w (fun _ => False) = 0 := by simp [prob]

/-- **Union bound.** -/
theorem prob_exists_le {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (S : Finset (Fin m))
    (E : Fin m → Ω → Prop) : prob w (fun ω => ∃ j ∈ S, E j ω) ≤ ∑ j ∈ S, prob w (E j) := by
  classical
  unfold prob
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hnn : ∀ j ∈ S, 0 ≤ (if E j ω then w ω else 0) := fun j _ => by
    split_ifs <;> simp [hw ω]
  split_ifs with h
  · obtain ⟨j, hj, hE⟩ := h
    calc w ω = if E j ω then w ω else 0 := by simp only [hE, ↓reduceIte]
      _ ≤ ∑ j ∈ S, if E j ω then w ω else 0 :=
        single_le_sum (f := fun j => if E j ω then w ω else 0) hnn hj
  · exact sum_nonneg hnn

/-- The closed testing procedure built from local tests `φ`. -/
def closed (φ : Finset (Fin m) → Ω → Prop) (ω : Ω) (i : Fin m) : Prop :=
  ∀ S : Finset (Fin m), i ∈ S → φ S ω

omit [Fintype Ω] in
/-- A false rejection by the closed procedure forces the local test of `T` to reject. -/
theorem false_rejection {φ : Finset (Fin m) → Ω → Prop} {T : Finset (Fin m)} {ω : Ω}
    (h : ∃ i ∈ T, closed φ ω i) : φ T ω := by
  obtain ⟨i, hi, hc⟩ := h
  exact hc T hi

/-- **The closed testing principle.** -/
theorem fwer_le {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {φ : Finset (Fin m) → Ω → Prop}
    {T : Finset (Fin m)} {α : ℝ} (hT : prob w (φ T) ≤ α) :
    prob w (fun ω => ∃ i ∈ T, closed φ ω i) ≤ α :=
  (prob_mono hw fun _ h => false_rejection h).trans hT

/-- The Bonferroni local test of `H_S`. -/
def bonf (α : ℝ) (p : Ω → Fin m → ℝ) (S : Finset (Fin m)) (ω : Ω) : Prop :=
  ∃ j ∈ S, p ω j ≤ α / #S

/-- **Holm's procedure**: closed testing with Bonferroni local tests. -/
def holm (α : ℝ) (p : Ω → Fin m → ℝ) (ω : Ω) (i : Fin m) : Prop := closed (bonf α p) ω i

/-- **Holm's procedure controls the familywise error rate.** -/
theorem holm_fwer_le {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {p : Ω → Fin m → ℝ} {α : ℝ} (hα : 0 ≤ α)
    {T : Finset (Fin m)} (hvalid : ∀ j ∈ T, ∀ u, prob w (fun ω => p ω j ≤ u) ≤ u) :
    prob w (fun ω => ∃ i ∈ T, holm α p ω i) ≤ α := by
  refine fwer_le hw ?_
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT
    have : bonf α p ∅ = fun _ => False := by funext ω; simp [bonf]
    rw [this, prob_false]
    exact hα
  · calc prob w (bonf α p T) ≤ ∑ j ∈ T, prob w (fun ω => p ω j ≤ α / #T) :=
          prob_exists_le hw T _
      _ ≤ ∑ _j ∈ T, α / #T := sum_le_sum fun j hj => hvalid j hj _
      _ = α := by
          rw [sum_const, nsmul_eq_mul]
          field_simp [(Nat.cast_pos.2 hT.card_pos).ne']

omit [Fintype Ω] in
/-- **Holm is uniformly more powerful than Bonferroni.** -/
theorem bonferroni_le_holm {α : ℝ} (hα : 0 ≤ α) {p : Ω → Fin m → ℝ} {ω : Ω} {i : Fin m}
    (h : p ω i ≤ α / m) : holm α p ω i := by
  intro S hi
  refine ⟨i, hi, h.trans ?_⟩
  have hS : (0 : ℝ) < #S := Nat.cast_pos.2 (card_pos.2 ⟨i, hi⟩)
  have : (#S : ℝ) ≤ m := by
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  exact div_le_div_of_nonneg_left hα hS this

end ClosedTesting
