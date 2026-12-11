/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact validity of randomization (permutation) tests

A finite group `G` acts on a finite sample space `Ω` carrying weights `w`, and under the null
hypothesis the law of the data is `G`-invariant: `w (g • ω) = w ω` (e.g. exchangeability, with
`G` a permutation group). For a test statistic `T`, the **randomization p-value** is
`p(ω) = #{g ∈ G | T(g • ω) ≥ T(ω)} / |G|`.

* `PermutationTest.card_le` (deterministic core): for any real values `t_g` indexed by `G`,
  at most `α |G|` indices `h` have `#{g | t_g ≥ t_h} ≤ α |G|`.
* `PermutationTest.pval_smul`: the p-values along an orbit are the rank p-values of the orbit
  values `T(g • ω)`.
* `PermutationTest.valid` (**exactness**): `P(p ≤ α) ≤ α` for every `α`, whatever the
  statistic and with no assumption on the distribution beyond `G`-invariance.

## References

* R. A. Fisher, *The Design of Experiments*, Oliver & Boyd (1935), §21.
* E. J. G. Pitman, *Significance tests which may be applied to samples from any populations*,
  J. R. Stat. Soc. Suppl. 4 (1937), 119–130.
* E. L. Lehmann, J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer (2005),
  §15.2.
-/

open Finset

namespace PermutationTest

variable {G : Type*} [Fintype G]

/-- The number of indices whose value is at least `t h`. -/
noncomputable def upper (t : G → ℝ) (h : G) : ℕ := #(univ.filter fun g => t h ≤ t g)

/-- **The counting core**: few indices can have a small upper count. -/
theorem card_le (t : G → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (#(univ.filter fun h => (upper t h : ℝ) ≤ α * Fintype.card G) : ℝ) ≤
      α * Fintype.card G := by
  set A := univ.filter fun h => (upper t h : ℝ) ≤ α * Fintype.card G
  rcases A.eq_empty_or_nonempty with hA | hA
  · rw [hA, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨h₀, hh₀, hmin⟩ := A.exists_min_image t hA
    have hsub : A ⊆ univ.filter fun g => t h₀ ≤ t g :=
      fun h hh => mem_filter.2 ⟨mem_univ _, hmin h hh⟩
    have h1 : (#A : ℝ) ≤ upper t h₀ := by exact_mod_cast card_le_card hsub
    exact h1.trans (mem_filter.1 hh₀).2

variable [Group G] {Ω : Type*} [MulAction G Ω]

/-- The randomization p-value of the statistic `T` at the data `ω`. -/
noncomputable def pval (T : Ω → ℝ) (ω : Ω) : ℝ :=
  upper (fun g : G => T (g • ω)) 1 / Fintype.card G

/-- Along an orbit, the p-values are rank p-values of the orbit values. -/
theorem pval_smul (T : Ω → ℝ) (ω : Ω) (h : G) :
    pval (G := G) T (h • ω) = upper (fun g : G => T (g • ω)) h / Fintype.card G := by
  rw [pval]
  congr 2
  simp only [upper, smul_smul, one_mul]
  rw [card_filter, card_filter]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

/-- **Randomization tests are exact**: under `G`-invariance, `P(p ≤ α) ≤ α`. -/
theorem valid [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (hinv : ∀ (g : G) ω, w (g • ω) = w ω) (T : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∑ ω, (if pval (G := G) T ω ≤ α then w ω else 0) ≤ α := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set P := ∑ ω, (if pval (G := G) T ω ≤ α then w ω else 0)
  have hshift : ∀ h : G, P = ∑ ω, (if pval (G := G) T (h • ω) ≤ α then w ω else 0) := by
    intro h
    exact (Fintype.sum_equiv (MulAction.toPerm h)
      (fun ω => if pval (G := G) T (h • ω) ≤ α then w ω else 0)
      (fun ω => if pval (G := G) T ω ≤ α then w ω else 0)
      (fun ω => by simp only [MulAction.toPerm_apply, hinv])).symm
  have key : (Fintype.card G : ℝ) * P =
      ∑ ω, w ω * #(univ.filter fun h : G => pval (G := G) T (h • ω) ≤ α) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const, sum_congr rfl fun h _ => hshift h, sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [card_filter, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun h _ => by split_ifs <;> simp
  have hbound : ∀ ω, (#(univ.filter fun h : G => pval (G := G) T (h • ω) ≤ α) : ℝ) ≤
      α * Fintype.card G := by
    intro ω
    have : (univ.filter fun h : G => pval (G := G) T (h • ω) ≤ α) =
        univ.filter fun h => (upper (fun g : G => T (g • ω)) h : ℝ) ≤ α * Fintype.card G := by
      ext h
      simp only [mem_filter, mem_univ, true_and, pval_smul, div_le_iff₀ hG]
    rw [this]
    exact card_le _ hα
  have : (Fintype.card G : ℝ) * P ≤ (Fintype.card G : ℝ) * α := by
    rw [key]
    calc ∑ ω, w ω * #(univ.filter fun h : G => pval (G := G) T (h • ω) ≤ α)
        ≤ ∑ ω, w ω * (α * Fintype.card G) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbound ω) (hw ω)
      _ = Fintype.card G * α := by rw [← sum_mul, h1]; ring
  exact le_of_mul_le_mul_left this hG

end PermutationTest
