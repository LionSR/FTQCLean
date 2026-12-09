/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadAncilla
import FTQCLean.FT.ConstantOverheadGateHGP

/-!
# The fault set of the ancilla preparations on a joint law

The composition of memory and teleported-gate stages draws the faults of the ancilla
preparations jointly with the memory faults (Gottesman, `arXiv:1310.2984v3`, Sections 5 to 7,
the ancillas of Section 6, lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5). On the pairs `(E, ξ)` of a memory sample `E` and a fault set `ξ` of the preparations
with any conditional law `ν E ξ` given `E`, the only hypothesis needed on `ξ` is that its
marginal `ξ ↦ ∑_E P(E) ν E ξ` is local stochastic (`SmallSetFlip.isLocalStochasticSet_snd`): the
preparation faults may depend on the memory faults in any way. Independent preparation noise, or
any conditional law that is local stochastic for every `E`, is a special case
(`isLocalStochastic_marginal`).

## Main statements

* `SmallSetFlip.isLocalStochasticSet_snd`, `SmallSetFlip.isLocalStochastic_marginal`: the fault
  set `ξ` of the ancilla preparations is local stochastic on the joint space when its marginal is.
-/

open Finset Matrix

namespace SmallSetFlip

variable {α Λ : Type*} [Fintype α] [Fintype Λ] [DecidableEq Λ]

/-- **The second coordinate of a joint law is local stochastic when its marginal is**: on pairs
`(a, ξ)` with the law `Wm a · ν a ξ`, the random set `ξ` has a local stochastic law of rate `p`
when the marginal `ξ ↦ ∑_a Wm a · ν a ξ` is local stochastic of rate `p`. -/
theorem isLocalStochasticSet_snd {Wm : α → ℝ} {ν : α → Finset Λ → ℝ} {p : ℝ}
    (hμ : IsLocalStochastic (fun ξ ↦ ∑ a, Wm a * ν a ξ) fun _ ↦ p) :
    IsLocalStochasticSet (fun ω : α × Finset Λ ↦ Wm ω.1 * ν ω.1 ω.2) (fun ω ↦ ω.2) p := by
  intro A
  have h : ∑ ω : α × Finset Λ with A ⊆ ω.2, Wm ω.1 * ν ω.1 ω.2 =
      ∑ ξ with A ⊆ ξ, ∑ a, Wm a * ν a ξ := by
    rw [sum_filter, sum_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun ξ _ ↦ ?_
    split_ifs <;> simp
  rw [h]
  simpa [prod_const] using hμ.sum_superset_le A

/-- **A marginal of local stochastic conditional laws is local stochastic**: if `Wm` is a
probability law and every conditional law `ν a` is local stochastic of rate `p`, the marginal
`ξ ↦ ∑_a Wm a · ν a ξ` is local stochastic of rate `p` (for instance independent preparation
noise, `ν a = faultWeight`, whatever the memory faults). -/
theorem isLocalStochastic_marginal {Wm : α → ℝ} {ν : α → Finset Λ → ℝ} {p : ℝ}
    (hW0 : ∀ a, 0 ≤ Wm a) (hW1 : ∑ a, Wm a = 1)
    (hν : ∀ a, IsLocalStochastic (ν a) fun _ ↦ p) :
    IsLocalStochastic (fun ξ ↦ ∑ a, Wm a * ν a ξ) fun _ ↦ p where
  nonneg ξ := sum_nonneg fun a _ ↦ mul_nonneg (hW0 a) ((hν a).nonneg ξ)
  sum_eq_one := by
    rw [sum_comm]
    simp_rw [← mul_sum, fun a ↦ (hν a).sum_eq_one, mul_one, hW1]
  sum_superset_le A := by
    rw [sum_comm]
    calc ∑ a, ∑ ξ with A ⊆ ξ, Wm a * ν a ξ = ∑ a, Wm a * ∑ ξ with A ⊆ ξ, ν a ξ :=
          sum_congr rfl fun a _ ↦ (mul_sum _ _ _).symm
      _ ≤ ∑ a, Wm a * ∏ _ ∈ A, p :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ((hν a).sum_superset_le A) (hW0 a)
      _ = ∏ _ ∈ A, p := by rw [← sum_mul, hW1, one_mul]

end SmallSetFlip
