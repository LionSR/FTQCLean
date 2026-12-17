/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic

/-!
# Sufficient statistics and the Fisher–Neyman factorization theorem

A model is a family `P_θ` of nonnegative weights on a finite set `Ω`, and a statistic is a
map `T : Ω → β`. Write `m_θ(b) = P_θ(T = b)` for the law of `T`. The statistic is
**sufficient** if the conditional law of the data given `T` does not depend on `θ`:
there is `k : Ω → ℝ` with `P_θ(ω) = m_θ(T ω) · k(ω)` for all `θ, ω`.

* `Sufficiency.factorization` (**Fisher–Neyman**): `T` is sufficient iff the likelihood
  factors as `P_θ(ω) = g_θ(T ω) · h(ω)` with `h ≥ 0`.
* `Sufficiency.ratio_eq`: for a sufficient statistic, likelihood ratios depend on the data
  only through `T`.
* `Sufficiency.bernoulli`: for `n` independent Bernoulli`(θ)` trials, the number of
  successes is sufficient.

## References

* R. A. Fisher, *On the mathematical foundations of theoretical statistics*,
  Phil. Trans. R. Soc. A 222 (1922), 309–368.
* J. Neyman, *Su un teorema concernente le cosiddette statistiche sufficienti*,
  Giorn. Ist. Ital. Att. 6 (1935), 320–334.
* E. L. Lehmann, G. Casella, *Theory of Point Estimation*, 2nd ed., Springer (1998), §1.6.
-/

open Finset

namespace Sufficiency

variable {Θ Ω β : Type*} [Fintype Ω] [DecidableEq β]

/-- The law of the statistic `T` under `P`. -/
def marg (P : Ω → ℝ) (T : Ω → β) (b : β) : ℝ := ∑ ω ∈ univ.filter (fun ω => T ω = b), P ω

/-- `T` is sufficient for the model `P`: the data factor through `T` and a `θ`-free conditional
weight `k ≥ 0`. -/
def IsSufficient (P : Θ → Ω → ℝ) (T : Ω → β) : Prop :=
  ∃ k : Ω → ℝ, (∀ ω, 0 ≤ k ω) ∧ ∀ θ ω, P θ ω = marg (P θ) T (T ω) * k ω

/-- **The Fisher–Neyman factorization theorem.** -/
theorem factorization (P : Θ → Ω → ℝ) (T : Ω → β) :
    IsSufficient P T ↔ ∃ (g : Θ → β → ℝ) (h : Ω → ℝ), (∀ ω, 0 ≤ h ω) ∧
      ∀ θ ω, P θ ω = g θ (T ω) * h ω := by
  constructor
  · rintro ⟨k, hk0, hk⟩
    exact ⟨fun θ b => marg (P θ) T b, k, hk0, hk⟩
  · rintro ⟨g, h, h0, hgh⟩
    set H : β → ℝ := fun b => ∑ ω ∈ univ.filter (fun ω => T ω = b), h ω
    have hm : ∀ θ b, marg (P θ) T b = g θ b * H b := by
      intro θ b
      simp only [marg, H, mul_sum]
      exact sum_congr rfl fun ω hω => by rw [hgh, (mem_filter.1 hω).2]
    have hH0 : ∀ b, 0 ≤ H b := fun b => sum_nonneg fun ω _ => h0 ω
    refine ⟨fun ω => h ω / H (T ω), fun ω => div_nonneg (h0 ω) (hH0 _), fun θ ω => ?_⟩
    rw [hm, hgh]
    by_cases hH : H (T ω) = 0
    · have : h ω = 0 := by
        have := (sum_eq_zero_iff_of_nonneg (fun ω' _ => h0 ω')).1 hH ω
          (mem_filter.2 ⟨mem_univ _, rfl⟩)
        exact this
      simp [this, hH]
    · field_simp

/-- **Likelihood ratios depend on the data only through a sufficient statistic.** -/
theorem ratio_eq {P : Θ → Ω → ℝ} {T : Ω → β} (hT : IsSufficient P T) :
    ∃ k : Ω → ℝ, ∀ θ θ' ω, k ω ≠ 0 →
      P θ ω / P θ' ω = marg (P θ) T (T ω) / marg (P θ') T (T ω) := by
  obtain ⟨k, -, hk⟩ := hT
  exact ⟨k, fun θ θ' ω hω => by rw [hk θ ω, hk θ' ω, mul_div_mul_right _ _ hω]⟩

/-! ### Bernoulli trials -/

/-- The number of successes. -/
def successes {n : ℕ} (x : Fin n → Bool) : ℕ := #(univ.filter fun i => x i = true)

/-- The likelihood of `n` independent Bernoulli trials. -/
def bernoulli (n : ℕ) (θ : ℝ) (x : Fin n → Bool) : ℝ := ∏ i, if x i = true then θ else 1 - θ

theorem bernoulli_eq (n : ℕ) (θ : ℝ) (x : Fin n → Bool) :
    bernoulli n θ x = θ ^ successes x * (1 - θ) ^ (n - successes x) := by
  rw [bernoulli, prod_ite, prod_const, prod_const, successes]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = true)
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- **The number of successes is sufficient for Bernoulli trials.** -/
theorem bernoulli_sufficient (n : ℕ) : IsSufficient (bernoulli n) (successes (n := n)) :=
  (factorization _ _).2 ⟨fun θ b => θ ^ b * (1 - θ) ^ (n - b), fun _ => 1, fun _ => zero_le_one,
    fun θ x => by rw [bernoulli_eq, mul_one]⟩

end Sufficiency
