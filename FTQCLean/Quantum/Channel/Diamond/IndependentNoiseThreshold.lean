/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.Random
import FTQCLean.Quantum.Channel.Diamond.IndependentNoiseBook

/-!
# The bound of Theorem 1.1 for five qubits and for many qubits

Theorem 1.1 approximates an independent channel on `n` qubits, each factor within `ε` of the
identity in diamond norm, by a `t`-qubit error map, up to `5 C(n, t + 1) ((4e + 2) ε)^(t + 1)`.
The remarks after the theorem evaluate this bound in two cases.

* For `n = 5` and `t = 1` the bound is `c ε²` with `c = 50 (4e + 2)²`, a number between `8285` and
  `8287`. The diamond distance of two channels never exceeds `2`, and the bound is below `1` only
  for `ε < 0.011` and below `2` only for `ε < 0.0156`.
* For a constant ratio `t / n` there is a threshold: if `t + 1 ≥ τ n` with `τ > 0` fixed, the bound
  is at most `5 (ε / ε₀)^(t + 1)` with `ε₀ = τ / (3 (4e + 2))`. For each `ε < ε₀` it is at most `5
  e^{-a n}` with `a > 0` depending only on `τ` and `ε`, so the approximation is good for all large
  `n` and improves exponentially in `n`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 1.3.4, the remarks after Theorem 1.1.

## Main statements

* `IndependentNoise.five_one_coeff_bounds`, `IndependentNoise.five_one_lt_one_iff_le`: the numbers
  for `n = 5`, `t = 1`; `IndependentNoise.exists_isSiteErrors_five_one` is the channel statement.
* `IndependentNoise.exists_isSiteErrors_diamondNorm_sub_lt_ratio`: the bound for a constant ratio.
* `IndependentNoise.exists_threshold_isSiteErrors`: the threshold and the exponential improvement.
-/

open Matrix

namespace IndependentNoise

/-- The coefficient of `ε²` in Theorem 1.1 for `n = 5` and `t = 1` is about `8286`. -/
theorem five_one_coeff_bounds :
    8285 < 5 * ((5 : ℕ).choose (1 + 1) : ℝ) * (4 * Real.exp 1 + 2) ^ (1 + 1) ∧
      5 * ((5 : ℕ).choose (1 + 1) : ℝ) * (4 * Real.exp 1 + 2) ^ (1 + 1) < 8287 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [show (5 : ℕ).choose (1 + 1) = 10 from rfl]
  norm_num at h1 h2 ⊢
  constructor <;> nlinarith

/-- The bound of Theorem 1.1 for `n = 5` and `t = 1` says something only for small `ε`: it is
below `1` for `ε ≤ 0.01`, and a value below `1` forces `ε < 0.011`; a value below `2`, the largest
diamond distance of two channels, forces `ε < 0.0156`. -/
theorem five_one_lt_one_iff_le {ε : ℝ} (hε : 0 ≤ ε) :
    (ε ≤ 0.01 → 5 * ((5 : ℕ).choose (1 + 1) : ℝ) * ((4 * Real.exp 1 + 2) * ε) ^ (1 + 1) < 1) ∧
      (5 * ((5 : ℕ).choose (1 + 1) : ℝ) * ((4 * Real.exp 1 + 2) * ε) ^ (1 + 1) < 1 → ε < 0.011) ∧
      (5 * ((5 : ℕ).choose (1 + 1) : ℝ) * ((4 * Real.exp 1 + 2) * ε) ^ (1 + 1) < 2 →
        ε < 0.0156) := by
  obtain ⟨h1, h2⟩ := five_one_coeff_bounds
  have h : 5 * ((5 : ℕ).choose (1 + 1) : ℝ) * ((4 * Real.exp 1 + 2) * ε) ^ (1 + 1) =
      5 * ((5 : ℕ).choose (1 + 1) : ℝ) * (4 * Real.exp 1 + 2) ^ (1 + 1) * ε ^ 2 := by ring
  rw [h]
  set c := 5 * ((5 : ℕ).choose (1 + 1) : ℝ) * (4 * Real.exp 1 + 2) ^ (1 + 1)
  refine ⟨fun hle => ?_, fun hlt => ?_, fun hlt => ?_⟩
  · have h3 : ε ^ 2 ≤ 0.01 ^ 2 := pow_le_pow_left₀ hε hle 2
    norm_num at h3
    nlinarith [sq_nonneg ε]
  · by_contra hge
    have h3 : (0.011 : ℝ) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by norm_num) (not_lt.1 hge) 2
    norm_num at h3
    nlinarith
  · by_contra hge
    have h3 : (0.0156 : ℝ) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by norm_num) (not_lt.1 hge) 2
    norm_num at h3
    nlinarith

/-- **Theorem 1.1 for five qubits and one error**: an independent channel on five qubits, each
factor within `ε` of the identity, is within `8287 ε²` of a one-qubit error map. -/
theorem exists_isSiteErrors_five_one {K : Fin 5 → KrausFamily (ZMod 2) (ZMod 2)}
    (hK : ∀ i, (K i).IsTP) {ε : ℝ} (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) < ε) :
    ∃ F : KrausFamily (Fin 5 → ZMod 2) (Fin 5 → ZMod 2), F.IsSiteErrors 1 ∧
      diamondNorm ((KrausFamily.pi K).map - F.map) < 8287 * ε ^ 2 := by
  obtain ⟨F, hF, hlt⟩ := exists_isSiteErrors_diamondNorm_sub_lt_of_succ_le hK (t := 1) hε
    (by simp)
  refine ⟨F, hF, hlt.trans_le ?_⟩
  rw [Fintype.card_fin, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right five_one_coeff_bounds.2.le (sq_nonneg ε)

/-- **Theorem 1.1 for a constant ratio `t / n`**: if `τ n ≤ t + 1 ≤ n` with `τ > 0`, the
distance to a `t`-qubit error map is below `5 (ε / ε₀)^(t + 1)`, `ε₀ = τ / (3 (4e + 2))`. -/
theorem exists_isSiteErrors_diamondNorm_sub_lt_ratio
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : ι → KrausFamily (ZMod 2) (ZMod 2)} (hK : ∀ i, (K i).IsTP) {ε τ : ℝ} {t : ℕ}
    (hτ : 0 < τ) (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) < ε)
    (hτn : τ * Fintype.card ι ≤ t + 1) (hkn : t + 1 ≤ Fintype.card ι) :
    ∃ F : KrausFamily (ι → ZMod 2) (ι → ZMod 2), F.IsSiteErrors t ∧
      diamondNorm ((KrausFamily.pi K).map - F.map) <
        5 * (ε / (τ / (3 * (4 * Real.exp 1 + 2)))) ^ (t + 1) := by
  obtain ⟨F, hF, hlt⟩ := exists_isSiteErrors_diamondNorm_sub_lt_of_succ_le hK hε hkn
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hε0 : 0 < ε := (diamondNorm_nonneg _).trans_lt (hε i₀)
  have hc : (0 : ℝ) < 4 * Real.exp 1 + 2 := by positivity
  refine ⟨F, hF, hlt.trans_le ?_⟩
  have h1 : ((Fintype.card ι).choose (t + 1) : ℝ) ≤ (3 / τ) ^ (t + 1) := by
    refine (LinearCode.choose_le_three_mul_div_pow _ (Nat.succ_pos t)).trans ?_
    have ht : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_div_iff₀ ht hτ]
    push_cast
    nlinarith
  calc 5 * ((Fintype.card ι).choose (t + 1) : ℝ) * ((4 * Real.exp 1 + 2) * ε) ^ (t + 1)
      ≤ 5 * (3 / τ) ^ (t + 1) * ((4 * Real.exp 1 + 2) * ε) ^ (t + 1) := by gcongr
    _ = 5 * (ε / (τ / (3 * (4 * Real.exp 1 + 2)))) ^ (t + 1) := by
        rw [mul_assoc, ← mul_pow]
        congr 2
        field_simp

/-- **The threshold of Theorem 1.1.** For every ratio `τ > 0` there is `ε₀ > 0` such that for every
`ε < ε₀` there is a rate `a > 0` with the following property: on any number `n` of qubits, an
independent channel whose factors are within `ε` of the identity is within `5 e^{-a n}` of some
`t`-qubit error map, as soon as `τ n ≤ t + 1 ≤ n`. The approximation is therefore good for all large
`n` and improves exponentially. -/
theorem exists_threshold_isSiteErrors {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε₀ > 0, ∀ ε < ε₀, ∃ a > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {K : ι → KrausFamily (ZMod 2) (ZMod 2)}, (∀ i, (K i).IsTP) →
      (∀ i, diamondNorm ((K i).map - LinearMap.id) < ε) → ∀ t : ℕ,
      τ * Fintype.card ι ≤ t + 1 → t + 1 ≤ Fintype.card ι →
      ∃ F : KrausFamily (ι → ZMod 2) (ι → ZMod 2), F.IsSiteErrors t ∧
        diamondNorm ((KrausFamily.pi K).map - F.map) < 5 * Real.exp (-(a * Fintype.card ι)) := by
  have hc : (0 : ℝ) < 4 * Real.exp 1 + 2 := by positivity
  set ε₀ := τ / (3 * (4 * Real.exp 1 + 2)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀0, fun ε hlt => ?_⟩
  rcases le_or_gt ε 0 with hneg | hpos
  · refine ⟨1, one_pos, fun {ι} _ _ _ K _ hε => ?_⟩
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    exact absurd ((diamondNorm_nonneg _).trans_lt (hε i₀)) (not_lt.2 hneg)
  have hlog : 0 < Real.log (ε₀ / ε) := Real.log_pos ((one_lt_div hpos).2 hlt)
  refine ⟨τ * Real.log (ε₀ / ε), by positivity, fun {ι} _ _ _ K hK hε t hτn hkn => ?_⟩
  obtain ⟨F, hF, hF'⟩ := exists_isSiteErrors_diamondNorm_sub_lt_ratio hK hτ hε hτn hkn
  refine ⟨F, hF, hF'.trans_le ?_⟩
  have h1 : ε / ε₀ = Real.exp (-Real.log (ε₀ / ε)) := by
    rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  rw [← hε₀, h1, ← Real.exp_natCast_mul]
  gcongr
  push_cast
  nlinarith

end IndependentNoise
