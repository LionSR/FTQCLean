/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ThermalPreparation

/-!
# Low-temperature trace-distance bounds with explicit exponents

At bounded check weight, degree and positive confinement slope, the
inverse temperature threshold is a constant independent of system size.
The error on the thermal side is bounded by `n / 2^r`. On the preparation
side the ratio `(r+1)/(ℓ+1)` trades off confinement scale with the
protected logical volume.
-/

open Matrix Finset Pauli Real

namespace StabCode

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype η] [DecidableEq η] {G : κ → Pauli ι} {S : StabCode ι}
    {ρ σ : Matrix (ι → F2) (ι → F2) ℂ}
    {s t w δ Δ r m ℓ j : ℕ} {α a b d R θ ν : ℝ}
    {J : κ → ℝ} {β : ℝ}

private theorem densityError_le {q : ℝ} (hd : 1 ≤ Δ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (n r : ℕ) : densityError n Δ r q ≤ n / (2 : ℝ) ^ r := by
  have hh : 1 ≤ exp 1 * Δ :=
    one_le_mul_of_one_le_of_one_le (one_le_exp zero_le_one) (by exact_mod_cast hd)
  calc
    _ ≤ n * (1 / 2 : ℝ) ^ (r + 1) / (1 / 2) := by
      exact div_le_div₀ (by positivity) (mul_le_mul
        (div_le_self (Nat.cast_nonneg n) hh) (pow_le_pow_left₀ hq hq' _)
        (by positivity) (by positivity)) (by norm_num) (by linarith)
    _ = _ := by rw [pow_succ, div_pow, one_pow]; ring

/-- **Explicit low-temperature strong converse.** For a depth-`h`
two-qubit circuit take `s = t = 2^h`. If `ℓ = r` is admissible and
`d = 2`, one may take `R` proportional to `2^h` and `j` proportional
to `r/2^h`. A smaller protected volume still gives a bound. -/
theorem IsGeneratedBy.traceDistance_cold (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).weight ≤ w) (hδ : ∀ i, #{k | i ∈ (G k).support} ≤ δ)
    (h : ConfinesComponents G r m α) (hα : 0 < α)
    (hJ : ∀ i, 1 ≤ J i) (hβ : 0 ≤ β)
    (hc : 2 * exp 1 * ↑(max 1 (δ * (w - 1))) * 2 ^ δ ≤ exp (β * (α / 16)))
    (hm : 2 * (m + s) ≤ r) (hs : 4 * s ≤ r)
    (hk : hammingBallCard 2 (QCode.activeWidth ι η t) ℓ < 2 ^ S.distanceQubits r)
    (hσ : σ ∈ QCode.spreadStates ι η F2 s t) (hd : 0 < d) (hR : 0 < R)
    (he : d * s * δ * t * w * α * (r + 1) ≤ 8 * (ℓ + 1 : ℝ) * R ^ 2)
    (hj : 16 * j * (R + s * δ) ≤ α * (r + 1)) :
    1 - Fintype.card ι / (2 : ℝ) ^ r - 1 / d ^ j ≤
      traceDistance ((checkHamiltonian G J).gibbsState β) σ := by
  let Δ := max 1 (δ * (w - 1))
  have ha : 4 * (α / 8) * (r + 1) ≤ α * (r + 1 - 2 * (s : ℝ)) := by
    have hs' : 4 * (s : ℝ) ≤ r := by exact_mod_cast hs
    linarith only [hα, mul_le_mul_of_nonneg_left hs' hα.le]
  have hq : densityRatio Δ δ β (α / 16) 2 ≤ 1 / 2 := by
    rw [densityRatio, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    change 2 * exp 1 * (Δ : ℝ) * 2 ^ δ ≤ _ at hc
    linarith only [hc]
  have hq₀ : 0 ≤ densityRatio Δ δ β (α / 16) 2 := by unfold densityRatio; positivity
  have hl (i) : exp (-β * J i) ≤ exp (-β) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hJ i) hβ]
  have ht : exp β * exp (-β) ^ 2 ≤ 1 := by
    rw [sq, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, exp_le_one_iff]
    exact neg_nonpos.2 hβ
  have hv : (1 + exp β * exp (-β)) / (1 + exp (-β)) ≤ 2 := by
    rw [← exp_add, add_neg_cancel, exp_zero, div_le_iff₀ (by positivity)]
    linarith only [exp_pos (-β)]
  have hb := densityError_le (Δ := Δ) (le_max_left _ _) hq₀ hq (Fintype.card ι) r
  refine le_trans (sub_le_sub (sub_le_sub_left hb 1) le_rfl) ?_
  refine hG.traceDistance_gibbs hw hδ h hα.le hm ha hk hσ (by positivity) hR hd ?_ ?_
    (exp_pos _).le hl hβ ht hv (le_refl Δ) (hq.trans_lt (by norm_num))
  · push_cast
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [he]
  · push_cast
    linarith only [hj, show 0 ≤ (s : ℝ) * δ by positivity]

end StabCode
