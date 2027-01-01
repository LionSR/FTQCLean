/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Theorem
import FTQCLean.FT.Counting.Percolation.AlphaPercolation
import FTQCLean.FT.Counting.Peierls

/-!
# Kovalev–Pryadko Theorem 2: sharp Pauli, depolarizing, and ML decoding thresholds (`K5`)

This file formalizes Theorem 2 of Kovalev and Pryadko (arXiv:1208.2317v2), closing row `K5` of
`docs/coverage/constant_overhead.md`:

1. **Exact sharp threshold identity** (`kpPauliRate`, `kpPauliThreshold`):
   for every graph adjacency degree bound `z ≥ 3` and `p₀ = (z - 1)⁻¹`,
   `fglK z = (p₀ * (1 - p₀) ^ (z - 2))⁻¹` and `iidAlphaRate (1 / 2) p = √(4 p (1 - p))`, so
   the i.i.d. half-faulty cluster decay rate
   `kpPauliRate z p := fglK z * √(4 p (1 - p)) = √(4 p (1 - p)) / (p₀ (1 - p₀)^{z - 2})`
   satisfies `kpPauliRate z p < 1 ↔ 4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)} ↔ p < kpPauliThreshold z`,
   strictly improving on Peierls' `peierlsThreshold z = (2 e z)⁻²` for every `z ≥ 3`.

2. **Sharp i.i.d. binary threshold for cluster-halving, minimum-weight, and ML decoders**:
   - `Decoder.IsClusterHalving.prob_logicalFail_iid_le_kp` and
     `Decoder.IsMinWeight.prob_logicalFail_iid_le_kp`: exponential failure decay
     `|ι| / ((z - 2) (1 - ρ)) * ρ ^ d` with `ρ = kpPauliRate z p < 1`.
   - `Decoder.IsML`, `DistProblem.mlDecoder`, `DistProblem.isML_mlDecoder`,
     `Decoder.IsML.prob_logicalFail_le`: exact optimality of maximum-likelihood decoding over every
     consistent decoder under any noise law `w`.
   - `Decoder.IsML.prob_logicalFail_iid_le_kp`: Kovalev–Pryadko Theorem 2 literally for
     maximum-likelihood decoding, inherited through ML optimality over `P.minWeightDecoder`.

3. **Depolarizing channel on `(r, c)`-LDPC CSS codes and asymptotic convergence to zero**:
   - `depolWeight`: exact i.i.d. single-qubit depolarizing law
     `(1 - p) I + (p / 3) X + (p / 3) Y + (p / 3) Z` on `Symp ι F2`, with exact marginal
     identities `sum_depolWeight_x_marginal` and `sum_depolWeight_z_marginal` at rate `2 p / 3`.
   - `CSSCode.prob_depolFail_le_of_ldpc_kp` (independent `X`/`Z` decoders) and
     `CSSCode.IsSympML.prob_depolFail_le_of_ldpc_kp` (full joint symplectic ML decoding):
     below `4 (2p/3)(1 - 2p/3) < p₀² (1 - p₀)^{2(z - 2)}` (`z = (r - 1) c ≥ 3`,
     `p₀ = (z - 1)⁻¹`), the depolarizing logical failure probability decays as
     `2 |ι| / ((z - 2) (1 - ρ)) * ρ ^ d`.
   - `CSSCode.tendsto_depolFail_zero_of_ldpc_kp` and
     `CSSCode.tendsto_depolFail_zero_of_superlog_kp`: for any `(r, c)`-LDPC CSS family with
     superlogarithmic (in particular power-law) distance, depolarizing logical failure tends to `0`.

## References

* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, PRA 87, 020304 (2013), arXiv:1208.2317v2, Theorem 2.
-/

open Finset Matrix

/-! ### Part 1: Exact Kovalev–Pryadko Theorem 2 decay rate and threshold -/

section KPThreshold

/-- Per-vertex decay rate `fglK z * √(4 p (1 - p))` for half-faulty connected clusters under
i.i.d. bit-flip probability `p` on a graph of maximum degree at most `z ≥ 3`. -/
noncomputable def kpPauliRate (z : ℕ) (p : ℝ) : ℝ :=
  SimpleGraph.fglK z * Real.sqrt (4 * p * (1 - p))

/-- Closed-form sharp Kovalev–Pryadko Theorem 2 threshold `p₁ ∈ (0, 1 / 2)` solving
`4 p₁ (1 - p₁) = p₀² (1 - p₀)^{2(z - 2)}` at `p₀ = (z - 1)⁻¹` (`z ≥ 3`). -/
noncomputable def kpPauliThreshold (z : ℕ) : ℝ :=
  (1 - Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2)) / 2

theorem kpPauliRate_nonneg {z : ℕ} (hz : 3 ≤ z) (p : ℝ) : 0 ≤ kpPauliRate z p := by
  unfold kpPauliRate
  have hK := (SimpleGraph.fglK_pos hz).le
  positivity

@[simp]
theorem kpPauliRate_zero (z : ℕ) : kpPauliRate z 0 = 0 := by
  simp [kpPauliRate]

theorem one_lt_fglK {z : ℕ} (hz : 3 ≤ z) : 1 < SimpleGraph.fglK z := by
  unfold SimpleGraph.fglK
  have hz1 : (2 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ z - 1 by omega)
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hpow : (1 : ℝ) ≤ (1 + 1 / ((z - 2 : ℕ) : ℝ)) ^ (z - 2) :=
    one_le_pow₀ (by linarith [div_pos (zero_lt_one' ℝ) hz2])
  nlinarith

/-- Exact identity relating `SimpleGraph.fglK z` to the Kovalev–Pryadko tree-perimeter factor
`p₀ (1 - p₀)^{z - 2}` at `p₀ = (z - 1)⁻¹`: `fglK z * (p₀ * (1 - p₀) ^ (z - 2)) = 1`. -/
theorem fglK_mul_siteFactor {z : ℕ} (hz : 3 ≤ z) :
    SimpleGraph.fglK z *
      ((((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2)) = 1 := by
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz_sub : ((z - 1 : ℕ) : ℝ) - ((z - 2 : ℕ) : ℝ) = 1 := by
    have : (z - 1 : ℕ) = (z - 2) + 1 := by omega
    rw [this]; push_cast; ring
  have h1 : (1 : ℝ) + 1 / ((z - 2 : ℕ) : ℝ) = ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) := by
    field_simp [hz2.ne']; linarith [hz_sub]
  have h2 : (1 : ℝ) - (((z - 1 : ℕ) : ℝ))⁻¹ = ((z - 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) := by
    field_simp [hz1.ne']; linarith [hz_sub]
  unfold SimpleGraph.fglK
  rw [h1, h2, div_pow, div_pow]
  field_simp [hz1.ne', hz2.ne']

/-- Expressing `kpPauliRate z p` in the Kovalev–Pryadko form
`√(4 p (1 - p)) / (p₀ (1 - p₀)^{z - 2})` with `p₀ = (z - 1)⁻¹`. -/
theorem kpPauliRate_eq_div_siteFactor {z : ℕ} (hz : 3 ≤ z) (p : ℝ) :
    kpPauliRate z p =
      Real.sqrt (4 * p * (1 - p)) /
        ((((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2)) := by
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz_sub : ((z - 1 : ℕ) : ℝ) - ((z - 2 : ℕ) : ℝ) = 1 := by
    have : (z - 1 : ℕ) = (z - 2) + 1 := by omega
    rw [this]; push_cast; ring
  have h2 : (1 : ℝ) - (((z - 1 : ℕ) : ℝ))⁻¹ = ((z - 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) := by
    field_simp [hz1.ne']; linarith [hz_sub]
  have hs_pos : 0 < (((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2) := by
    rw [h2]; positivity
  rw [eq_div_iff hs_pos.ne']
  unfold kpPauliRate
  calc SimpleGraph.fglK z * Real.sqrt (4 * p * (1 - p)) *
        ((((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2))
      = Real.sqrt (4 * p * (1 - p)) *
          (SimpleGraph.fglK z *
            ((((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2))) := by ring
    _ = Real.sqrt (4 * p * (1 - p)) := by rw [fglK_mul_siteFactor hz, mul_one]

/-- Exact evaluation of `iidAlphaRate (1 / 2) p = √(4 p (1 - p))` for `0 ≤ p ≤ 1`. -/
theorem iidAlphaRate_half_eq_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iidAlphaRate (1 / 2) p = Real.sqrt (4 * p * (1 - p)) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hbin : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
    rw [Real.binEntropy]
    norm_num
    ring
  unfold iidAlphaRate
  rw [hbin, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow p, ← Real.sqrt_eq_rpow (1 - p)]
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp0)]

theorem kpPauliRate_eq_fglK_mul_iidAlphaRate (z : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    kpPauliRate z p = SimpleGraph.fglK z * iidAlphaRate (1 / 2) p := by
  rw [iidAlphaRate_half_eq_sqrt hp0 hp1]; rfl

/-- Exact equivalence with Kovalev–Pryadko Theorem 2's printed threshold condition
`4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)}` (`p₀ = (z - 1)⁻¹`). -/
theorem kpPauliRate_lt_one_iff {z : ℕ} (hz : 3 ≤ z) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    kpPauliRate z p < 1 ↔
      4 * p * (1 - p) <
        ((((z - 1 : ℕ) : ℝ))⁻¹) ^ 2 * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (2 * (z - 2)) := by
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz_sub : ((z - 1 : ℕ) : ℝ) - ((z - 2 : ℕ) : ℝ) = 1 := by
    have : (z - 1 : ℕ) = (z - 2) + 1 := by omega
    rw [this]; push_cast; ring
  have h2 : (1 : ℝ) - (((z - 1 : ℕ) : ℝ))⁻¹ = ((z - 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) := by
    field_simp [hz1.ne']; linarith [hz_sub]
  set s : ℝ := (((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2)
  have hs_pos : 0 < s := by dsimp only [s]; rw [h2]; positivity
  have hs_sq : s ^ 2 =
      ((((z - 1 : ℕ) : ℝ))⁻¹) ^ 2 * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (2 * (z - 2)) := by
    dsimp only [s]
    rw [mul_pow, ← pow_mul, mul_comm (z - 2) 2]
  have h4_nonneg : 0 ≤ 4 * p * (1 - p) := by
    have : 0 ≤ 1 - p := sub_nonneg.2 hp1; positivity
  rw [kpPauliRate_eq_div_siteFactor hz, div_lt_one hs_pos, ← hs_sq]
  constructor
  · intro h
    have := mul_self_lt_mul_self (Real.sqrt_nonneg _) h
    rwa [Real.mul_self_sqrt h4_nonneg, ← sq] at this
  · intro h
    have hsq : Real.sqrt (4 * p * (1 - p)) ^ 2 < s ^ 2 := by
      rwa [Real.sq_sqrt h4_nonneg]
    nlinarith [Real.sqrt_nonneg (4 * p * (1 - p)), hs_pos]

theorem kpPauliThreshold_pos {z : ℕ} (hz : 3 ≤ z) : 0 < kpPauliThreshold z := by
  unfold kpPauliThreshold
  have hK : 1 < SimpleGraph.fglK z := one_lt_fglK hz
  have hinv_pos : 0 < (SimpleGraph.fglK z)⁻¹ := inv_pos.2 (by linarith)
  have hinv_lt : (SimpleGraph.fglK z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
  have hsq_pos : 0 < (SimpleGraph.fglK z)⁻¹ ^ 2 := sq_pos_of_pos hinv_pos
  have hlt1 : 1 - (SimpleGraph.fglK z)⁻¹ ^ 2 < 1 := by linarith
  have hsqrt_lt : Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  linarith

theorem kpPauliThreshold_lt_half {z : ℕ} (hz : 3 ≤ z) : kpPauliThreshold z < 1 / 2 := by
  unfold kpPauliThreshold
  have hK : 1 < SimpleGraph.fglK z := one_lt_fglK hz
  have hinv_pos : 0 < (SimpleGraph.fglK z)⁻¹ := inv_pos.2 (by linarith)
  have hinv_lt : (SimpleGraph.fglK z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
  have hsq_lt : (SimpleGraph.fglK z)⁻¹ ^ 2 < 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2) :=
    Real.sqrt_pos.2 (by linarith)
  linarith

/-- `kpPauliThreshold z` solves Kovalev–Pryadko Theorem 2's equation
`4 p₁ (1 - p₁) = p₀² (1 - p₀)^{2(z - 2)}` (`p₀ = (z - 1)⁻¹`) identically. -/
theorem four_mul_kpPauliThreshold_mul_one_sub {z : ℕ} (hz : 3 ≤ z) :
    4 * kpPauliThreshold z * (1 - kpPauliThreshold z) =
      ((((z - 1 : ℕ) : ℝ))⁻¹) ^ 2 * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (2 * (z - 2)) := by
  have hK : 1 < SimpleGraph.fglK z := one_lt_fglK hz
  have hinv_pos : 0 < (SimpleGraph.fglK z)⁻¹ := inv_pos.2 (by linarith)
  have hinv_lt : (SimpleGraph.fglK z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
  have hsub_nonneg : 0 ≤ 1 - (SimpleGraph.fglK z)⁻¹ ^ 2 := by nlinarith
  have hfac : (SimpleGraph.fglK z)⁻¹ =
      (((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2) := by
    have hmul := fglK_mul_siteFactor hz
    have hK0 : SimpleGraph.fglK z ≠ 0 := (by linarith)
    calc (SimpleGraph.fglK z)⁻¹
        = (SimpleGraph.fglK z)⁻¹ *
            (SimpleGraph.fglK z *
              ((((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2))) := by
          rw [hmul, mul_one]
      _ = (((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
  unfold kpPauliThreshold
  calc 4 * ((1 - Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2)) / 2) *
          (1 - (1 - Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2)) / 2)
      = 1 - Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2) ^ 2 := by ring
    _ = (SimpleGraph.fglK z)⁻¹ ^ 2 := by rw [Real.sq_sqrt hsub_nonneg]; ring
    _ = ((((z - 1 : ℕ) : ℝ))⁻¹) ^ 2 * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (2 * (z - 2)) := by
        rw [hfac, mul_pow, ← pow_mul, mul_comm (z - 2) 2]

/-- On `[0, 1 / 2]`, `kpPauliRate z p < 1 ↔ p < kpPauliThreshold z`. -/
theorem kpPauliRate_lt_one_iff_lt_kpPauliThreshold {z : ℕ} (hz : 3 ≤ z) {p : ℝ}
    (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) :
    kpPauliRate z p < 1 ↔ p < kpPauliThreshold z := by
  have hK : 1 < SimpleGraph.fglK z := one_lt_fglK hz
  have hinv_pos : 0 < (SimpleGraph.fglK z)⁻¹ := inv_pos.2 (by linarith)
  have hinv_lt : (SimpleGraph.fglK z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
  have hsub_nonneg : 0 ≤ 1 - (SimpleGraph.fglK z)⁻¹ ^ 2 := by nlinarith
  rw [kpPauliRate_lt_one_iff hz hp0 (by linarith), ← four_mul_kpPauliThreshold_mul_one_sub hz]
  have h1 : 4 * p * (1 - p) = 1 - (1 - 2 * p) ^ 2 := by ring
  have h2 : 4 * kpPauliThreshold z * (1 - kpPauliThreshold z) =
      1 - (1 - 2 * kpPauliThreshold z) ^ 2 := by ring
  rw [h1, h2]
  have hp_ge : 0 ≤ 1 - 2 * p := by linarith
  have hth_ge : 0 ≤ 1 - 2 * kpPauliThreshold z := by
    have := kpPauliThreshold_lt_half hz; linarith
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Strict improvement over Peierls' threshold `(2 e z)⁻²` for every `z ≥ 3`. -/
theorem peierlsThreshold_lt_kpPauliThreshold {z : ℕ} (hz : 3 ≤ z) :
    ConstantOverhead.peierlsThreshold z < kpPauliThreshold z := by
  have hK_pos : 0 < SimpleGraph.fglK z := SimpleGraph.fglK_pos hz
  have hK_gt : 1 < SimpleGraph.fglK z := one_lt_fglK hz
  have hK_lt : SimpleGraph.fglK z < Real.exp 1 * (z : ℝ) := SimpleGraph.fglK_lt_exp_mul hz
  have hinv_pos : 0 < (SimpleGraph.fglK z)⁻¹ := inv_pos.2 hK_pos
  have hinv_lt : (SimpleGraph.fglK z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK_gt
  have hsub_pos : 0 < 1 - (SimpleGraph.fglK z)⁻¹ ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; nlinarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2) := Real.sqrt_nonneg _
  have hprod : (1 - Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2)) *
      (1 + Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2)) = (SimpleGraph.fglK z)⁻¹ ^ 2 := by
    have hsq : Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2) ^ 2 = 1 - (SimpleGraph.fglK z)⁻¹ ^ 2 :=
      Real.sq_sqrt hsub_pos.le
    nlinarith
  have hkp_gt : (SimpleGraph.fglK z)⁻¹ ^ 2 / 4 < kpPauliThreshold z := by
    unfold kpPauliThreshold
    have hden_pos : 0 < 1 + Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2) := by linarith
    have hden_lt : 1 + Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2) < 2 := by linarith
    have h1 : (SimpleGraph.fglK z)⁻¹ ^ 2 / 4 <
        (SimpleGraph.fglK z)⁻¹ ^ 2 / (2 * (1 + Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2))) := by
      exact div_lt_div_of_pos_left (sq_pos_of_pos hinv_pos) (by positivity) (by linarith)
    have h2 : (SimpleGraph.fglK z)⁻¹ ^ 2 / (2 * (1 + Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2))) =
        (1 - Real.sqrt (1 - (SimpleGraph.fglK z)⁻¹ ^ 2)) / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      linarith [hprod]
    linarith
  have hez_pos : 0 < Real.exp 1 * (z : ℝ) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  have hinv_gt : (Real.exp 1 * (z : ℝ))⁻¹ < (SimpleGraph.fglK z)⁻¹ :=
    inv_strictAnti₀ hK_pos hK_lt
  have hpeierls_eq :
      ConstantOverhead.peierlsThreshold z = ((Real.exp 1 * (z : ℝ))⁻¹) ^ 2 / 4 := by
    unfold ConstantOverhead.peierlsThreshold
    rw [mul_assoc, mul_inv, mul_pow]
    ring
  rw [hpeierls_eq]
  have hsq_lt : ((Real.exp 1 * (z : ℝ))⁻¹) ^ 2 < (SimpleGraph.fglK z)⁻¹ ^ 2 := by
    nlinarith [inv_pos.2 hez_pos]
  linarith

end KPThreshold

/-! ### Part 2: Sharp i.i.d. threshold for cluster-halving and minimum-weight decoders -/

namespace Decoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

open scoped Classical in
/-- **Kovalev–Pryadko Theorem 2 (cluster-halving form)**: for any binary distance problem `P` of
distance at least `d ≥ 1` and max adjacency degree `≤ z` (`3 ≤ z`), any cluster-halving decoder
`dec`, and any i.i.d. error rate `0 ≤ p ≤ 1 / 2` below the sharp threshold
`4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)}` (`p₀ = (z - 1)⁻¹`, equivalently `kpPauliRate z p < 1`),
the logical decoding failure probability is at most
`|ι| / ((z - 2) (1 - kpPauliRate z p)) * kpPauliRate z p ^ d`. -/
theorem IsClusterHalving.prob_logicalFail_iid_le_kp {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    (hr : kpPauliRate z p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight (fun _ => p) Φ ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p)) *
        kpPauliRate z p ^ d := by
  have hp1 : p ≤ 1 := by linarith
  have hsub : (univ.filter fun Φ : Finset ι =>
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ⊆
      univ.filter fun Φ : Finset ι => d ≤ P.adjGraph.maxConnAlpha (1 / 2) Φ := by
    intro Φ hΦ
    have hfail := (mem_filter.mp hΦ).2
    obtain ⟨C, hCd, hCconn, hChalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hd hfail
    rw [F2.support_indicator] at hChalf
    have halpha : IsAlphaSubset (1 / 2 : ℝ) Φ C := by
      unfold IsAlphaSubset
      have hreal : (C.card : ℝ) ≤ 2 * ((C ∩ Φ).card : ℝ) := by exact_mod_cast hChalf
      linarith
    exact mem_filter.mpr ⟨mem_univ Φ,
      (P.adjGraph.le_maxConnAlpha_iff (1 / 2) Φ hd1).mpr ⟨C, hCd, hCconn, halpha⟩⟩
  have hr' : SimpleGraph.fglK z * iidAlphaRate (1 / 2) p < 1 := by
    rwa [← kpPauliRate_eq_fglK_mul_iidAlphaRate z hp0 hp1]
  calc ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
          faultWeight (fun _ => p) Φ
      ≤ ∑ Φ with d ≤ P.adjGraph.maxConnAlpha (1 / 2) Φ, faultWeight (fun _ => p) Φ :=
        sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ =>
          faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ
    _ ≤ (Fintype.card ι : ℝ) /
          (((z - 2 : ℕ) : ℝ) * (1 - SimpleGraph.fglK z * iidAlphaRate (1 / 2) p)) *
          (SimpleGraph.fglK z * iidAlphaRate (1 / 2) p) ^ d :=
        P.adjGraph.prob_maxConnAlpha_ge_le_iid hz hΔ hd1 (by norm_num) (by norm_num) hp0 hp2 hr'
    _ = (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p)) *
          kpPauliRate z p ^ d := by
        rw [← kpPauliRate_eq_fglK_mul_iidAlphaRate z hp0 hp1]

open scoped Classical in
/-- Minimum-weight specialization of `IsClusterHalving.prob_logicalFail_iid_le_kp`. -/
theorem IsMinWeight.prob_logicalFail_iid_le_kp {dec : Decoder P} (hmin : dec.IsMinWeight)
    {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    (hr : kpPauliRate z p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight (fun _ => p) Φ ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p)) *
        kpPauliRate z p ^ d :=
  hmin.isClusterHalving.prob_logicalFail_iid_le_kp hz hΔ hd hd1 hp0 hp2 hr

/-! ### Part 3: Maximum-Likelihood (ML) decoder optimality and KP Theorem 2 for ML decoding -/

/-- A decoder `dec` for `P` is **maximum-likelihood (ML)** with respect to a fault-set weight
function `w : Finset ι → ℝ` if it is consistent and, for every valid syndrome `s = P.H *ᵥ c`,
the logical coset selected by `dec.decode s` maximizes total `w`-weight among all consistent
cosets for syndrome `s`. -/
def IsML (dec : Decoder P) (w : Finset ι → ℝ) : Prop :=
  dec.IsConsistent ∧
    ∀ (s : Con → F2) (c : ι → F2), P.H *ᵥ c = s →
      ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + c) = 0, w Φ ≤
        ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + dec.decode s) = 0, w Φ

/-- Canonical maximum-likelihood decoder for `P` under fault-set weights `w`. -/
noncomputable def _root_.DistProblem.mlDecoder (P : DistProblem Con Obs ι) (w : Finset ι → ℝ) :
    Decoder P where
  decode s :=
    open Classical in
    if hs : (univ.filter fun c : ι → F2 => P.H *ᵥ c = s).Nonempty then
      Classical.choose <|
        Finset.exists_max_image (univ.filter fun c : ι → F2 => P.H *ᵥ c = s)
          (fun c => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + c) = 0, w Φ) hs
    else
      0

/-- The canonical `P.mlDecoder w` satisfies `Decoder.IsML w`. -/
theorem _root_.DistProblem.isML_mlDecoder (P : DistProblem Con Obs ι) (w : Finset ι → ℝ) :
    (P.mlDecoder w).IsML w := by
  classical
  constructor
  · intro f
    have hs : (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f).Nonempty :=
      ⟨f, mem_filter.mpr ⟨mem_univ f, rfl⟩⟩
    change P.H *ᵥ (if hs' : (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f).Nonempty then
        Classical.choose (Finset.exists_max_image _ _ hs') else 0) = P.H *ᵥ f
    simp only [hs, ↓reduceDIte]
    exact (mem_filter.mp (Classical.choose_spec
      (Finset.exists_max_image (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f)
        (fun c => ∑ Φ with P.H *ᵥ F2.indicator Φ = P.H *ᵥ f ∧
          P.L *ᵥ (F2.indicator Φ + c) = 0, w Φ) hs)).1).2
  · intro s c hc
    have hs : (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s).Nonempty :=
      ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩
    have hspec := Classical.choose_spec
      (Finset.exists_max_image (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s)
        (fun c' => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧
          P.L *ᵥ (F2.indicator Φ + c') = 0, w Φ) hs)
    have hdec : (P.mlDecoder w).decode s = Classical.choose
        (Finset.exists_max_image (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s)
          (fun c' => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧
            P.L *ᵥ (F2.indicator Φ + c') = 0, w Φ) hs) := by
      change (if hs' : (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s).Nonempty then _ else 0) = _
      simp only [hs, ↓reduceDIte]
    rw [hdec]
    exact hspec.2 c (mem_filter.mpr ⟨mem_univ c, hc⟩)

open scoped Classical in
/-- **ML decoder optimality**: for any weight function `w : Finset ι → ℝ`, any ML decoder `dec`
has logical failure weight at most that of every consistent decoder `dec'`. -/
theorem IsML.prob_logicalFail_le {dec dec' : Decoder P} {w : Finset ι → ℝ}
    (hml : dec.IsML w) (hcons : dec'.IsConsistent) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec'.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ := by
  have hsplit : ∀ (d : Decoder P),
      (∑ Φ with P.L *ᵥ (F2.indicator Φ + d.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ) =
        ∑ s : Con → F2,
          ((∑ Φ with P.H *ᵥ F2.indicator Φ = s, w Φ) -
           ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + d.decode s) = 0, w Φ) := by
    intro d
    rw [← sum_fiberwise_of_maps_to (g := fun Φ : Finset ι => P.H *ᵥ F2.indicator Φ)
      (t := (univ : Finset (Con → F2))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun s _ => ?_
    have hpart := sum_filter_add_sum_filter_not
      (univ.filter fun Φ : Finset ι => P.H *ᵥ F2.indicator Φ = s)
      (fun Φ : Finset ι => P.L *ᵥ (F2.indicator Φ + d.decode s) = 0) w
    have h1 : (univ.filter fun Φ : Finset ι =>
          P.L *ᵥ (F2.indicator Φ + d.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0).filter
          (fun Φ => P.H *ᵥ F2.indicator Φ = s) =
        (univ.filter fun Φ : Finset ι => P.H *ᵥ F2.indicator Φ = s).filter
          (fun Φ => ¬ P.L *ᵥ (F2.indicator Φ + d.decode s) = 0) := by
      ext Φ
      simp only [mem_filter, mem_univ, true_and, ne_eq]
      constructor
      · rintro ⟨hne, hs⟩; exact ⟨hs, by rwa [hs] at hne⟩
      · rintro ⟨hs, hne⟩; exact ⟨by rwa [hs], hs⟩
    have h2 : (univ.filter fun Φ : Finset ι => P.H *ᵥ F2.indicator Φ = s).filter
          (fun Φ => P.L *ᵥ (F2.indicator Φ + d.decode s) = 0) =
        univ.filter fun Φ : Finset ι =>
          P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + d.decode s) = 0 := by
      ext Φ; simp [mem_filter]
    rw [h1, ← h2]
    linarith
  rw [hsplit dec, hsplit dec']
  refine sum_le_sum fun s _ => ?_
  by_cases hs : ∃ f : ι → F2, P.H *ᵥ f = s
  · obtain ⟨f, rfl⟩ := hs
    have hle := hml.2 (P.H *ᵥ f) (dec'.decode (P.H *ᵥ f)) (hcons f)
    linarith
  · have hzero : ∀ (d : Decoder P),
        (∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + d.decode s) = 0, w Φ) = 0 :=
      fun d => sum_eq_zero fun Φ hΦ => absurd ⟨F2.indicator Φ, (mem_filter.mp hΦ).2.1⟩ hs
    rw [hzero dec, hzero dec']

open scoped Classical in
/-- **Kovalev–Pryadko Theorem 2 (maximum-likelihood decoding)**: for any binary distance problem
`P` of distance `≥ d ≥ 1` and max adjacency degree `≤ z` (`3 ≤ z`), any maximum-likelihood decoder
`dec` under i.i.d. noise of rate `p ∈ [0, 1 / 2]` with `4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)}`
(`p₀ = (z - 1)⁻¹`, equivalently `kpPauliRate z p < 1`) has logical failure probability at most
`|ι| / ((z - 2) (1 - kpPauliRate z p)) * kpPauliRate z p ^ d`. -/
theorem IsML.prob_logicalFail_iid_le_kp {dec : Decoder P} {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate z p < 1)
    (hml : dec.IsML (faultWeight (fun _ => p))) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight (fun _ => p) Φ ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p)) *
        kpPauliRate z p ^ d :=
  (hml.prob_logicalFail_le P.isMinWeight_minWeightDecoder.1).trans
    (P.isMinWeight_minWeightDecoder.prob_logicalFail_iid_le_kp hz hΔ hd hd1 hp0 hp2 hr)

end Decoder

/-! ### Part 4: Depolarizing noise on `(r, c)`-LDPC CSS codes and joint symplectic ML decoding -/

section Depolarizing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-qubit depolarizing probability `(1 - p) I + (p / 3) X + (p / 3) Y + (p / 3) Z`. -/
noncomputable def depolSite (p : ℝ) (a b : F2) : ℝ :=
  if a = 0 ∧ b = 0 then 1 - p else p / 3

/-- Product depolarizing distribution on `Symp ι F2` with total single-qubit error probability
`p`. -/
noncomputable def depolWeight (p : ℝ) (e : Symp ι F2) : ℝ :=
  ∏ i : ι, depolSite p (Symp.x e i) (Symp.z e i)

theorem depolSite_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : F2) :
    0 ≤ depolSite p a b := by
  unfold depolSite
  split_ifs <;> linarith

omit [DecidableEq ι] in
theorem depolWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : Symp ι F2) :
    0 ≤ depolWeight p e :=
  prod_nonneg fun i _ => depolSite_nonneg hp0 hp1 (Symp.x e i) (Symp.z e i)

theorem sum_depolSite_snd (p : ℝ) (a : F2) :
    ∑ b : F2, depolSite p a b = if a = 0 then 1 - 2 * p / 3 else 2 * p / 3 := by
  have hF2 : ∀ x : F2, x = 0 ∨ x = 1 := fun x =>
    if hx : x = 0 then Or.inl hx else Or.inr (F2.eq_one_of_ne_zero hx)
  rw [Fintype.sum_eq_add (0 : F2) 1 zero_ne_one
    (fun x hx => absurd (F2.eq_one_of_ne_zero hx.1) hx.2)]
  rcases hF2 a with rfl | rfl <;> simp [depolSite] <;> ring

theorem sum_depolSite_fst (p : ℝ) (b : F2) :
    ∑ a : F2, depolSite p a b = if b = 0 then 1 - 2 * p / 3 else 2 * p / 3 := by
  have hF2 : ∀ x : F2, x = 0 ∨ x = 1 := fun x =>
    if hx : x = 0 then Or.inl hx else Or.inr (F2.eq_one_of_ne_zero hx)
  rw [Fintype.sum_eq_add (0 : F2) 1 zero_ne_one
    (fun x hx => absurd (F2.eq_one_of_ne_zero hx.1) hx.2)]
  rcases hF2 b with rfl | rfl <;> simp [depolSite] <;> ring

/-- Exact `X`-marginal of the i.i.d. depolarizing law: each qubit experiences an `X`-component
error independently with probability `2 p / 3`. -/
theorem sum_depolWeight_x_marginal (p : ℝ) (x : ι → F2) :
    ∑ e : Symp ι F2 with Symp.x e = x, depolWeight p e =
      faultWeight (fun _ => 2 * p / 3) (F2.support x) := by
  have hbij : (∑ e : Symp ι F2 with Symp.x e = x, depolWeight p e) =
      ∑ z : ι → F2, ∏ i : ι, depolSite p (x i) (z i) := by
    refine Finset.sum_bij (fun e _ => Symp.z e) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro e₁ he₁ e₂ he₂ hz
      exact Symp.ext_xz ((mem_filter.mp he₁).2.trans (mem_filter.mp he₂).2.symm) hz
    · intro z _
      exact ⟨Symp.mk x z, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    · intro e he
      unfold depolWeight
      rw [(mem_filter.mp he).2]
  rw [hbij, ← Fintype.prod_sum, faultWeight_eq_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_depolSite_snd]
  by_cases hi : i ∈ F2.support x
  · have hne : x i ≠ 0 := F2.mem_support.1 hi
    simp [hi, hne]
  · have h0 : x i = 0 := not_not.1 (F2.mem_support.not.1 hi)
    simp [hi, h0]

/-- Exact `Z`-marginal of the i.i.d. depolarizing law: each qubit experiences a `Z`-component
error independently with probability `2 p / 3`. -/
theorem sum_depolWeight_z_marginal (p : ℝ) (z : ι → F2) :
    ∑ e : Symp ι F2 with Symp.z e = z, depolWeight p e =
      faultWeight (fun _ => 2 * p / 3) (F2.support z) := by
  have hbij : (∑ e : Symp ι F2 with Symp.z e = z, depolWeight p e) =
      ∑ x : ι → F2, ∏ i : ι, depolSite p (x i) (z i) := by
    refine Finset.sum_bij (fun e _ => Symp.x e) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro e₁ he₁ e₂ he₂ hx
      exact Symp.ext_xz hx ((mem_filter.mp he₁).2.trans (mem_filter.mp he₂).2.symm)
    · intro x _
      exact ⟨Symp.mk x z, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    · intro e he
      unfold depolWeight
      rw [(mem_filter.mp he).2]
  rw [hbij, ← Fintype.prod_sum (fun i a => depolSite p a (z i)), faultWeight_eq_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_depolSite_fst]
  by_cases hi : i ∈ F2.support z
  · have hne : z i ≠ 0 := F2.mem_support.1 hi
    simp [hi, hne]
  · have h0 : z i = 0 := not_not.1 (F2.mem_support.not.1 hi)
    simp [hi, h0]

theorem sum_depolWeight (p : ℝ) : ∑ e : Symp ι F2, depolWeight p e = 1 := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun e : Symp ι F2 => Symp.x e)
    (t := (univ : Finset (ι → F2))) (fun _ _ => mem_univ _)]
  have hfib : ∀ x : ι → F2,
      (∑ e ∈ univ.filter fun e : Symp ι F2 => Symp.x e = x, depolWeight p e) =
        faultWeight (fun _ => 2 * p / 3) (F2.support x) :=
    fun x => sum_depolWeight_x_marginal p x
  simp_rw [hfib]
  have hbij : (∑ x : ι → F2, faultWeight (fun _ => 2 * p / 3) (F2.support x)) =
      ∑ Φ : Finset ι, faultWeight (fun _ => 2 * p / 3) Φ := by
    refine Finset.sum_bij (fun x _ => F2.support x) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro x₁ _ x₂ _ hEq
      funext i
      have hiff : i ∈ F2.support x₁ ↔ i ∈ F2.support x₂ := by rw [hEq]
      by_cases h1 : x₁ i = 0
      · have h2 : x₂ i = 0 := not_not.1 (F2.mem_support.not.1 (hiff.not.1 (by simp [h1])))
        rw [h1, h2]
      · have h2 : x₂ i ≠ 0 := F2.mem_support.1 (hiff.1 (F2.mem_support.2 h1))
        rw [F2.eq_one_of_ne_zero h1, F2.eq_one_of_ne_zero h2]
    · intro Φ _
      exact ⟨F2.indicator Φ, mem_univ _, F2.support_indicator Φ⟩
    · intro _ _; rfl
  rw [hbij, sum_faultWeight]

end Depolarizing

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- Sharp `(r, c)`-LDPC CSS `X`-sector Pauli threshold (`kpPauliRate ((r - 1) c) p < 1`)
for any cluster-halving decoder. -/
theorem prob_xLogicalFail_iid_le_of_ldpc_kp {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : Decoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1) :
    ∑ Φ with F2.indicator Φ + dec.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X,
        faultWeight (fun _ => p) Φ ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) p)) *
        kpPauliRate ((r - 1) * c) p ^ d := by
  have hEq : (univ.filter fun Φ : Finset ι =>
        F2.indicator Φ + dec.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X) =
      univ.filter fun Φ : Finset ι =>
        (C.xDistProblem HZ).L *ᵥ
          (F2.indicator Φ + dec.decode ((C.xDistProblem HZ).H *ᵥ F2.indicator Φ)) ≠ 0 := by
    ext Φ
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hEq]
  exact hdec.prob_logicalFail_iid_le_kp hrc ((C.xDistProblem HZ).degree_adjGraph_le hrow hcol)
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 hp0 hp2 hr

open scoped Classical in
/-- Sharp `(r, c)`-LDPC CSS `Z`-sector Pauli threshold (`kpPauliRate ((r - 1) c) p < 1`)
for any cluster-halving decoder. -/
theorem prob_zLogicalFail_iid_le_of_ldpc_kp {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : Decoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1) :
    ∑ Φ with F2.indicator Φ + dec.decode (HX *ᵥ F2.indicator Φ) ∉ C.C_Z,
        faultWeight (fun _ => p) Φ ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) p)) *
        kpPauliRate ((r - 1) * c) p ^ d :=
  C.dual.prob_xLogicalFail_iid_le_of_ldpc_kp hX hdec hrow hcol hrc hd hd1 hp0 hp2 hr

open scoped Classical in
/-- Sharp `(r, c)`-LDPC CSS `X`-sector Pauli threshold for any maximum-likelihood decoder. -/
theorem prob_xLogicalFail_ml_iid_le_of_ldpc_kp {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : Decoder (C.xDistProblem HZ)} {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1)
    (hml : dec.IsML (faultWeight (fun _ => p))) :
    ∑ Φ with F2.indicator Φ + dec.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X,
        faultWeight (fun _ => p) Φ ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) p)) *
        kpPauliRate ((r - 1) * c) p ^ d := by
  have hEq : (univ.filter fun Φ : Finset ι =>
        F2.indicator Φ + dec.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X) =
      univ.filter fun Φ : Finset ι =>
        (C.xDistProblem HZ).L *ᵥ
          (F2.indicator Φ + dec.decode ((C.xDistProblem HZ).H *ᵥ F2.indicator Φ)) ≠ 0 := by
    ext Φ
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hEq]
  exact hml.prob_logicalFail_iid_le_kp hrc ((C.xDistProblem HZ).degree_adjGraph_le hrow hcol)
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 hp0 hp2 hr

open scoped Classical in
/-- Sharp `(r, c)`-LDPC CSS `Z`-sector Pauli threshold for any maximum-likelihood decoder. -/
theorem prob_zLogicalFail_ml_iid_le_of_ldpc_kp {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : Decoder (C.zDistProblem HX)} {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1)
    (hml : dec.IsML (faultWeight (fun _ => p))) :
    ∑ Φ with F2.indicator Φ + dec.decode (HX *ᵥ F2.indicator Φ) ∉ C.C_Z,
        faultWeight (fun _ => p) Φ ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) p)) *
        kpPauliRate ((r - 1) * c) p ^ d :=
  C.dual.prob_xLogicalFail_ml_iid_le_of_ldpc_kp hX hrow hcol hrc hd hd1 hp0 hp2 hr hml

/-- Helper: lifting an `X`-sector event under `depolWeight p` to
`faultWeight (fun _ => 2 p / 3)`. -/
private theorem sum_depolWeight_x_event (p : ℝ) (P : (ι → F2) → Prop) [DecidablePred P] :
    ∑ e : Symp ι F2 with P (Symp.x e), depolWeight p e =
      ∑ Φ : Finset ι with P (F2.indicator Φ), faultWeight (fun _ => 2 * p / 3) Φ := by
  rw [← sum_fiberwise_of_maps_to (g := fun e : Symp ι F2 => Symp.x e)
    (t := univ.filter P) (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)]
  have hfib : ∀ x ∈ univ.filter P,
      (∑ e ∈ (univ.filter fun e : Symp ι F2 => P (Symp.x e)).filter (fun e => Symp.x e = x),
          depolWeight p e) =
        faultWeight (fun _ => 2 * p / 3) (F2.support x) := fun x hx => by
    have hfilt : (univ.filter fun e : Symp ι F2 => P (Symp.x e)).filter (fun e => Symp.x e = x) =
        univ.filter fun e : Symp ι F2 => Symp.x e = x := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.mp hx).2, h⟩⟩
    rw [hfilt]
    exact sum_depolWeight_x_marginal p x
  rw [sum_congr rfl hfib]
  refine Finset.sum_bij (fun x _ => F2.support x) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hEq : F2.indicator (F2.support x) = x := by
      funext i
      by_cases hi : x i = 0
      · simp [hi]
      · simp [F2.eq_one_of_ne_zero hi]
    rw [hEq]
    exact (mem_filter.mp hx).2
  · intro x₁ _ x₂ _ hEq
    funext i
    have hiff : i ∈ F2.support x₁ ↔ i ∈ F2.support x₂ := by rw [hEq]
    by_cases h1 : x₁ i = 0
    · have h2 : x₂ i = 0 := not_not.1 (F2.mem_support.not.1 (hiff.not.1 (by simp [h1])))
      rw [h1, h2]
    · have h2 : x₂ i ≠ 0 := F2.mem_support.1 (hiff.1 (F2.mem_support.2 h1))
      rw [F2.eq_one_of_ne_zero h1, F2.eq_one_of_ne_zero h2]
  · intro Φ hΦ
    exact ⟨F2.indicator Φ, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2⟩,
      F2.support_indicator Φ⟩
  · intro _ _; rfl

/-- Helper: lifting a `Z`-sector event under `depolWeight p` to
`faultWeight (fun _ => 2 p / 3)`. -/
private theorem sum_depolWeight_z_event (p : ℝ) (P : (ι → F2) → Prop) [DecidablePred P] :
    ∑ e : Symp ι F2 with P (Symp.z e), depolWeight p e =
      ∑ Φ : Finset ι with P (F2.indicator Φ), faultWeight (fun _ => 2 * p / 3) Φ := by
  rw [← sum_fiberwise_of_maps_to (g := fun e : Symp ι F2 => Symp.z e)
    (t := univ.filter P) (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)]
  have hfib : ∀ z ∈ univ.filter P,
      (∑ e ∈ (univ.filter fun e : Symp ι F2 => P (Symp.z e)).filter (fun e => Symp.z e = z),
          depolWeight p e) =
        faultWeight (fun _ => 2 * p / 3) (F2.support z) := fun z hz => by
    have hfilt : (univ.filter fun e : Symp ι F2 => P (Symp.z e)).filter (fun e => Symp.z e = z) =
        univ.filter fun e : Symp ι F2 => Symp.z e = z := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.mp hz).2, h⟩⟩
    rw [hfilt]
    exact sum_depolWeight_z_marginal p z
  rw [sum_congr rfl hfib]
  refine Finset.sum_bij (fun z _ => F2.support z) ?_ ?_ ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hEq : F2.indicator (F2.support z) = z := by
      funext i
      by_cases hi : z i = 0
      · simp [hi]
      · simp [F2.eq_one_of_ne_zero hi]
    rw [hEq]
    exact (mem_filter.mp hz).2
  · intro z₁ _ z₂ _ hEq
    funext i
    have hiff : i ∈ F2.support z₁ ↔ i ∈ F2.support z₂ := by rw [hEq]
    by_cases h1 : z₁ i = 0
    · have h2 : z₂ i = 0 := not_not.1 (F2.mem_support.not.1 (hiff.not.1 (by simp [h1])))
      rw [h1, h2]
    · have h2 : z₂ i ≠ 0 := F2.mem_support.1 (hiff.1 (F2.mem_support.2 h1))
      rw [F2.eq_one_of_ne_zero h1, F2.eq_one_of_ne_zero h2]
  · intro Φ hΦ
    exact ⟨F2.indicator Φ, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2⟩,
      F2.support_indicator Φ⟩
  · intro _ _; rfl

open scoped Classical in
/-- **Kovalev–Pryadko Theorem 2 (depolarizing channel on `(r, c)`-LDPC CSS codes)**:
under i.i.d. single-qubit depolarizing noise of total error rate `p ∈ [0, 3 / 4]` with
`4 (2 p / 3) (1 - 2 p / 3) < p₀² (1 - p₀)^{2(z - 2)}` (`z = (r - 1) c ≥ 3`, `p₀ = (z - 1)⁻¹`,
equivalently `kpPauliRate ((r - 1) * c) (2 * p / 3) < 1`), independent `X`/`Z` cluster-halving
decoding fails logically with probability at most
`2 |ι| / ((z - 2) (1 - ρ)) * ρ ^ d` where `ρ = kpPauliRate ((r - 1) * c) (2 * p / 3)`. -/
theorem prob_depolFail_le_of_ldpc_kp {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {decX : Decoder (C.xDistProblem HZ)} (hdecX : decX.IsClusterHalving)
    {decZ : Decoder (C.zDistProblem HX)} (hdecZ : decZ.IsClusterHalving)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : kpPauliRate ((r - 1) * c) (2 * p / 3) < 1) :
    ∑ e : Symp ι F2 with
        e + Symp.mk (decX.decode (HZ *ᵥ Symp.x e)) (decZ.decode (HX *ᵥ Symp.z e)) ∉
          C.toStabCode.hat, depolWeight p e ≤
      2 * (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) (2 * p / 3))) *
        kpPauliRate ((r - 1) * c) (2 * p / 3) ^ d := by
  have hp1 : p ≤ 1 := by linarith
  have hsub :
      (univ.filter fun e : Symp ι F2 =>
        e + Symp.mk (decX.decode (HZ *ᵥ Symp.x e)) (decZ.decode (HX *ᵥ Symp.z e)) ∉
          C.toStabCode.hat) ⊆
      (univ.filter fun e : Symp ι F2 =>
        Symp.x e + decX.decode (HZ *ᵥ Symp.x e) ∉ C.C_X) ∪
      (univ.filter fun e : Symp ι F2 =>
        Symp.z e + decZ.decode (HX *ᵥ Symp.z e) ∉ C.C_Z) := by
    intro e he
    have hnot := (mem_filter.mp he).2
    rw [CSSCode.mem_hat_toStabCode] at hnot
    rcases not_and_or.mp hnot with hx | hz
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ e, hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ e, hz⟩)
  have hXbound := C.prob_xLogicalFail_iid_le_of_ldpc_kp hZ hdecX hrowZ hcolZ hrc hdX hd1
    (by linarith) (by linarith) hr
  have hZbound := C.prob_zLogicalFail_iid_le_of_ldpc_kp hX hdecZ hrowX hcolX hrc hdZ hd1
    (by linarith) (by linarith) hr
  have hunion :
      (∑ e ∈ (univ.filter fun e : Symp ι F2 =>
          Symp.x e + decX.decode (HZ *ᵥ Symp.x e) ∉ C.C_X) ∪
        (univ.filter fun e : Symp ι F2 =>
          Symp.z e + decZ.decode (HX *ᵥ Symp.z e) ∉ C.C_Z), depolWeight p e) ≤
      (∑ e with Symp.x e + decX.decode (HZ *ᵥ Symp.x e) ∉ C.C_X, depolWeight p e) +
      (∑ e with Symp.z e + decZ.decode (HX *ᵥ Symp.z e) ∉ C.C_Z, depolWeight p e) := by
    let SX := univ.filter fun e : Symp ι F2 => Symp.x e + decX.decode (HZ *ᵥ Symp.x e) ∉ C.C_X
    let SZ := univ.filter fun e : Symp ι F2 => Symp.z e + decZ.decode (HX *ᵥ Symp.z e) ∉ C.C_Z
    have h0 : 0 ≤ ∑ e ∈ SX ∩ SZ, depolWeight p e :=
      sum_nonneg fun e _ => depolWeight_nonneg hp0 hp1 e
    have hui := sum_union_inter (s₁ := SX) (s₂ := SZ) (f := depolWeight p)
    linarith
  have hXeq := sum_depolWeight_x_event p (fun x => x + decX.decode (HZ *ᵥ x) ∉ C.C_X)
  have hZeq := sum_depolWeight_z_event p (fun z => z + decZ.decode (HX *ᵥ z) ∉ C.C_Z)
  calc ∑ e : Symp ι F2 with
          e + Symp.mk (decX.decode (HZ *ᵥ Symp.x e)) (decZ.decode (HX *ᵥ Symp.z e)) ∉
            C.toStabCode.hat, depolWeight p e
      ≤ ∑ e ∈ (univ.filter fun e : Symp ι F2 =>
            Symp.x e + decX.decode (HZ *ᵥ Symp.x e) ∉ C.C_X) ∪
          (univ.filter fun e : Symp ι F2 =>
            Symp.z e + decZ.decode (HX *ᵥ Symp.z e) ∉ C.C_Z), depolWeight p e :=
        sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => depolWeight_nonneg hp0 hp1 e
    _ ≤ (∑ e with Symp.x e + decX.decode (HZ *ᵥ Symp.x e) ∉ C.C_X, depolWeight p e) +
        (∑ e with Symp.z e + decZ.decode (HX *ᵥ Symp.z e) ∉ C.C_Z, depolWeight p e) := hunion
    _ = (∑ Φ with F2.indicator Φ + decX.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X,
          faultWeight (fun _ => 2 * p / 3) Φ) +
        (∑ Φ with F2.indicator Φ + decZ.decode (HX *ᵥ F2.indicator Φ) ∉ C.C_Z,
          faultWeight (fun _ => 2 * p / 3) Φ) := by rw [hXeq, hZeq]
    _ ≤ 2 * (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) (2 * p / 3))) *
        kpPauliRate ((r - 1) * c) (2 * p / 3) ^ d := by
        refine (add_le_add hXbound hZbound).trans_eq ?_
        ring

/-! #### Joint symplectic maximum-likelihood decoding on CSS codes -/

/-- A joint CSS syndrome decoder `dec : (ρZ → F2) × (ρX → F2) → Symp ι F2` is consistent with
check matrices `(HX, HZ)` if it reproduces every valid syndrome pair `(HZ *ᵥ e_X, HX *ᵥ e_Z)`. -/
def IsSympConsistent {ρX ρZ : Type*} (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (dec : (ρZ → F2) × (ρX → F2) → Symp ι F2) : Prop :=
  ∀ e : Symp ι F2,
    HZ *ᵥ Symp.x (dec (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e)) = HZ *ᵥ Symp.x e ∧
    HX *ᵥ Symp.z (dec (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e)) = HX *ᵥ Symp.z e

open scoped Classical in
/-- A joint CSS syndrome decoder `dec` is **symplectic maximum-likelihood (ML)** with respect to
Pauli weights `w : Symp ι F2 → ℝ` if it is consistent and, for every valid syndrome pair
`s = (sZ, sX)`, selects a stabilizer coset `c + C.toStabCode.hat` maximizing total `w`-weight. -/
def IsSympML {ρX ρZ : Type*} (C : CSSCode ι) (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (w : Symp ι F2 → ℝ) (dec : (ρZ → F2) × (ρX → F2) → Symp ι F2) : Prop :=
  IsSympConsistent HX HZ dec ∧
    ∀ (sZ : ρZ → F2) (sX : ρX → F2) (c : Symp ι F2),
      HZ *ᵥ Symp.x c = sZ → HX *ᵥ Symp.z c = sX →
      ∑ e : Symp ι F2 with
          HZ *ᵥ Symp.x e = sZ ∧ HX *ᵥ Symp.z e = sX ∧ e + c ∈ C.toStabCode.hat, w e ≤
        ∑ e : Symp ι F2 with
          HZ *ᵥ Symp.x e = sZ ∧ HX *ᵥ Symp.z e = sX ∧
            e + dec (sZ, sX) ∈ C.toStabCode.hat, w e

/-- Canonical joint symplectic ML decoder for a CSS code under Pauli weights `w`. -/
noncomputable def sympMLDecoder {ρX ρZ : Type*} (C : CSSCode ι)
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (w : Symp ι F2 → ℝ) :
    (ρZ → F2) × (ρX → F2) → Symp ι F2 := fun s =>
  open Classical in
  if hs : (univ.filter fun c : Symp ι F2 =>
      HZ *ᵥ Symp.x c = s.1 ∧ HX *ᵥ Symp.z c = s.2).Nonempty then
    Classical.choose <|
      Finset.exists_max_image
        (univ.filter fun c : Symp ι F2 => HZ *ᵥ Symp.x c = s.1 ∧ HX *ᵥ Symp.z c = s.2)
        (fun c => ∑ e : Symp ι F2 with
          HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2 ∧ e + c ∈ C.toStabCode.hat, w e) hs
  else
    0

/-- The canonical `C.sympMLDecoder HX HZ w` satisfies `CSSCode.IsSympML`. -/
theorem isSympML_sympMLDecoder {ρX ρZ : Type*} (C : CSSCode ι)
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (w : Symp ι F2 → ℝ) :
    C.IsSympML HX HZ w (C.sympMLDecoder HX HZ w) := by
  classical
  constructor
  · intro e
    have hs : (univ.filter fun c : Symp ι F2 =>
        HZ *ᵥ Symp.x c = HZ *ᵥ Symp.x e ∧ HX *ᵥ Symp.z c = HX *ᵥ Symp.z e).Nonempty :=
      ⟨e, mem_filter.mpr ⟨mem_univ e, rfl, rfl⟩⟩
    unfold sympMLDecoder
    simp only [hs, ↓reduceDIte]
    exact (mem_filter.mp (Classical.choose_spec
      (Finset.exists_max_image
        (univ.filter fun c : Symp ι F2 =>
          HZ *ᵥ Symp.x c = HZ *ᵥ Symp.x e ∧ HX *ᵥ Symp.z c = HX *ᵥ Symp.z e)
        (fun c => ∑ e' : Symp ι F2 with
          HZ *ᵥ Symp.x e' = HZ *ᵥ Symp.x e ∧ HX *ᵥ Symp.z e' = HX *ᵥ Symp.z e ∧
            e' + c ∈ C.toStabCode.hat, w e') hs)).1).2
  · intro sZ sX c hcZ hcX
    have hs : (univ.filter fun c' : Symp ι F2 =>
        HZ *ᵥ Symp.x c' = sZ ∧ HX *ᵥ Symp.z c' = sX).Nonempty :=
      ⟨c, mem_filter.mpr ⟨mem_univ c, hcZ, hcX⟩⟩
    unfold sympMLDecoder
    simp only [hs, ↓reduceDIte]
    exact (Classical.choose_spec
      (Finset.exists_max_image
        (univ.filter fun c' : Symp ι F2 => HZ *ᵥ Symp.x c' = sZ ∧ HX *ᵥ Symp.z c' = sX)
        (fun c' => ∑ e' : Symp ι F2 with
          HZ *ᵥ Symp.x e' = sZ ∧ HX *ᵥ Symp.z e' = sX ∧
            e' + c' ∈ C.toStabCode.hat, w e') hs)).2
      c (mem_filter.mpr ⟨mem_univ c, hcZ, hcX⟩)

open scoped Classical in
/-- Joint symplectic ML optimality over every consistent CSS syndrome decoder `dec'`. -/
theorem IsSympML.prob_fail_le {ρX ρZ : Type*} [Finite ρX] [Finite ρZ] {C : CSSCode ι}
    {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} {w : Symp ι F2 → ℝ}
    {dec dec' : (ρZ → F2) × (ρX → F2) → Symp ι F2}
    (hml : C.IsSympML HX HZ w dec) (hcons : IsSympConsistent HX HZ dec') :
    ∑ e : Symp ι F2 with e + dec (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) ∉ C.toStabCode.hat, w e ≤
      ∑ e : Symp ι F2 with e + dec' (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) ∉ C.toStabCode.hat, w e := by
  let _ : Fintype ρX := Fintype.ofFinite ρX
  let _ : Fintype ρZ := Fintype.ofFinite ρZ
  have hsplit : ∀ (d : (ρZ → F2) × (ρX → F2) → Symp ι F2),
      (∑ e : Symp ι F2 with e + d (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) ∉ C.toStabCode.hat, w e) =
        ∑ s : (ρZ → F2) × (ρX → F2),
          ((∑ e : Symp ι F2 with HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2, w e) -
           ∑ e : Symp ι F2 with
             HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2 ∧ e + d s ∈ C.toStabCode.hat, w e) := by
    intro d
    rw [← sum_fiberwise_of_maps_to
      (g := fun e : Symp ι F2 => (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e))
      (t := (univ : Finset ((ρZ → F2) × (ρX → F2)))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun s _ => ?_
    have hpart := sum_filter_add_sum_filter_not
      (univ.filter fun e : Symp ι F2 => HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2)
      (fun e : Symp ι F2 => e + d s ∈ C.toStabCode.hat) w
    have h1 : (univ.filter fun e : Symp ι F2 =>
          e + d (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) ∉ C.toStabCode.hat).filter
          (fun e => (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) = s) =
        (univ.filter fun e : Symp ι F2 => HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2).filter
          (fun e => ¬ e + d s ∈ C.toStabCode.hat) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
      constructor
      · rintro ⟨hnot, h1, h2⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        have hs : (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) = s := Prod.ext h1 h2
        rwa [hs] at hnot
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        have hs : (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) = s := Prod.ext h1 h2
        exact ⟨by rwa [hs], h1, h2⟩
    have h2 : (univ.filter fun e : Symp ι F2 => HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2).filter
          (fun e => e + d s ∈ C.toStabCode.hat) =
        univ.filter fun e : Symp ι F2 =>
          HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2 ∧ e + d s ∈ C.toStabCode.hat := by
      ext e; simp [mem_filter, and_assoc]
    rw [h1, ← h2]
    linarith
  rw [hsplit dec, hsplit dec']
  refine sum_le_sum fun s _ => ?_
  by_cases hs : ∃ e : Symp ι F2, HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2
  · obtain ⟨e, heZ, heX⟩ := hs
    have hce := hcons e
    rw [heZ, heX] at hce
    have hle := hml.2 s.1 s.2 (dec' s) hce.1 hce.2
    simp only [Prod.mk.eta] at hle
    exact sub_le_sub_left (by convert hle) _
  · have hzero : ∀ (d : (ρZ → F2) × (ρX → F2) → Symp ι F2),
        (∑ e : Symp ι F2 with
          HZ *ᵥ Symp.x e = s.1 ∧ HX *ᵥ Symp.z e = s.2 ∧ e + d s ∈ C.toStabCode.hat, w e) = 0 :=
      fun d => sum_eq_zero fun e he =>
        absurd ⟨e, (mem_filter.mp he).2.1, (mem_filter.mp he).2.2.1⟩ hs
    rw [hzero dec, hzero dec']

open scoped Classical in
/-- **Kovalev–Pryadko Theorem 2 (full joint symplectic ML decoding under depolarizing noise)**:
for any `(r, c)`-LDPC CSS code with `z = (r - 1) c ≥ 3` and `X`- and `Z`-distances `≥ d ≥ 1`, any
joint symplectic maximum-likelihood decoder under depolarizing noise `depolWeight p`
(`0 ≤ p ≤ 3 / 4`, `4 (2p/3)(1 - 2p/3) < p₀² (1 - p₀)^{2(z - 2)}`) has logical failure probability
at most `2 |ι| / ((z - 2) (1 - ρ)) * ρ ^ d`, `ρ = kpPauliRate ((r - 1) * c) (2 * p / 3)`. -/
theorem IsSympML.prob_depolFail_le_of_ldpc_kp {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    {C : CSSCode ι}
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : kpPauliRate ((r - 1) * c) (2 * p / 3) < 1)
    {dec : (ρZ → F2) × (ρX → F2) → Symp ι F2} (hml : C.IsSympML HX HZ (depolWeight p) dec) :
    ∑ e : Symp ι F2 with e + dec (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) ∉ C.toStabCode.hat,
        depolWeight p e ≤
      2 * (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) (2 * p / 3))) *
        kpPauliRate ((r - 1) * c) (2 * p / 3) ^ d := by
  let decX := (C.xDistProblem HZ).minWeightDecoder
  let decZ := (C.zDistProblem HX).minWeightDecoder
  let decPair : (ρZ → F2) × (ρX → F2) → Symp ι F2 := fun s =>
    Symp.mk (decX.decode s.1) (decZ.decode s.2)
  have hcons : IsSympConsistent HX HZ decPair := fun e =>
    ⟨(C.xDistProblem HZ).isMinWeight_minWeightDecoder.1 (Symp.x e),
     (C.zDistProblem HX).isMinWeight_minWeightDecoder.1 (Symp.z e)⟩
  refine (hml.prob_fail_le hcons).trans ?_
  exact C.prob_depolFail_le_of_ldpc_kp hX hZ
    (C.xDistProblem HZ).isMinWeight_minWeightDecoder.isClusterHalving
    (C.zDistProblem HX).isMinWeight_minWeightDecoder.isClusterHalving
    hrowX hcolX hrowZ hcolZ hrc hdX hdZ hd1 hp0 hp34 hr

/-! #### Asymptotic Kovalev–Pryadko Theorem 2 for LDPC families -/

open scoped Classical in
/-- **Asymptotic Kovalev–Pryadko Theorem 2**: for any `(r, c)`-LDPC CSS code family with
`z = (r - 1) c ≥ 3` whose distance grows fast enough that `|ι m| * ρ ^ (d m) → 0` for every
`ρ ∈ [0, 1)`, below the sharp depolarizing threshold
`kpPauliRate ((r - 1) * c) (2 * p / 3) < 1` (equivalently
`4 (2 p / 3) (1 - 2 p / 3) < p₀² (1 - p₀)^{2(z - 2)}` at `p₀ = (z - 1)⁻¹`), the logical
failure probability of joint symplectic ML decoding tends to `0`. -/
theorem tendsto_depolMLFail_zero_of_ldpc_kp {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)]
    [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : kpPauliRate ((r - 1) * c) (2 * p / 3) < 1)
    (dec : ∀ m, (ρZF m → F2) × (ρXF m → F2) → Symp (ιF m) F2)
    (hml : ∀ m, (C m).IsSympML (HX m) (HZ m) (depolWeight p) (dec m))
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m => ∑ e : Symp (ιF m) F2 with
          e + dec m (HZ m *ᵥ Symp.x e, HX m *ᵥ Symp.z e) ∉ (C m).toStabCode.hat,
          depolWeight p e)
      Filter.atTop (nhds 0) := by
  let ρ : ℝ := kpPauliRate ((r - 1) * c) (2 * p / 3)
  let K : ℝ := 2 / ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - ρ))
  have hρ0 : 0 ≤ ρ := kpPauliRate_nonneg hrc (2 * p / 3)
  have hupper : Filter.Tendsto (fun m => K * ((Fintype.card (ιF m) : ℝ) * ρ ^ d m))
      Filter.atTop (nhds 0) := by
    simpa using (hgrow ρ hρ0 hr).const_mul K
  refine squeeze_zero (fun m => sum_nonneg fun e _ => depolWeight_nonneg hp0 (by linarith) e)
    (fun m => ?_) hupper
  have h := (hml m).prob_depolFail_le_of_ldpc_kp (hX m) (hZ m) (hrowX m) (hcolX m)
    (hrowZ m) (hcolZ m) hrc (hdX m) (hdZ m) (hd1 m) hp0 hp34 hr
  simpa only [K, ρ, div_mul_eq_mul_div, mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using h

open scoped Classical in
/-- **Superlogarithmic-distance specialization of Kovalev–Pryadko Theorem 2**:
if `d m / log |ι m| → +∞` (in particular for any power-law distance `d_m ≥ c n_m^α`), then below
the sharp depolarizing threshold `kpPauliRate ((r - 1) * c) (2 * p / 3) < 1`, joint symplectic ML
decoding failure tends to `0`. -/
theorem tendsto_depolMLFail_zero_of_superlog_kp {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)]
    [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : kpPauliRate ((r - 1) * c) (2 * p / 3) < 1)
    (dec : ∀ m, (ρZF m → F2) × (ρXF m → F2) → Symp (ιF m) F2)
    (hml : ∀ m, (C m).IsSympML (HX m) (HZ m) (depolWeight p) (dec m))
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ e : Symp (ιF m) F2 with
          e + dec m (HZ m *ᵥ Symp.x e, HX m *ᵥ Symp.z e) ∉ (C m).toStabCode.hat,
          depolWeight p e)
      Filter.atTop (nhds 0) := by
  refine tendsto_depolMLFail_zero_of_ldpc_kp C HX hX HZ hZ d hrowX hcolX hrowZ hcolZ
    hrc hdX hdZ hd1 hp0 hp34 hr dec hml fun ρ hρ0 hρ1 => ?_
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · have hzero : ∀ m, (Fintype.card (ιF m) : ℝ) * (0 : ℝ) ^ d m = 0 := fun m => by
      rw [zero_pow (by have := hd1 m; omega), mul_zero]
    simp only [hzero]
    exact tendsto_const_nhds
  · have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ1
    set α : ℝ := -Real.log ρ
    have hα_pos : 0 < α := neg_pos.2 hlogρ_neg
    have hev : ∀ᶠ m in Filter.atTop,
        (Fintype.card (ιF m) : ℝ) * ρ ^ d m ≤ Real.exp (-(α / 2) * (d m : ℝ)) := by
      have h1 := hsuper.eventually (Filter.eventually_ge_atTop (2 / α))
      filter_upwards [h1] with m hm
      have hn_ge2 : (2 : ℝ) ≤ (Fintype.card (ιF m) : ℝ) := by exact_mod_cast hn m
      have hlogn_pos : 0 < Real.log (Fintype.card (ιF m) : ℝ) := Real.log_pos (by linarith)
      have hdm : 2 / α * Real.log (Fintype.card (ιF m) : ℝ) ≤ (d m : ℝ) :=
        (le_div_iff₀ hlogn_pos).1 hm
      have hlog_le : Real.log (Fintype.card (ιF m) : ℝ) ≤ (α / 2) * (d m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hdm (by positivity : (0 : ℝ) ≤ α / 2)
        have hlhs : α / 2 * (2 / α * Real.log (Fintype.card (ιF m) : ℝ)) =
            Real.log (Fintype.card (ιF m) : ℝ) := by field_simp [hα_pos.ne']
        linarith
      have hpow_eq : (Fintype.card (ιF m) : ℝ) * ρ ^ d m =
          Real.exp (Real.log (Fintype.card (ιF m) : ℝ) - α * (d m : ℝ)) := by
        rw [Real.exp_sub, Real.exp_log (by linarith), show α * (d m : ℝ) = -((d m : ℝ) * Real.log ρ)
          by simp [α]; ring, Real.exp_neg, div_inv_eq_mul, Real.exp_natCast_mul,
          Real.exp_log hρ_pos]
      rw [hpow_eq]
      exact Real.exp_le_exp.2 (by linarith)
    have hupper : Filter.Tendsto (fun m => Real.exp (-(α / 2) * (d m : ℝ)))
        Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun m => -(α / 2) * (d m : ℝ)) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hd_top
      exact Real.tendsto_exp_atBot.comp hneg
    exact squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) hev hupper

end CSSCode
