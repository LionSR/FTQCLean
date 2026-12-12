/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MetricWeyl
import FTQCLean.ForMathlib.FiniteField.EquidistributedSets

/-!
# Borel's normal number theorem

For almost every `x ∈ (0, 1]` (Lebesgue) and every base `b ≥ 2`, every block `w` of `L`
base-`b` digits appears in the expansion of `x` with frequency `b^{-L}`.

The block of `L` digits of `x` after position `n` is `⌊b^L {bⁿ x}⌋`, and it equals `w` iff
`{bⁿ x} ∈ [w/b^L, (w+1)/b^L)`. Weyl's metric theorem (`MetricWeyl.ae_equidistributed_pow`)
makes `bⁿ x` equidistributed for almost every `x`, and the interval form of
equidistribution gives the frequencies. The measure on `ℝ/ℤ` is pulled back to `(0, 1]`
through the measure-preserving quotient map.

## Main results

* `BorelNormal.ae_normal`: block frequencies `b^{-L}` almost everywhere.
* `BorelNormal.ae_digit_frequency`: each digit has frequency `1/b` almost everywhere.
-/

open MeasureTheory Filter Topology Finset

namespace BorelNormal

local notation "𝕋" => AddCircle (1 : ℝ)

open WeylCriterion

lemma floor_eq_iff {b L w : ℕ} (hb : 1 ≤ b) {y : ℝ} (hy : 0 ≤ y) :
    ⌊(b : ℝ) ^ L * y⌋₊ = w ↔ y ∈ Set.Ico ((w : ℝ) / b ^ L) ((w + 1) / b ^ L) := by
  have hpos : (0 : ℝ) < (b : ℝ) ^ L := pow_pos (by exact_mod_cast hb) L
  rw [Nat.floor_eq_iff (by positivity), Set.mem_Ico, div_le_iff₀ hpos, lt_div_iff₀ hpos,
    mul_comm y]

/-- **Borel's normal number theorem**: for almost every `x ∈ (0, 1]` and every base `b ≥ 2`,
every block `w` of `L` base-`b` digits occurs with frequency `b^{-L}`: the proportion of
`n < N` with `⌊b^L {bⁿ x}⌋ = w` tends to `1 / b^L`. -/
theorem ae_normal {b : ℕ} (hb : 2 ≤ b) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ L w : ℕ, w < b ^ L →
      Tendsto (fun N : ℕ => (#{n ∈ range N |
        ⌊(b : ℝ) ^ L * Int.fract ((b : ℝ) ^ n * x)⌋₊ = w} : ℝ) / N) atTop
        (𝓝 (1 / (b : ℝ) ^ L)) := by
  have h := MetricWeyl.ae_equidistributed_pow hb
  rw [WeylEquidistribution.haar_eq] at h
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at hmp
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with x hx L w hw
  have hy : Equidistributed fun n : ℕ => (((b : ℝ) ^ n * x : ℝ) : 𝕋) := by
    have e : (fun n : ℕ => ((b : ℤ) ^ n) • ((x : ℝ) : 𝕋)) =
        fun n : ℕ => (((b : ℝ) ^ n * x : ℝ) : 𝕋) := by
      funext n
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
      push_cast
      rfl
    rwa [e] at hx
  have hpos : (0 : ℝ) < (b : ℝ) ^ L := pow_pos (by positivity) L
  have hw' : (w : ℝ) + 1 ≤ (b : ℝ) ^ L := by exact_mod_cast hw
  have h1 := hy.tendsto_card_fract_div (a := (w : ℝ) / b ^ L) (b := ((w : ℝ) + 1) / b ^ L)
    (by positivity) (by gcongr; linarith) (by rw [div_le_one hpos]; exact hw')
  have e : ((w : ℝ) + 1) / b ^ L - w / b ^ L = 1 / b ^ L := by ring
  rw [e] at h1
  refine h1.congr fun N => ?_
  congr 3
  exact Finset.filter_congr fun n _ =>
    (floor_eq_iff (by omega) (Int.fract_nonneg _)).symm

/-- In particular each digit `d < b` occurs with frequency `1/b` for almost every `x`. -/
theorem ae_digit_frequency {b : ℕ} (hb : 2 ≤ b) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ d : ℕ, d < b →
      Tendsto (fun N : ℕ => (#{n ∈ range N |
        ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * x)⌋₊ = d} : ℝ) / N) atTop (𝓝 (1 / (b : ℝ))) := by
  filter_upwards [ae_normal hb] with x hx d hd
  have h := hx 1 d (by rwa [pow_one])
  simp only [pow_one] at h
  exact h

end BorelNormal
