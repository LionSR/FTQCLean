/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Channel polarization for the binary erasure channel

Arıkan's basic transform combines two copies of a binary erasure channel with erasure
probability `z` into a worse channel, erasing with probability `1 - (1 - z)² = 2 z - z²`, and a
better one, erasing with probability `z²`. Iterating `n` times gives `2^n` synthetic erasure
channels indexed by words `w ∈ {0,1}^n`, with erasure probabilities `PolarBEC.Z ε n w`.

* **Conservation** (`PolarBEC.sum_Z`): `∑_w Z w = 2^n ε`, since `(2 z - z²) + z² = 2 z`: the
  transform preserves the total capacity `2^n (1 - ε)`.
* **Contraction** (`PolarBEC.sum_sqrt_le`): the potential `√(z (1 - z))` shrinks on average by
  `√3 / 2` per step (`PolarBEC.sqrt_step_add_le`), so `∑_w √(Z (1 - Z)) ≤ √3^n √(ε (1 - ε))`.
  The key inequality is `√((2 - z)(1 - z)) + √(z (1 + z)) ≤ √3`, which after squaring reads
  `(2 z - 1)² ≥ 0`.
* **Polarization** (`PolarBEC.card_unpolarized_le`, `PolarBEC.card_bad_le`): all but a fraction
  `(√3 / 2)^n / √(δ (1 - δ))` of the channels have `Z < δ` or `Z > 1 - δ`, and at most a
  fraction `ε / (1 - δ)` have `Z > 1 - δ`.
* **Capacity** (`PolarBEC.eventually_card_good`): for every `δ ∈ (0, 1/2]` and `η > 0`,
  eventually at least `(1 - ε / (1 - δ) - η) 2^n` of the synthetic channels have erasure
  probability below `δ`. Letting `δ → 0`, the fraction of almost-noiseless channels tends to the
  capacity `1 - ε`.

## References

* E. Arıkan, *Channel polarization: a method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Trans. Inf. Theory 55, 3051 (2009).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Ch. 12.
-/

open Finset Filter Topology

namespace PolarBEC

/-- One polarization step: `false` is the worse channel `2z - z²`, `true` the better `z²`. -/
def step : Bool → ℝ → ℝ
  | false, z => 2 * z - z ^ 2
  | true, z => z ^ 2

/-- The erasure probability of the synthetic channel indexed by `w ∈ {0,1}^n`. -/
def Z (ε : ℝ) : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => ε
  | n + 1, w => step (w 0) (Z ε n (Fin.tail w))

theorem step_mem {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (b : Bool) :
    0 ≤ step b z ∧ step b z ≤ 1 := by
  cases b <;> simp only [step] <;> constructor <;> nlinarith

theorem Z_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ∀ n w, 0 ≤ Z ε n w ∧ Z ε n w ≤ 1
  | 0, _ => ⟨h0, h1⟩
  | n + 1, _ => step_mem (Z_mem h0 h1 n _).1 (Z_mem h0 h1 n _).2 _

/-- Split a sum over `{0,1}^{n+1}` along the first letter. -/
theorem sum_succ {n : ℕ} (g : Bool → (Fin n → Bool) → ℝ) :
    ∑ w : Fin (n + 1) → Bool, g (w 0) (Fin.tail w) = ∑ b : Bool, ∑ v : Fin n → Bool, g b v := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun p => by
    simp [Fin.consEquiv]).symm

/-- **Conservation**: `∑_w Z w = 2^n ε`. -/
theorem sum_Z (ε : ℝ) : ∀ n, ∑ w : Fin n → Bool, Z ε n w = 2 ^ n * ε
  | 0 => by simp [Z]
  | n + 1 => by
    simp only [Z]
    rw [sum_succ (fun b v => step b (Z ε n v)), Fintype.sum_bool, ← Finset.sum_add_distrib]
    simp only [step]
    have : ∀ v, Z ε n v ^ 2 + (2 * Z ε n v - Z ε n v ^ 2) = 2 * Z ε n v := fun v => by ring
    rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.mul_sum, sum_Z ε n]
    ring

/-- `√((2 - z)(1 - z)) + √(z (1 + z)) ≤ √3` on `[0, 1]`. -/
theorem sqrt_add_sqrt_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    √((2 - z) * (1 - z)) + √(z * (1 + z)) ≤ √3 := by
  set a := (2 - z) * (1 - z)
  set b := z * (1 + z)
  have ha : 0 ≤ a := mul_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ b := mul_nonneg h0 (by linarith)
  have hab : √a * √b ≤ (3 - a - b) / 2 := by
    rw [← Real.sqrt_mul ha, Real.sqrt_le_iff]
    refine ⟨by nlinarith, ?_⟩
    nlinarith [sq_nonneg (2 * z - 1)]
  have hsq : (√a + √b) ^ 2 ≤ 3 := by
    have := Real.sq_sqrt ha
    have := Real.sq_sqrt hb
    nlinarith
  calc √a + √b = √((√a + √b) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ √3 := Real.sqrt_le_sqrt hsq

/-- **Contraction of the potential** `√(z (1 - z))` by `√3` over the two children. -/
theorem sqrt_step_add_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    √(step false z * (1 - step false z)) + √(step true z * (1 - step true z)) ≤
      √3 * √(z * (1 - z)) := by
  have hz : 0 ≤ z * (1 - z) := by nlinarith
  have e0 : step false z * (1 - step false z) = (z * (1 - z)) * ((2 - z) * (1 - z)) := by
    simp only [step]; ring
  have e1 : step true z * (1 - step true z) = (z * (1 - z)) * (z * (1 + z)) := by
    simp only [step]; ring
  rw [e0, e1, Real.sqrt_mul hz, Real.sqrt_mul hz, ← mul_add, mul_comm (√3)]
  exact mul_le_mul_of_nonneg_left (sqrt_add_sqrt_le h0 h1) (Real.sqrt_nonneg _)

/-- `∑_w √(Z (1 - Z)) ≤ √3^n √(ε (1 - ε))`. -/
theorem sum_sqrt_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ∀ n,
    ∑ w : Fin n → Bool, √(Z ε n w * (1 - Z ε n w)) ≤ √3 ^ n * √(ε * (1 - ε))
  | 0 => by simp [Z]
  | n + 1 => by
    simp only [Z]
    rw [sum_succ (fun b v => √(step b (Z ε n v) * (1 - step b (Z ε n v)))), Fintype.sum_bool,
      ← Finset.sum_add_distrib]
    calc ∑ v, (√(step true (Z ε n v) * (1 - step true (Z ε n v))) +
          √(step false (Z ε n v) * (1 - step false (Z ε n v))))
        ≤ ∑ v, √3 * √(Z ε n v * (1 - Z ε n v)) := Finset.sum_le_sum fun v _ => by
          rw [add_comm]
          exact sqrt_step_add_le (Z_mem h0 h1 n v).1 (Z_mem h0 h1 n v).2
      _ = √3 * ∑ v, √(Z ε n v * (1 - Z ε n v)) := by rw [Finset.mul_sum]
      _ ≤ √3 * (√3 ^ n * √(ε * (1 - ε))) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_le h0 h1 n) (Real.sqrt_nonneg _)
      _ = √3 ^ (n + 1) * √(ε * (1 - ε)) := by ring

/-- **Polarization**: few synthetic channels have `δ ≤ Z ≤ 1 - δ`. -/
theorem card_unpolarized_le {ε δ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) :
    #{w : Fin n → Bool | δ ≤ Z ε n w ∧ Z ε n w ≤ 1 - δ} * √(δ * (1 - δ)) ≤
      √3 ^ n * √(ε * (1 - ε)) := by
  refine le_trans ?_ (sum_sqrt_le h0 h1 n)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _w ∈ {w : Fin n → Bool | δ ≤ Z ε n w ∧ Z ε n w ≤ 1 - δ}, √(δ * (1 - δ))
      ≤ ∑ w ∈ {w : Fin n → Bool | δ ≤ Z ε n w ∧ Z ε n w ≤ 1 - δ},
          √(Z ε n w * (1 - Z ε n w)) := Finset.sum_le_sum fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Real.sqrt_le_sqrt (by nlinarith [hw.1, hw.2])
    _ ≤ ∑ w, √(Z ε n w * (1 - Z ε n w)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => Real.sqrt_nonneg _

/-- **Markov**: at most `2^n ε / (1 - δ)` synthetic channels have `Z > 1 - δ`. -/
theorem card_bad_le {ε δ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) :
    #{w : Fin n → Bool | 1 - δ < Z ε n w} * (1 - δ) ≤ 2 ^ n * ε := by
  rw [← sum_Z ε n, ← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _w ∈ {w : Fin n → Bool | 1 - δ < Z ε n w}, (1 - δ)
      ≤ ∑ w ∈ {w : Fin n → Bool | 1 - δ < Z ε n w}, Z ε n w := Finset.sum_le_sum fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hw.le
    _ ≤ ∑ w, Z ε n w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun w _ _ => (Z_mem h0 h1 n w).1

/-- The channels that are not almost noiseless are either unpolarized or bad. -/
theorem card_not_good_le {ε δ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (n : ℕ) :
    (#{w : Fin n → Bool | δ ≤ Z ε n w} : ℝ) ≤
      2 ^ n * ε / (1 - δ) + √3 ^ n * √(ε * (1 - ε)) / √(δ * (1 - δ)) := by
  have hsub : ({w : Fin n → Bool | δ ≤ Z ε n w} : Finset _) ⊆
      ({w | δ ≤ Z ε n w ∧ Z ε n w ≤ 1 - δ} : Finset _) ∪
        ({w | 1 - δ < Z ε n w} : Finset _) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
    by_cases h : Z ε n w ≤ 1 - δ
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr (not_le.1 h)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos : 0 < √(δ * (1 - δ)) := Real.sqrt_pos.2 (by nlinarith)
  have h1δ : 0 < 1 - δ := by linarith
  have hu := card_unpolarized_le (δ := δ) h0 h1 n
  have hb := card_bad_le (δ := δ) h0 h1 n
  calc (#{w : Fin n → Bool | δ ≤ Z ε n w} : ℝ)
      ≤ #{w : Fin n → Bool | δ ≤ Z ε n w ∧ Z ε n w ≤ 1 - δ} +
          #{w : Fin n → Bool | 1 - δ < Z ε n w} := by exact_mod_cast hc
    _ ≤ √3 ^ n * √(ε * (1 - ε)) / √(δ * (1 - δ)) + 2 ^ n * ε / (1 - δ) := by
        gcongr
        · rwa [le_div_iff₀ hpos]
        · rwa [le_div_iff₀ h1δ]
    _ = _ := add_comm _ _

/-- **Polarization achieves capacity.** For `δ ∈ (0, 1)` and `η > 0`, eventually at least
`(1 - ε / (1 - δ) - η) 2^n` of the `2^n` synthetic channels erase with probability below `δ`. -/
theorem eventually_card_good {ε δ η : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (hη : 0 < η) :
    ∀ᶠ n in atTop, (1 - ε / (1 - δ) - η) * 2 ^ n ≤ #{w : Fin n → Bool | Z ε n w < δ} := by
  set K := √(ε * (1 - ε)) / √(δ * (1 - δ))
  have hK : 0 ≤ K := by positivity
  have hlim : Tendsto (fun n : ℕ => (√3 / 2) ^ n * K) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (√3 / 2) ^ n) atTop (𝓝 0) := by
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
      have : √3 < 2 := by
        rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    simpa using this.mul_const K
  filter_upwards [hlim.eventually (gt_mem_nhds hη)] with n hn
  have hcard := card_not_good_le h0 h1 hδ hδ' n
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
    (fun w => Z ε n w < δ)
  have hnot : ({w | ¬ Z ε n w < δ} : Finset (Fin n → Bool)) =
      ({w | δ ≤ Z ε n w} : Finset (Fin n → Bool)) := by
    ext w; simp
  rw [hnot, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hpow : √3 ^ n * √(ε * (1 - ε)) / √(δ * (1 - δ)) = (√3 / 2) ^ n * K * 2 ^ n := by
    simp only [K, div_pow]
    field_simp
  have hsplitR : ((#{w : Fin n → Bool | Z ε n w < δ} : ℕ) : ℝ) +
      (#{w : Fin n → Bool | δ ≤ Z ε n w} : ℝ) = 2 ^ n := by exact_mod_cast hsplit
  rw [hpow] at hcard
  have : (2 : ℝ) ^ n * ε / (1 - δ) = ε / (1 - δ) * 2 ^ n := by ring
  rw [this] at hcard
  nlinarith

end PolarBEC
