/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.OmegaMean
import FTQCLean.ForMathlib.FiniteField.OmegaExcess

/-!
# The mean of `Ω(n)`

We show that the average number of prime factors counted with multiplicity satisfies
`(1/N) ∑_{n ≤ N} Ω(n) = log log N + B + ∑_p 1/(p(p-1)) + o(1)`, where `B` is the constant in the
corresponding asymptotic for `ω(n)` (`HardyRamanujan.exists_tendsto_mean_ω`).

## Main results

* `OmegaExcess.tendsto_E_div`: the excess `∑_{n ≤ N} (Ω n - ω n)` divided by `N` tends to
  `∑_p 1/(p(p-1))`.
* `OmegaExcess.exists_tendsto_mean_Omega`: the mean of `Ω`.
-/

open Finset Real Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace OmegaExcess

/-- `G(N) = ∑_{p ≤ N} 1/(p(p-1))`. -/
noncomputable def G (N : ℕ) : ℝ := ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * (p - 1))

lemma G_mono : Monotone G := by
  intro M N hMN
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => ?_
  · rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hMN, hp.2⟩
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity

lemma G_le_one (N : ℕ) : G N ≤ 1 := ElementaryEstimates.sum_inv_mul_pred_le N

lemma G_bdd : BddAbove (Set.range G) := ⟨1, by rintro _ ⟨N, rfl⟩; exact G_le_one N⟩

lemma tendsto_G : Tendsto G atTop (𝓝 (⨆ N, G N)) := tendsto_atTop_ciSup G_mono G_bdd

/-- The real excess sum `E(N) = ∑_{p ≤ N} ∑_{2 ≤ i ≤ N} ⌊N/pⁱ⌋`. -/
noncomputable def E (N : ℕ) : ℝ := ∑ p ∈ Nat.primesLE N, ∑ i ∈ Ico 2 (N + 1), ((N / p ^ i : ℕ) : ℝ)

lemma E_le (N : ℕ) : E N ≤ N * G N := by
  rw [G, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp2 := (Nat.mem_primesLE.1 hp).2.two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  calc ∑ i ∈ Ico 2 (N + 1), ((N / p ^ i : ℕ) : ℝ)
      ≤ ∑ i ∈ Ico 2 (N + 1), (N : ℝ) * (1 / (p : ℝ) ^ i) :=
        sum_le_sum fun i _ => by
          rw [mul_one_div]
          have := Nat.cast_div_le (m := N) (n := p ^ i) (α := ℝ)
          push_cast at this
          exact this
    _ = N * ∑ i ∈ Ico 2 (N + 1), 1 / (p : ℝ) ^ i := by rw [mul_sum]
    _ ≤ N * (1 / ((p : ℝ) * (p - 1))) := by
        gcongr
        exact geom_le hp2 _

lemma geom_ge {p : ℕ} (hp : 2 ≤ p) {I : ℕ} (hI : 2 ≤ I) :
    1 / ((p : ℝ) * (p - 1)) - 2 / 2 ^ I ≤ ∑ i ∈ Ico 2 I, 1 / (p : ℝ) ^ i := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hx0 : 0 < 1 / (p : ℝ) := by positivity
  have hx12 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp'
  have hx1 : 1 / (p : ℝ) ≠ 1 := by linarith
  have h := geom_sum_Ico hx1 hI
  simp_rw [one_div_pow] at h
  rw [h]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp1' : (1 : ℝ) / p - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpI : (p : ℝ) ^ I ≠ 0 := pow_ne_zero _ hp0
  have e : ((1 : ℝ) / p ^ I - 1 / p ^ 2) / (1 / p - 1) =
      1 / ((p : ℝ) * (p - 1)) - 1 / (p : ℝ) ^ I * (p / (p - 1)) := by
    rw [div_eq_iff hp1']
    field_simp
    ring
  rw [e]
  have h1 : 1 / (p : ℝ) ^ I ≤ 1 / 2 ^ I :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hp' I)
  have h2 : (p : ℝ) / (p - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h20 : 0 ≤ (p : ℝ) / (p - 1) := div_nonneg (by linarith) (by linarith)
  have h3 : 1 / (p : ℝ) ^ I * (p / (p - 1)) ≤ 1 / 2 ^ I * 2 :=
    mul_le_mul h1 h2 h20 (by positivity)
  have e2 : (1 : ℝ) / 2 ^ I * 2 = 2 / 2 ^ I := by ring
  linarith

lemma E_ge {K I N : ℕ} (hK : K ≤ N) (hI2 : 2 ≤ I) (hI : I ≤ N + 1) :
    N * (G K - 2 * K / 2 ^ I) - K * I ≤ E N := by
  have hsub1 : Nat.primesLE K ⊆ Nat.primesLE N := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hK, hp.2⟩
  have hsub2 : Ico 2 I ⊆ Ico 2 (N + 1) := Ico_subset_Ico_right hI
  have h1 : ∑ p ∈ Nat.primesLE K, ∑ i ∈ Ico 2 I, ((N / p ^ i : ℕ) : ℝ) ≤ E N := by
    refine (sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hsub2
      fun _ _ _ => Nat.cast_nonneg _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine le_trans ?_ h1
  have hcK : (#(Nat.primesLE K) : ℝ) ≤ K := HardyRamanujan.card_primesLE_le K
  have hcI : (#(Ico 2 I) : ℝ) ≤ I := by
    rw [Nat.card_Ico]; push_cast [Nat.cast_sub hI2]; linarith
  have hterm : ∀ p ∈ Nat.primesLE K, (N : ℝ) * (1 / ((p : ℝ) * (p - 1)) - 2 / 2 ^ I) - I ≤
      ∑ i ∈ Ico 2 I, ((N / p ^ i : ℕ) : ℝ) := by
    intro p hp
    have hp2 := (Nat.mem_primesLE.1 hp).2.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hg := geom_ge hp2 hI2
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2 : ∑ i ∈ Ico 2 I, ((N : ℝ) * (1 / (p : ℝ) ^ i) - 1) ≤
        ∑ i ∈ Ico 2 I, ((N / p ^ i : ℕ) : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have hpi : (0 : ℝ) < (p : ℝ) ^ i := by positivity
      have := Nat.lt_div_mul_add (a := N) (b := p ^ i) (by positivity)
      have h' : (N : ℝ) < ((N / p ^ i : ℕ) : ℝ) * (p : ℝ) ^ i + (p : ℝ) ^ i := by
        exact_mod_cast this
      rw [mul_one_div, div_sub_one hpi.ne', div_le_iff₀ hpi]
      linarith
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_left hg hN0
    linarith
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← G]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h4 : (#(Nat.primesLE K) : ℝ) * (2 / 2 ^ I) ≤ 2 * K / 2 ^ I := by
    rw [mul_div_assoc', mul_comm]
    gcongr
  have h5 : (#(Nat.primesLE K) : ℝ) * I ≤ K * I := by gcongr
  have h6 := mul_le_mul_of_nonneg_left h4 hN0
  nlinarith

/-- `E(N)/N → ∑_p 1/(p(p-1))`. -/
theorem tendsto_E_div : Tendsto (fun N : ℕ => E N / N) atTop (𝓝 (⨆ N, G N)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := ⨆ N, G N with hC
  obtain ⟨K, hK⟩ := exists_lt_of_lt_ciSup (by linarith : C - ε / 3 < C)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.1 (hpow.eventually_gt_atTop (6 * K / ε))
  set I := max I₀ 2 with hI
  have hI2 : 2 ≤ I := le_max_right _ _
  have hIK : 2 * K / 2 ^ I < ε / 3 := by
    have h := hI₀ I (le_max_left _ _)
    rw [div_lt_iff₀ hε] at h
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((tendsto_inv_atTop_zero.comp hn).const_mul
    ((K : ℝ) * I)).eventually (gt_mem_nhds (by rw [mul_zero]; positivity : (K : ℝ) * I * 0 <
      ε / 3)))
  refine ⟨max N₀ (max K I + 1), fun N hN => ?_⟩
  have hN1 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hKN : K ≤ N := by have := (le_max_right _ _).trans hN; omega
  have hIN : I ≤ N + 1 := by have := (le_max_right _ _).trans hN; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by have := (le_max_right _ _).trans hN; omega :
    0 < N)
  have hsmall := hN₀ N hN1
  simp only [Function.comp] at hsmall
  have hlo := E_ge hKN hI2 hIN
  have hup := E_le N
  have hGN : G N ≤ C := le_ciSup G_bdd N
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]
    have e : (K : ℝ) * I * (N : ℝ)⁻¹ * N = K * I := by field_simp
    have h7 : (K : ℝ) * I < ε / 3 * N := by
      have := mul_lt_mul_of_pos_right hsmall hNpos
      linarith
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]
    nlinarith

lemma sum_Omega_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (Ω n : ℝ) = ∑ n ∈ Ioc 0 N, (HardyRamanujan.ω n : ℝ) + E N := by
  have h : ∀ n ∈ Ioc 0 N, (Ω n : ℝ) = (HardyRamanujan.ω n : ℝ) + (excess N n : ℝ) := by
    intro n hn
    rw [cardFactors_eq hn, cardDistinctFactors_eq_card]
    push_cast
    rfl
  rw [sum_congr rfl h, sum_add_distrib]
  congr 1
  have := congrArg (Nat.cast : ℕ → ℝ) (sum_excess N)
  push_cast at this
  rw [this, E]

/-- **The mean of `Ω`**: `(1/N) ∑_{n ≤ N} Ω(n) = log log N + B + ∑_p 1/(p(p-1)) + o(1)`, where
`(1/N) ∑_{n ≤ N} ω(n) = log log N + B + o(1)`. -/
theorem exists_tendsto_mean_Omega : ∃ B : ℝ,
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (HardyRamanujan.ω n : ℝ)) / N -
      Real.log (Real.log N)) atTop (𝓝 B) ∧
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (Ω n : ℝ)) / N - Real.log (Real.log N)) atTop
      (𝓝 (B + ⨆ N, G N)) := by
  obtain ⟨B, hB⟩ := HardyRamanujan.exists_tendsto_mean_ω
  refine ⟨B, hB, (hB.add tendsto_E_div).congr fun N => ?_⟩
  rw [sum_Omega_eq, add_div]
  ring

end OmegaExcess
