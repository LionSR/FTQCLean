/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.KFreeDensity

/-!
# `k` random integers are coprime with probability `1/ζ(k)`

For `k ≥ 2`, the proportion of `k`-tuples in `[1, N]^k` with `gcd = 1` tends to
`∑ μ(d)/d^k = ζ(k)⁻¹`.

* `CoprimeTuples.card_C_eq`: `#{x ∈ [1, N]^k : gcd x = 1} = ∑_{d ≤ N} μ(d) ⌊N/d⌋^k`;
* `CoprimeTuples.tendsto_card_C_div`: the limit, by Tannery's theorem with dominating
  series `∑ 1/d^k`;
* `CoprimeTuples.tendsto_card_C_div_zeta`: the limit is `ζ(k)⁻¹`
  (`KFreeDensity.tsum_moebius_div_pow`).
-/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace CoprimeTuples

/-- The `k`-tuples in `[1, N]^k`. -/
def box (k N : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Ioc 0 N

/-- The coprime `k`-tuples in `[1, N]^k`. -/
def C (k N : ℕ) : Finset (Fin k → ℕ) := {x ∈ box k N | univ.gcd x = 1}

lemma card_dvd (k N d : ℕ) : #{x ∈ box k N | ∀ i, d ∣ x i} = (N / d) ^ k := by
  have e : {x ∈ box k N | ∀ i, d ∣ x i} =
      Fintype.piFinset fun _ : Fin k => {a ∈ Ioc 0 N | d ∣ a} := by
    ext x
    simp only [box, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [e, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Nat.Ioc_filter_dvd_card_eq_div]

lemma gcd_mem {k N : ℕ} (hk : 1 ≤ k) {x : Fin k → ℕ} (hx : x ∈ box k N) :
    univ.gcd x ∈ Ioc 0 N := by
  simp only [box, Fintype.mem_piFinset, mem_Ioc] at hx
  have h0 : univ.gcd x ∣ x ⟨0, hk⟩ := Finset.gcd_dvd (mem_univ _)
  have hp := (hx ⟨0, hk⟩).1
  exact mem_Ioc.2 ⟨Nat.pos_of_dvd_of_pos h0 hp, (Nat.le_of_dvd hp h0).trans (hx _).2⟩

/-- `#{coprime k-tuples in [1, N]^k} = ∑_{d ≤ N} μ(d) ⌊N/d⌋^k`. -/
theorem card_C_eq {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ((#(C k N) : ℕ) : ℤ) = ∑ d ∈ Ioc 0 N, (μ d : ℤ) * (((N / d) ^ k : ℕ) : ℤ) := by
  rw [C, card_filter, Nat.cast_sum]
  have h1 : ∀ x ∈ box k N, (((if univ.gcd x = 1 then 1 else 0 : ℕ)) : ℤ) =
      ∑ d ∈ Ioc 0 N, if ∀ i, d ∣ x i then (μ d : ℤ) else 0 := by
    intro x hx
    have hg := gcd_mem hk hx
    rw [← sum_filter]
    have e : {d ∈ Ioc 0 N | ∀ i, d ∣ x i} = (univ.gcd x).divisors := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      rw [mem_Ioc] at hg
      have hiff : (∀ i, d ∣ x i) ↔ d ∣ univ.gcd x := by
        rw [Finset.dvd_gcd_iff]; simp
      rw [hiff]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, hg.1.ne'⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h hg.1, (Nat.le_of_dvd hg.1 h).trans hg.2⟩, h⟩
    rw [e, ElementaryEstimates.sum_divisors_moebius]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, card_dvd, nsmul_eq_mul, mul_comm]

lemma tendsto_div_div (d : ℕ) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / N) atTop (𝓝 (1 / (d : ℝ))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun N : ℕ => 1 / (d : ℝ) - 1 / N) atTop (𝓝 (1 / (d : ℝ))) := by
    have := (tendsto_const_nhds (x := 1 / (d : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hN)
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hN0, sub_mul, div_mul_cancel₀ _ hN0.ne']
    have h := Nat.lt_div_mul_add (a := N) (b := d) hd
    have h' : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
    rw [div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ hd0]
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN0, div_mul_eq_mul_div, one_mul]
    exact Nat.cast_div_le

/-- The summand `μ(d) (⌊N/d⌋/N)^k`. -/
noncomputable def F (k N d : ℕ) : ℝ := (μ d : ℝ) * (((N / d : ℕ) : ℝ) / N) ^ k

lemma abs_F_le (k N d : ℕ) : |F k N d| ≤ 1 / (d : ℝ) ^ k := by
  unfold F
  have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  have h2 : ((N / d : ℕ) : ℝ) / N ≤ 1 / d := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN0, div_mul_eq_mul_div, one_mul]
    exact Nat.cast_div_le
  have h3 : 0 ≤ ((N / d : ℕ) : ℝ) / N := by positivity
  rw [abs_mul, abs_pow, abs_of_nonneg h3, one_div, ← inv_pow, ← one_div]
  calc |(μ d : ℝ)| * (((N / d : ℕ) : ℝ) / N) ^ k ≤ 1 * (1 / (d : ℝ)) ^ k :=
        mul_le_mul h1 (pow_le_pow_left₀ h3 h2 k) (by positivity) zero_le_one
    _ = (1 / (d : ℝ)) ^ k := one_mul _

lemma tsum_F {k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    ∑' d, F k N d = ((#(C k N) : ℕ) : ℝ) / (N : ℝ) ^ k := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [tsum_eq_sum (s := Ioc 0 N)]
  · have h := congrArg (Int.cast : ℤ → ℝ) (card_C_eq hk N)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Nat.cast_pow] at h
    rw [h, sum_div]
    refine sum_congr rfl fun d _ => ?_
    unfold F
    rw [div_pow]
    ring
  · intro d hd
    rw [mem_Ioc, not_and_or, not_lt, not_le, Nat.le_zero] at hd
    unfold F
    rcases hd with rfl | hd
    · simp
    · rw [Nat.div_eq_of_lt hd]
      simp [zero_pow (by omega : k ≠ 0)]

/-- **`k` random integers are coprime with probability `1/ζ(k)`** (`k ≥ 2`):
`#{x ∈ [1, N]^k : gcd x = 1} / N^k → ζ(k)⁻¹`. -/
theorem tendsto_card_C_div {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => ((#(C k N) : ℕ) : ℝ) / (N : ℝ) ^ k) atTop
      (𝓝 (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k)) := by
  have h := tendsto_tsum_of_dominated_convergence (KFreeDensity.summable_inv_pow hk)
    (fun d => ((tendsto_div_div d).pow k).const_mul (μ d : ℝ))
    (Eventually.of_forall fun N d => by rw [Real.norm_eq_abs]; exact abs_F_le k N d)
  have e : ∀ d : ℕ, (μ d : ℝ) * (1 / (d : ℝ)) ^ k = (μ d : ℝ) / (d : ℝ) ^ k := fun d => by
    rw [div_pow, one_pow, mul_one_div]
  simp_rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact tsum_F (by omega) hN

/-- The limit is `ζ(k)⁻¹`. -/
theorem tendsto_card_C_div_zeta {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => Complex.ofReal (((#(C k N) : ℕ) : ℝ) / (N : ℝ) ^ k)) atTop
      (𝓝 (riemannZeta k)⁻¹) := by
  rw [← KFreeDensity.tsum_moebius_div_pow hk]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_card_C_div hk)

end CoprimeTuples
