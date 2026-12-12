/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WestzynthiusSieve
import FTQCLean.ForMathlib.FiniteField.PrimeGapAverage
import FTQCLean.ForMathlib.FiniteField.PrimorialAsymptotic
import FTQCLean.ForMathlib.FiniteField.ElementaryEstimates

/-!
# Westzynthius' theorem: `limsup (p_{n+1} - p_n) / log p_n = ∞`

For every `C` there are infinitely many `n` with `p_{n+1} - p_n ≥ C log p_n`
(`Westzynthius.frequently_gap_ge`).

## Proof

Fix `K` and let `N → ∞`, `z = ⌊exp √(log N)⌋`. We cover `[1, KN]` by one residue class modulo
each prime `p ≤ 2N` (`Westzynthius.exists_cover`): the count of survivors is at most
`(Ψ(KN, z) + K π(KN)) ∏_{p ≤ z} (1 - 1/p)`, and

* Rankin's bound (`RankinSmooth.psi_le_exp`) gives `Ψ(KN, z) ≤ e²⁸ s² KN e^{-s/2}`, `s = √(log N)`;
* Chebyshev/PNT gives `π(KN) ≤ 2KN / log N` and `π(2N) - π(N) ≥ N / (2 log N)`;
* Mertens' product bound gives `∏_{p ≤ z} (1 - 1/p) ≤ e¹² / log z ≤ e¹² / (s - 1)`;

so for large `N` the survivors number at most `π(2N) - π(N)` (`Westzynthius.eventually_bound`).
The Chinese remainder theorem then gives `m < 2 (2N)#` with `m + 1, …, m + KN` composite, hence
consecutive primes `p_k ≤ m < m + KN < p_{k+1}` with `log p_k ≤ log (2 (2N)#) ≤ 4N`.

## References

* E. Westzynthius, *Über die Verteilung der Zahlen, die zu den n ersten Primzahlen teilerfremd
  sind* (1931).
* R. A. Rankin, *The difference between consecutive prime numbers* (1938).
-/

open Finset Real Filter Topology
open Nat (nth)

namespace Westzynthius

/-- `s(N) = √(log N)`. -/
noncomputable def s (N : ℕ) : ℝ := Real.sqrt (Real.log N)

/-- The sieving limit `z(N) = ⌊exp √(log N)⌋`. -/
noncomputable def z (N : ℕ) : ℕ := ⌊Real.exp (s N)⌋₊

lemma tendsto_s : Tendsto s atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma s_sq (N : ℕ) : s N ^ 2 = Real.log N := Real.sq_sqrt (Real.log_natCast_nonneg N)

lemma z_le_exp (N : ℕ) : (z N : ℝ) ≤ Real.exp (s N) := Nat.floor_le (Real.exp_pos _).le

lemma exp_sub_one_lt_z (N : ℕ) (hs : 1 ≤ s N) : Real.exp (s N - 1) < z N := by
  have h1 := Nat.sub_one_lt_floor (Real.exp (s N))
  have he : Real.exp 1 ≤ Real.exp (s N) := Real.exp_le_exp.2 hs
  have h2 := Real.exp_one_gt_d9
  have : Real.exp (s N - 1) ≤ Real.exp (s N) - 1 := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ Real.exp 1 - 1)]
  exact lt_of_le_of_lt this h1

/-- The final algebra of the counting argument. -/
lemma alg {N s L Pp Ψ Pr D Kr E e12 e28 : ℝ} (hN0 : 0 < N) (hs : 2 ≤ s) (hL : s - 1 ≤ L)
    (hP : 0 ≤ Pp) (hLP : L * Pp ≤ e12) (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ e28 * s ^ 2 * (Kr * N) * E)
    (hPr0 : 0 ≤ Pr) (hPr : Pr * s ^ 2 ≤ 2 * (Kr * N)) (hD : N ≤ 2 * s ^ 2 * D)
    (hf1 : 2 * (e28 * e12) * Kr * s ^ 4 * E ≤ 1) (hf2 : 4 * e12 * Kr ^ 2 + 1 ≤ s - 1)
    (hKr : 0 ≤ Kr) (he12 : 0 < e12) :
    (Ψ + Kr * Pr) * Pp ≤ D := by
  have hs1 : 0 < s - 1 := by linarith
  have hA : 0 ≤ Ψ + Kr * Pr := by positivity
  have hPp : Pp ≤ e12 / (s - 1) := by
    rw [le_div_iff₀ hs1]
    calc Pp * (s - 1) ≤ Pp * L := mul_le_mul_of_nonneg_left hL hP
      _ = L * Pp := mul_comm _ _
      _ ≤ e12 := hLP
  have hs2 : 0 < 2 * s ^ 2 := by positivity
  have key : 2 * s ^ 2 * ((Ψ + Kr * Pr) * e12) ≤ 2 * s ^ 2 * (D * (s - 1)) := by
    have t1 : 2 * s ^ 2 * Ψ * e12 ≤ N := by
      have := mul_le_mul_of_nonneg_left hΨ (by positivity : (0 : ℝ) ≤ 2 * s ^ 2 * e12)
      have e : 2 * s ^ 2 * e12 * (e28 * s ^ 2 * (Kr * N) * E) =
          (2 * (e28 * e12) * Kr * s ^ 4 * E) * N := by ring
      rw [e] at this
      nlinarith
    have t2 : 2 * s ^ 2 * (Kr * Pr) * e12 ≤ 4 * e12 * Kr ^ 2 * N := by
      have := mul_le_mul_of_nonneg_left hPr (by positivity : (0 : ℝ) ≤ 2 * Kr * e12)
      nlinarith
    have t3 : N + 4 * e12 * Kr ^ 2 * N ≤ N * (s - 1) := by nlinarith
    have t4 : N * (s - 1) ≤ 2 * s ^ 2 * D * (s - 1) := mul_le_mul_of_nonneg_right hD hs1.le
    nlinarith
  have key' := le_of_mul_le_mul_left key hs2
  calc (Ψ + Kr * Pr) * Pp ≤ (Ψ + Kr * Pr) * (e12 / (s - 1)) := mul_le_mul_of_nonneg_left hPp hA
    _ = (Ψ + Kr * Pr) * e12 / (s - 1) := by ring
    _ ≤ D := by rw [div_le_iff₀ hs1]; exact key'

lemma tendsto_pow_exp (c : ℝ) :
    Tendsto (fun N : ℕ => c * s N ^ 4 * Real.exp (-(s N / 2))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (tendsto_s.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have := h.const_mul (16 * c)
  rw [mul_zero] at this
  refine this.congr fun N => ?_
  simp only [Function.comp_apply]
  ring

/-- For large `N`, the sieve count is below the number of primes in `(N, 2N]`. -/
theorem eventually_bound (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, z N ≤ N ∧
      ((RankinSmooth.Psi (K * N) (z N) : ℝ) + K * Nat.primeCounting (K * N)) *
        ∏ p ∈ Nat.primesLE (z N), (1 - 1 / (p : ℝ)) ≤
          (Nat.primeCounting (2 * N) : ℝ) - Nat.primeCounting N := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · filter_upwards [tendsto_s.eventually_ge_atTop 2, eventually_ge_atTop 1] with N hs hN
    have hzN : z N ≤ N := by
      have h1 : Real.exp (s N) ≤ N := by
        have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
        rw [← Real.exp_log hN0, Real.exp_le_exp, ← s_sq]
        nlinarith
      exact_mod_cast (z_le_exp N).trans h1
    refine ⟨hzN, ?_⟩
    have := Nat.monotone_primeCounting (by omega : N ≤ 2 * N)
    have h : (Nat.primeCounting N : ℝ) ≤ Nat.primeCounting (2 * N) := by exact_mod_cast this
    simp [RankinSmooth.Psi]
    linarith
  have hKN : Tendsto (fun N : ℕ => K * N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hK) tendsto_id
  have hPNT := (ElementaryPNT.tendsto_primeCounting_mul_log_div.comp hKN).eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have hint := (ElementaryPNT.tendsto_primeCounting_interval (ε := 1) one_pos).eventually
    (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have hf1 := (tendsto_pow_exp (2 * (Real.exp 28 * Real.exp 12) * K)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [tendsto_s.eventually_ge_atTop (4 * Real.exp 12 * (K : ℝ) ^ 2 + 2),
    eventually_ge_atTop 1, hPNT, hint, hf1] with N hs hN hpnt hI hF
  have hs2 : 2 ≤ s N := by
    have : 0 ≤ 4 * Real.exp 12 * (K : ℝ) ^ 2 := by positivity
    linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : Real.log N = s N ^ 2 := (s_sq N).symm
  have hzN : z N ≤ N := by
    have h1 : Real.exp (s N) ≤ N := by
      rw [← Real.exp_log hN0, Real.exp_le_exp, hlogN]
      nlinarith
    exact_mod_cast (z_le_exp N).trans h1
  refine ⟨hzN, ?_⟩
  have hz1 := exp_sub_one_lt_z N (by linarith)
  have he1 : Real.exp 1 ≤ Real.exp (s N - 1) := Real.exp_le_exp.2 (by linarith)
  have hed := Real.exp_one_gt_d9
  have hz3 : 3 ≤ z N := by
    have : (2 : ℝ) < z N := by linarith
    exact_mod_cast (show 2 < z N by exact_mod_cast this)
  have hz0 : (0 : ℝ) < z N := by exact_mod_cast (by omega : 0 < z N)
  set L := Real.log (z N)
  have hL1 : s N - 1 ≤ L := by
    rw [← Real.log_exp (s N - 1)]
    exact Real.log_le_log (Real.exp_pos _) hz1.le
  have hLs : L ≤ s N := by
    rw [← Real.log_exp (s N)]
    exact Real.log_le_log hz0 (z_le_exp N)
  have hKN1 : 1 ≤ K * N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hKNR : ((K * N : ℕ) : ℝ) = K * N := by push_cast; ring
  have hlogKN : s N ^ 2 ≤ Real.log ((K * N : ℕ) : ℝ) := by
    rw [← hlogN]
    exact Real.log_le_log hN0 (by rw [hKNR]; nlinarith [(by exact_mod_cast hK : (1 : ℝ) ≤ K)])
  -- the Rankin bound
  have hΨ := RankinSmooth.psi_le_exp (K * N) (z N) hKN1 hz3
  have hΨ' : (RankinSmooth.Psi (K * N) (z N) : ℝ) ≤
      Real.exp 28 * s N ^ 2 * (K * N) * Real.exp (-(s N / 2)) := by
    refine hΨ.trans ?_
    rw [hKNR]
    have hL0 : 0 < L := by linarith
    have h1 : L ^ 2 ≤ s N ^ 2 := pow_le_pow_left₀ hL0.le hLs 2
    have h2 : Real.exp (-(Real.log ((K * N : ℕ) : ℝ) / (2 * L))) ≤ Real.exp (-(s N / 2)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    rw [hKNR] at h2
    have hKN0 : (0 : ℝ) ≤ K * N := by positivity
    calc Real.exp 28 * L ^ 2 * (K * N) * Real.exp (-(Real.log (K * N) / (2 * L)))
        ≤ Real.exp 28 * s N ^ 2 * (K * N) * Real.exp (-(s N / 2)) := by gcongr
      _ = _ := rfl
  -- the Chebyshev bound
  have hPr : (Nat.primeCounting (K * N) : ℝ) * s N ^ 2 ≤ 2 * (K * N) := by
    simp only [Function.comp_apply] at hpnt
    have hKN0 : (0 : ℝ) < ((K * N : ℕ) : ℝ) := by exact_mod_cast hKN1
    rw [div_lt_iff₀ hKN0] at hpnt
    have : (Nat.primeCounting (K * N) : ℝ) * s N ^ 2 ≤
        (Nat.primeCounting (K * N) : ℝ) * Real.log ((K * N : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogKN (Nat.cast_nonneg _)
    rw [hKNR] at hpnt this
    linarith
  -- primes in `(N, 2N]`
  have hD : (N : ℝ) ≤ 2 * s N ^ 2 * ((Nat.primeCounting (2 * N) : ℝ) - Nat.primeCounting N) := by
    have e : ⌊(1 + 1) * (N : ℝ)⌋₊ = 2 * N := by
      rw [show (1 + 1) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [e, lt_div_iff₀ hN0, hlogN] at hI
    linarith
  -- Mertens' product
  have hM := (ElementaryEstimates.exp_bounds_log_mul_prod (z N) (by omega)).2
  have hP0 : 0 ≤ ∏ p ∈ Nat.primesLE (z N), (1 - 1 / (p : ℝ)) := by
    refine prod_nonneg fun p hp => ?_
    have h2 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact h2
  refine alg hN0 hs2 hL1 hP0 hM (Nat.cast_nonneg _) hΨ' (Nat.cast_nonneg _) hPr hD hF.le
    (by linarith) (Nat.cast_nonneg _) (Real.exp_pos 12)

lemma two_le_primorial {n : ℕ} (hn : 2 ≤ n) : 2 ≤ primorial n := by
  have h2 : 2 ∣ primorial n :=
    dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩)
  exact Nat.le_of_dvd (primorial_pos n) h2

lemma log_primorial_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log (2 * primorial (2 * N)) ≤ 4 * N := by
  have hP : (primorial (2 * N) : ℝ) < 4 ^ (2 * N) := by
    exact_mod_cast primorial_lt_four_pow (2 * N) (by omega)
  have hP0 : (0 : ℝ) < primorial (2 * N) := by exact_mod_cast primorial_pos _
  rw [Real.log_mul (by norm_num) hP0.ne']
  have h1 : Real.log (primorial (2 * N) : ℝ) ≤ (2 * N : ℕ) * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log hP0 hP.le
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_lt_d9
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at h1
  rw [h4] at h1
  nlinarith

/-- **Westzynthius' theorem**: `limsup (p_{n+1} - p_n) / log p_n = ∞`; for every `C` there are
infinitely many `n` with `p_{n+1} - p_n ≥ C log p_n`. -/
theorem frequently_gap_ge (C : ℝ) :
    ∃ᶠ n in atTop, C * Real.log (PrimeGaps.P n) ≤ PrimeGaps.P (n + 1) - PrimeGaps.P n := by
  set K := ⌈4 * C⌉₊ + 1 with hKdef
  have hKC : 4 * C ≤ K := by
    have := Nat.le_ceil (4 * C)
    rw [hKdef]; push_cast; linarith
  rw [frequently_atTop]
  intro n₀
  obtain ⟨N, ⟨hz, hb⟩, hN⟩ := ((eventually_bound K).and
    (eventually_ge_atTop (max 1 (nth Nat.Prime n₀)))).exists
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hNp : nth Nat.Prime n₀ ≤ N := le_of_max_le_right hN
  obtain ⟨a, hcov⟩ := exists_cover K N (z N) hz hb
  obtain ⟨m, hm1, hm2, hcomp⟩ := exists_shift (2 * N) (K * N) a hcov
  have hm : 2 ≤ m := (two_le_primorial (by omega)).trans hm1
  obtain ⟨k, hk1, hk2⟩ := exists_gap hm hcomp
  have hK1 : 1 ≤ K := by omega
  refine ⟨k, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have hmono : nth Nat.Prime (k + 1) ≤ nth Nat.Prime n₀ :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : k + 1 ≤ n₀)
    have : N ≤ K * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  · unfold PrimeGaps.P
    have hgap : ((K * N : ℕ) : ℝ) + 1 ≤ (nth Nat.Prime (k + 1) : ℝ) - nth Nat.Prime k := by
      have : m + K * N + 1 ≤ nth Nat.Prime (k + 1) := hk2
      have h' : ((m + K * N + 1 : ℕ) : ℝ) ≤ nth Nat.Prime (k + 1) := by exact_mod_cast this
      have h'' : (nth Nat.Prime k : ℝ) ≤ m := by exact_mod_cast hk1
      push_cast at h' ⊢
      linarith
    have hp0 : (0 : ℝ) < nth Nat.Prime k := by exact_mod_cast (Nat.prime_nth_prime k).pos
    have hlog0 : 0 ≤ Real.log (nth Nat.Prime k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime k).one_lt.le)
    have hlog : Real.log (nth Nat.Prime k : ℝ) ≤ 4 * N := by
      refine le_trans (Real.log_le_log hp0 ?_) (log_primorial_le N hN1)
      have : nth Nat.Prime k ≤ 2 * primorial (2 * N) := by omega
      exact_mod_cast this
    push_cast at hgap
    have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    rcases le_or_gt C 0 with hC | hC
    · have : C * Real.log (nth Nat.Prime k : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hlog0
      have : (0 : ℝ) ≤ K * N := by positivity
      linarith
    · have h1 : C * Real.log (nth Nat.Prime k : ℝ) ≤ C * (4 * N) :=
        mul_le_mul_of_nonneg_left hlog hC.le
      have h2 : C * (4 * N) ≤ K * N := by
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      linarith

end Westzynthius
