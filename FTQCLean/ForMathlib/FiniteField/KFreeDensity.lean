/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryEstimates
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The density of `k`-free integers is `1/ζ(k)`

An integer `n` is `k`-free (`KFreeDensity.KFree k n`) if no `m ^ k` with `m > 1` divides it.
For `k ≥ 2` the density of `k`-free integers is `∑ μ(d)/d^k = 1/ζ(k)`.

* `exists_pow_mul`: `n = b^k a` with `a` `k`-free (take `b` maximal with `b^k ∣ n`);
* `card_kfree_eq`: `#{n ≤ N : n k-free} = ∑_{d ≤ N} μ(d) ⌊N/d^k⌋`;
* `tendsto_card_kfree_div`: the density, by Tannery's theorem
  (`tendsto_tsum_of_dominated_convergence`) with dominating series `∑ 1/d^k`;
* `tsum_moebius_div_pow`: `∑ μ(d)/d^k = ζ(k)⁻¹`, from `L(μ, s) ζ(s) = 1`.
-/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace KFreeDensity

/-- `n` is `k`-free if no `k`-th power `m ^ k` with `m > 1` divides `n`. -/
def KFree (k n : ℕ) : Prop := ∀ m, m ^ k ∣ n → m = 1

lemma exists_pow_mul {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    ∃ b a, 0 < b ∧ n = b ^ k * a ∧ KFree k a := by
  set b := Nat.findGreatest (fun b => b ^ k ∣ n) n with hbdef
  have hb1 : 1 ≤ b := Nat.le_findGreatest hn (by simp)
  have hbk : b ^ k ∣ n := Nat.findGreatest_spec (P := fun b => b ^ k ∣ n) hn (by simp)
  obtain ⟨a, ha⟩ := hbk
  refine ⟨b, a, hb1, ha, fun m hm => ?_⟩
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at ha; omega
    · exact h
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, zero_pow (by omega)] at hm
      exact absurd (Nat.eq_zero_of_zero_dvd hm) ha0.ne'
    · exact h
  have hbm : (b * m) ^ k ∣ n := by
    rw [ha, mul_pow]; exact mul_dvd_mul_left _ hm
  have hle : b * m ≤ n := by
    have h1 := Nat.le_of_dvd hn hbm
    have h2 : b * m ≤ (b * m) ^ k := by
      calc b * m = (b * m) ^ 1 := (pow_one _).symm
        _ ≤ (b * m) ^ k := Nat.pow_le_pow_right (by positivity) hk
    omega
  have := Nat.le_findGreatest (P := fun b => b ^ k ∣ n) hle hbm
  rw [← hbdef] at this
  have : m ≤ 1 := by
    by_contra h
    have : b * 2 ≤ b * m := Nat.mul_le_mul_left b (by omega)
    omega
  omega

lemma pow_dvd_iff {k a b d : ℕ} (ha : KFree k a) (hb : 0 < b) :
    d ^ k ∣ b ^ k * a ↔ d ∣ b := by
  constructor
  · intro h
    obtain ⟨g, d', b', hg, hcop, rfl, rfl⟩ :=
      Nat.exists_coprime' (m := d) (n := b) (Nat.gcd_pos_of_pos_right d hb)
    have h2 : d' ^ k ∣ b' ^ k * a := by
      rw [mul_pow, mul_pow, mul_comm (b' ^ k), mul_assoc, mul_comm (d' ^ k)] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h
    have h3 : d' ^ k ∣ a := (Nat.Coprime.pow k k hcop).dvd_of_dvd_mul_left h2
    rw [ha d' h3, one_mul]
    exact Nat.dvd_mul_left g b'
  · intro h
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h k) a

open scoped Classical in
lemma sum_moebius_pow_dvd {k N n : ℕ} (hk : 1 ≤ k) (hn : n ∈ Ioc 0 N) :
    ∑ d ∈ Ioc 0 N with d ^ k ∣ n, (μ d : ℤ) = if KFree k n then 1 else 0 := by
  rw [mem_Ioc] at hn
  obtain ⟨b, a, hb0, rfl, ha⟩ := exists_pow_mul hk hn.1
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
  have e : {d ∈ Ioc 0 N | d ^ k ∣ b ^ k * a} = b.divisors := by
    ext d
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors, pow_dvd_iff ha hb0]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hb0.ne'⟩
    · rintro ⟨h, -⟩
      refine ⟨⟨Nat.pos_of_dvd_of_pos h hb0, ?_⟩, h⟩
      have h1 := Nat.le_of_dvd hb0 h
      have h2 : b ≤ b ^ k * a := by
        calc b = b ^ 1 * 1 := by ring
          _ ≤ b ^ k * a := Nat.mul_le_mul (Nat.pow_le_pow_right hb0 hk) ha0
      omega
  rw [e, ElementaryEstimates.sum_divisors_moebius]
  have hsq : KFree k (b ^ k * a) ↔ b = 1 := by
    constructor
    · intro h; exact h b (Dvd.intro a rfl)
    · rintro rfl; simpa using ha
  by_cases hb1 : b = 1
  · subst hb1; simp [ha]
  · have hns : ¬KFree k (b ^ k * a) := fun h => hb1 (hsq.mp h)
    simp only [hb1, hns, ↓reduceIte]

open scoped Classical in
/-- `#{n ≤ N : n k-free} = ∑_{d ≤ N} μ(d) ⌊N/d^k⌋`. -/
theorem card_kfree_eq {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ((#{n ∈ Ioc 0 N | KFree k n} : ℕ) : ℤ) =
      ∑ d ∈ Ioc 0 N, (μ d : ℤ) * ((N / d ^ k : ℕ) : ℤ) := by
  rw [card_filter, Nat.cast_sum]
  have h1 : ∀ n ∈ Ioc 0 N, (((if KFree k n then 1 else 0 : ℕ)) : ℤ) =
      ∑ d ∈ Ioc 0 N, if d ^ k ∣ n then (μ d : ℤ) else 0 := by
    intro n hn
    rw [← sum_filter, sum_moebius_pow_dvd hk hn]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

/-- The summand `μ(d) ⌊N/d^k⌋ / N`. -/
noncomputable def F (k N d : ℕ) : ℝ := (μ d : ℝ) * ((N / d ^ k : ℕ) : ℝ) / N

lemma abs_F_le (k N d : ℕ) : |F k N d| ≤ 1 / (d : ℝ) ^ k := by
  unfold F
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_div, abs_mul, abs_of_pos hN0, Nat.abs_cast, div_le_iff₀ hN0]
  have h1 : |(μ d : ℝ)| ≤ 1 := by
    have := abs_moebius_le_one (n := d)
    exact_mod_cast this
  have h2 : ((N / d ^ k : ℕ) : ℝ) ≤ N / (d : ℝ) ^ k := by
    have := Nat.cast_div_le (m := N) (n := d ^ k) (α := ℝ)
    push_cast at this; exact this
  calc |(μ d : ℝ)| * ((N / d ^ k : ℕ) : ℝ) ≤ 1 * (N / (d : ℝ) ^ k) :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 / (d : ℝ) ^ k * N := by ring

lemma tendsto_F {k : ℕ} (d : ℕ) :
    Tendsto (fun N => F k N d) atTop (𝓝 ((μ d : ℝ) / (d : ℝ) ^ k)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [F]
  have hd0 : (0 : ℝ) < (d : ℝ) ^ k := by positivity
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun N : ℕ => 1 / (d : ℝ) ^ k - 1 / N) atTop (𝓝 (1 / (d : ℝ) ^ k)) := by
    have := (tendsto_const_nhds (x := 1 / (d : ℝ) ^ k)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hN)
    rwa [sub_zero] at this
  have hfl : Tendsto (fun N : ℕ => ((N / d ^ k : ℕ) : ℝ) / N) atTop (𝓝 (1 / (d : ℝ) ^ k)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [le_div_iff₀ hN0, sub_mul, div_mul_cancel₀ _ hN0.ne']
      have h := Nat.lt_div_mul_add (a := N) (b := d ^ k) (by positivity)
      have h' : (N : ℝ) < ((N / d ^ k : ℕ) : ℝ) * (d : ℝ) ^ k + (d : ℝ) ^ k := by
        exact_mod_cast h
      rw [div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ hd0]
      nlinarith
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_iff₀ hN0, div_mul_eq_mul_div, one_mul]
      have := Nat.cast_div_le (m := N) (n := d ^ k) (α := ℝ)
      push_cast at this; exact this
  have := hfl.const_mul (μ d : ℝ)
  rw [mul_one_div] at this
  refine this.congr fun N => ?_
  unfold F; ring

lemma summable_inv_pow {k : ℕ} (hk : 2 ≤ k) : Summable fun d : ℕ => 1 / (d : ℝ) ^ k := by
  simpa using Real.summable_one_div_nat_pow.2 (by omega : 1 < k)

open scoped Classical in
lemma tsum_F {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑' d, F k N d = ((#{n ∈ Ioc 0 N | KFree k n} : ℕ) : ℝ) / N := by
  rw [tsum_eq_sum (s := Ioc 0 N)]
  · have h := congrArg (Int.cast : ℤ → ℝ) (card_kfree_eq hk N)
    push_cast at h
    rw [h, sum_div]
    rfl
  · intro d hd
    rw [mem_Ioc, not_and_or, not_lt, not_le, Nat.le_zero] at hd
    unfold F
    rcases hd with rfl | hd
    · simp
    · have : N < d ^ k := lt_of_lt_of_le hd (by
        calc d = d ^ 1 := (pow_one d).symm
          _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hk)
      rw [Nat.div_eq_of_lt this]
      simp

open scoped Classical in
/-- **Density of `k`-free integers** (`k ≥ 2`): `#{n ≤ N : n k-free} / N → ∑ μ(d)/d^k`. -/
theorem tendsto_card_kfree_div {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => ((#{n ∈ Ioc 0 N | KFree k n} : ℕ) : ℝ) / N) atTop
      (𝓝 (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k)) := by
  have h := tendsto_tsum_of_dominated_convergence (summable_inv_pow hk)
    (fun d => tendsto_F (k := k) d) (Eventually.of_forall fun N d => by
      rw [Real.norm_eq_abs]; exact abs_F_le k N d)
  exact h.congr fun N => tsum_F (by omega) N

/-- `∑ μ(d)/d^k = 1/ζ(k)` for `k ≥ 2`. -/
theorem tsum_moebius_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) = (riemannZeta k)⁻¹ := by
  have hs : 1 < (k : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast hk
  have h1 := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs] at h1
  rw [← eq_inv_of_mul_eq_one_right h1, LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun d => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [LSeries.term_of_ne_zero hd.ne', Complex.cpow_natCast]
  push_cast
  rfl

end KFreeDensity
