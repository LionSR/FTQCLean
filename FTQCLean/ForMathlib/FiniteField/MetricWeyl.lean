/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WeylCriterion
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Weyl's metric equidistribution theorem

For every sequence of distinct integers `a n`, the sequence `a n • x` is equidistributed in
`ℝ/ℤ` for Haar-almost every `x`. In particular `bⁿ x` is equidistributed for almost every
`x` and every integer `b ≥ 2`.

Proof (Weyl 1916). Fix `k ≠ 0` and let `S_N(x) = ∑_{n<N} e(k a_n x)`. By orthogonality of
characters `∫ |S_N|² = N`. Along the squares `N = (m+1)²` this gives
`∫ ∑_m |S_N|²/N² = ∑_m 1/(m+1)² < ∞`, so `S_N / N → 0` along the squares almost everywhere.
Between consecutive squares `|S_N / N|` changes by at most `2/√N`. Intersect over the
countably many `k` and apply Weyl's criterion.

## Main results

* `MetricWeyl.integral_sq_S`: `∫ |∑_{n<N} e(k a_n x)|² dx = N`.
* `MetricWeyl.ae_tendsto_squares`: almost-everywhere decay along squares.
* `MetricWeyl.tendsto_of_squares`: interpolation between consecutive squares.
* `MetricWeyl.ae_equidistributed`: Weyl's metric theorem.
* `MetricWeyl.ae_equidistributed_pow`: `bⁿ x` is equidistributed for a.e. `x`.
-/

open MeasureTheory Filter Topology Finset AddCircle ComplexConjugate

namespace MetricWeyl

local notation "𝕋" => AddCircle (1 : ℝ)

open WeylCriterion

lemma fourier_zsmul (k j : ℤ) (x : 𝕋) : fourier k (j • x) = fourier (k * j) x := by
  rw [fourier_apply, fourier_apply, smul_smul]

lemma integral_mul_conj (j j' : ℤ) :
    ∫ x, fourier (T := 1) j x * conj (fourier j' x) ∂haarAddCircle = if j = j' then 1 else 0 := by
  have e : (fun x : 𝕋 => fourier j x * conj (fourier j' x)) = fun x => fourier (j - j') x := by
    funext x
    rw [← fourier_neg, sub_eq_add_neg, fourier_add]
  rw [e, WeylEquidistribution.integral_fourier]
  simp only [sub_eq_zero]

/-- The exponential sum `∑_{n < N} e(k a_n x)`. -/
noncomputable def S (a : ℕ → ℤ) (k : ℤ) (N : ℕ) (x : 𝕋) : ℂ :=
  ∑ n ∈ range N, fourier (k * a n) x

lemma continuous_S (a : ℕ → ℤ) (k : ℤ) (N : ℕ) : Continuous (S a k N) :=
  continuous_finsetSum _ fun n _ => (fourier (k * a n)).continuous

lemma integral_sq_S {a : ℕ → ℤ} (ha : Function.Injective a) {k : ℤ} (hk : k ≠ 0) (N : ℕ) :
    ∫ x, ‖S a k N x‖ ^ 2 ∂haarAddCircle = N := by
  have hint : ∀ j j' : ℤ, Integrable (fun x : 𝕋 => fourier j x * conj (fourier j' x))
      haarAddCircle := fun j j' =>
    ((fourier j).continuous.mul (Complex.continuous_conj.comp (fourier j').continuous)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : ∫ x, ((‖S a k N x‖ ^ 2 : ℝ) : ℂ) ∂haarAddCircle = N := by
    have e : (fun x => ((‖S a k N x‖ ^ 2 : ℝ) : ℂ)) = fun x => ∑ n ∈ range N,
        ∑ n' ∈ range N, fourier (k * a n) x * conj (fourier (k * a n') x) := by
      funext x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', S, map_sum, sum_mul_sum]
    rw [e, integral_finsetSum _ fun n _ => integrable_finsetSum _ fun n' _ => hint _ _]
    simp_rw [integral_finsetSum _ fun n' _ => hint _ _, integral_mul_conj]
    have hinj : ∀ n n' : ℕ, (k * a n = k * a n') ↔ n = n' := fun n n' =>
      ⟨fun h => ha (mul_left_cancel₀ hk h), fun h => by rw [h]⟩
    simp_rw [hinj]
    rw [Finset.sum_congr rfl fun n hn => Finset.sum_ite_eq (range N) n fun _ => (1 : ℂ)]
    rw [Finset.sum_congr rfl fun n hn => ite_eq_left_of_eq_true _ _ (eq_true hn)]
    simp
  rw [integral_complex_ofReal] at hc
  exact_mod_cast hc

lemma summable_inv_sq : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr fun m => ?_
  push_cast
  rfl

/-- Along the squares `N = (m + 1)²` the normalized sums tend to `0` almost everywhere. -/
lemma ae_tendsto_squares {a : ℕ → ℤ} (ha : Function.Injective a) {k : ℤ} (hk : k ≠ 0) :
    ∀ᵐ x ∂(haarAddCircle : Measure 𝕋), Tendsto (fun m : ℕ =>
      ‖S a k ((m + 1) ^ 2) x‖ ^ 2 / (((m + 1) ^ 2 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  set g : ℕ → 𝕋 → ℝ := fun m x => ‖S a k ((m + 1) ^ 2) x‖ ^ 2 / (((m + 1) ^ 2 : ℕ) : ℝ) ^ 2
  have hg0 : ∀ m x, 0 ≤ g m x := fun m x => by positivity
  have hgc : ∀ m, Continuous (g m) := fun m => ((continuous_S a k _).norm.pow 2).div_const _
  have hint : ∀ m, ∫ x, g m x ∂haarAddCircle = 1 / ((m : ℝ) + 1) ^ 2 := by
    intro m
    rw [integral_div, integral_sq_S ha hk]
    push_cast
    field_simp
  have hlint : ∀ m, ∫⁻ x, ENNReal.ofReal (g m x) ∂haarAddCircle =
      ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2) := by
    intro m
    rw [← hint m, ofReal_integral_eq_lintegral_ofReal
      ((hgc m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall (hg0 m))]
  have hmeas : ∀ m, AEMeasurable (fun x => ENNReal.ofReal (g m x)) haarAddCircle :=
    fun m => (hgc m).measurable.ennreal_ofReal.aemeasurable
  have hsum : ∫⁻ x, ∑' m, ENNReal.ofReal (g m x) ∂haarAddCircle ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    simp_rw [hlint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_inv_sq]
    exact ENNReal.ofReal_ne_top
  have hae := ae_lt_top' (AEMeasurable.tsum hmeas) hsum
  filter_upwards [hae] with x hx
  have h := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  refine h2.congr fun m => ?_
  rw [Function.comp_apply, ENNReal.toReal_ofReal (hg0 m x)]

lemma tendsto_sqrt_sub_one : Tendsto (fun N : ℕ => Nat.sqrt N - 1) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨(b + 1) ^ 2, fun N hN => ?_⟩
  have := Nat.le_sqrt'.2 hN
  omega

/-- Interpolation between consecutive squares for averages of bounded sequences. -/
lemma tendsto_of_squares (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    (h : Tendsto (fun m : ℕ => ‖∑ n ∈ range ((m + 1) ^ 2), z n‖ / (((m + 1) ^ 2 : ℕ) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖∑ n ∈ range N, z n‖ / N) atTop (𝓝 0) := by
  set u : ℕ → ℝ := fun m =>
    ‖∑ n ∈ range ((m + 1) ^ 2), z n‖ / (((m + 1) ^ 2 : ℕ) : ℝ) + 2 / ((m : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [u] using h.add h2
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_
    (hu.comp tendsto_sqrt_sub_one)
  filter_upwards [eventually_ge_atTop 1] with N hN
  set s := Nat.sqrt N
  have hs : 1 ≤ s := Nat.sqrt_pos.2 hN
  have hs1 : s - 1 + 1 = s := by omega
  have hsN : s ^ 2 ≤ N := Nat.sqrt_le' N
  have hNs : N < (s + 1) ^ 2 := Nat.lt_succ_sqrt' N
  rw [Function.comp_apply]
  simp only [u]
  rw [hs1]
  have hsplit : ∑ n ∈ range N, z n = ∑ n ∈ range (s ^ 2), z n + ∑ n ∈ Ico (s ^ 2) N, z n :=
    (sum_range_add_sum_Ico _ hsN).symm
  have htail : ‖∑ n ∈ Ico (s ^ 2) N, z n‖ ≤ 2 * s := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun n _ => hz n).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have : N - s ^ 2 ≤ 2 * s := by
      have : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs2pos : (0 : ℝ) < ((s ^ 2 : ℕ) : ℝ) := by positivity
  have hsN' : ((s ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hsN
  have hcast : ((s : ℕ) : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hs1.symm
  rw [← hcast, hsplit]
  calc ‖∑ n ∈ range (s ^ 2), z n + ∑ n ∈ Ico (s ^ 2) N, z n‖ / N
      ≤ (‖∑ n ∈ range (s ^ 2), z n‖ + 2 * s) / N := by
        gcongr
        exact (norm_add_le _ _).trans (by linarith)
    _ = ‖∑ n ∈ range (s ^ 2), z n‖ / N + 2 * s / N := add_div _ _ _
    _ ≤ ‖∑ n ∈ range (s ^ 2), z n‖ / ((s ^ 2 : ℕ) : ℝ) + 2 / s := by
        refine add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hs2pos hsN') ?_
        have hspos : (0 : ℝ) < s := by exact_mod_cast hs
        rw [div_le_div_iff₀ hNpos hspos]
        have : (s : ℝ) ^ 2 ≤ N := by exact_mod_cast hsN
        nlinarith

lemma avg_eq (a : ℕ → ℤ) (k : ℤ) (x : 𝕋) (N : ℕ) :
    avg (fun n => a n • x) (fourier k) N = S a k N x / N := by
  rw [avg, S]
  congr 1
  exact sum_congr rfl fun n _ => fourier_zsmul k (a n) x

/-- **Weyl's metric theorem**: for any sequence of distinct integers `a n`, the sequence
`a n • x` is equidistributed for Haar-almost every `x ∈ ℝ/ℤ`. -/
theorem ae_equidistributed {a : ℕ → ℤ} (ha : Function.Injective a) :
    ∀ᵐ x ∂(haarAddCircle : Measure 𝕋), Equidistributed fun n => a n • x := by
  have h : ∀ k : ℤ, ∀ᵐ x ∂(haarAddCircle : Measure 𝕋),
      k ≠ 0 → Tendsto (avg (fun n => a n • x) (fourier k)) atTop (𝓝 0) := by
    intro k
    by_cases hk : k = 0
    · exact Eventually.of_forall fun x h => absurd hk h
    filter_upwards [ae_tendsto_squares ha hk] with x hx _
    have hsq : Tendsto (fun m : ℕ => ‖S a k ((m + 1) ^ 2) x‖ / (((m + 1) ^ 2 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have h1 := hx.sqrt
      rw [Real.sqrt_zero] at h1
      refine h1.congr fun m => ?_
      rw [← div_pow, Real.sqrt_sq (by positivity)]
    have h2 := tendsto_of_squares (fun n => fourier (k * a n) x)
      (fun n => (Circle.norm_coe _).le) hsq
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h2.congr fun N => ?_
    rw [avg_eq, norm_div, Complex.norm_natCast]
    rfl
  filter_upwards [ae_all_iff.2 h] with x hx
  exact (equidistributed_iff _).2 hx

/-- For every integer `b ≥ 2`, `bⁿ x` is equidistributed for almost every `x`. -/
theorem ae_equidistributed_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ᵐ x ∂(haarAddCircle : Measure 𝕋), Equidistributed fun n => ((b : ℤ) ^ n) • x := by
  refine ae_equidistributed fun m n h => ?_
  have h' : b ^ m = b ^ n := by exact_mod_cast h
  exact Nat.pow_right_injective hb h'

end MetricWeyl
