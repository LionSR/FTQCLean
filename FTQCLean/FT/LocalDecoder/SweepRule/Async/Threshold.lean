/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.LogicalClass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A threshold for Toom's rule with asynchronous updates, uniform in the rate of the updates

The toric code on `(ℤ/L)^d` with qubits on the 2-faces and checks on the edges. In every small step
there are first new errors with the rate `p`. Then every face is active with probability `q`,
independently, and Toom's rule is applied to the active faces only.

* `exists_constants`: the sizes of the boxes and of the blocks, uniform in `q`.
* `async_threshold`: **the memory works for `p ≤ p₀ q`, with constants that do not depend on `q`.**
-/

open Finset

namespace SweepRule.Dim

variable {d : ℕ}

/-! ### The constants -/

/-- Slow paths, for `B` rounds with `q B ≥ Λ s`. -/
theorem slow_const {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) {s B : ℕ}
    (hB : (2 ^ (#(pairs d) - 1 + 1) * (2 * slowCount d ^ d) : ℕ) * s ≤ q * B) :
    (slowCount d : ℝ) ^ (d * s) * (1 - aloneRate d q / 2) ^ B ≤ (1 / 2) ^ s := by
  set D := #(pairs d) - 1
  set x : ℝ := (slowCount d : ℝ) ^ d
  have hx : 0 ≤ x := by positivity
  have hu := aloneRate_bounds (d := d) h0.le (by linarith : q ≤ 1)
  have h2 : q * (1 / 2) ^ D ≤ aloneRate d q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _) h0.le
  have h3 : 2 * x * s ≤ aloneRate d q / 2 * B := by
    have h4 := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ (1 / 2) ^ (D + 1) by positivity)
    have h5 : (1 / 2 : ℝ) ^ (D + 1) * 2 ^ (D + 1) = 1 := by rw [← mul_pow]; norm_num
    have h6 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ B / 2 by positivity)
    push_cast at h4
    calc _ = (1 / 2 : ℝ) ^ (D + 1) * 2 ^ (D + 1) * (2 * x * s) := by rw [h5, one_mul]
      _ ≤ (1 / 2) ^ (D + 1) * (q * B) := by linarith
      _ = q * (1 / 2) ^ D * (B / 2) := by ring
      _ ≤ _ := by linarith
  have h7 : (1 - aloneRate d q / 2) ^ B ≤ Real.exp (-(2 * x)) ^ s := by
    have h9 := Real.add_one_le_exp (-(aloneRate d q / 2))
    calc _ ≤ Real.exp (-(aloneRate d q / 2)) ^ B :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          exact Real.exp_le_exp.2 (by linarith)
  have h8 : x * Real.exp (-(2 * x)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (2 * x)]
  calc _ ≤ x ^ s * Real.exp (-(2 * x)) ^ s := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_left h7 (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h8 _

/-- Fast paths with `R ≥ 6 z` steps, where `z` is the expected number of possible steps. -/
theorem fast_const {z : ℝ} (hz : 0 ≤ z) {B R : ℕ} (h : 6 * (z * B) ≤ R) :
    z ^ R * B.choose R ≤ (1 / 2) ^ R := by
  calc _ ≤ z ^ R * (B ^ R / R.factorial) :=
        mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div R B) (by positivity)
    _ = (z * B) ^ R / R.factorial := by rw [mul_pow, mul_div_assoc]
    _ ≤ (R / 6 : ℝ) ^ R / R.factorial := by gcongr; linarith
    _ = (1 / 6) ^ R * ((R : ℝ) ^ R / R.factorial) := by rw [div_pow, div_pow, one_pow]; ring
    _ ≤ (1 / 6) ^ R * Real.exp 1 ^ R := by
        rw [← Real.exp_natCast_mul, mul_one]
        exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg R) R)
          (by positivity)
    _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _

/-- **The constants.** `K` depends only on `d`. The sizes `s`, `g`, `R`, the number `Δ` of actions
of a face in one block, and the rate `p₀` depend on `d` and `ε`, and not on `q`. -/
theorem exists_constants (hd : 0 < d) : ∃ K : ℕ, ∀ ε > (0 : ℝ), ∃ s g R Δ : ℕ, ∃ p₀ > (0 : ℝ),
    0 < Δ ∧ 2 ≤ s ∧ d * s ≤ g ∧ (g + R + 2) * 2 + s ≤ K * s ∧
    ∀ q > (0 : ℝ), q ≤ 1 / 2 → ∀ p ≤ p₀ * q,
      clockBound d s g R ⌈Δ / q⌉₊ q + errorBound d s g R ⌈Δ / q⌉₊ p ≤ ε := by
  set Λ := 2 ^ (#(pairs d) - 1 + 1) * (2 * slowCount d ^ d) + 1 with hΛ
  set ρ := 6 * (d ^ 2 * (Λ + 1)) with hρ
  have hρ1 : 0 < ρ := by positivity
  refine ⟨2 * d + 2 * ρ + 5, fun ε hε => ?_⟩
  -- the size of the boxes
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * d)
    (r := (1 / 2 : ℝ)) (by norm_num [abs_of_pos])).const_mul (2 * (d + 1 : ℝ) ^ d)
  rw [mul_zero] at hlim
  obtain ⟨s, hs2, hs⟩ := ((hlim.eventually_le_const (half_pos hε)).and
    (Filter.eventually_ge_atTop 2)).exists.imp fun _ h => h.symm
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  set W : ℕ := (s + (d * s + ρ * s + 2)) ^ d * 2 ^ d
  refine ⟨s, d * s, ρ * s, Λ * s, ε / 2 / (W * ((Λ + 1) * s) + 1), by positivity, by positivity,
    hs2, le_rfl, by nlinarith, fun q hq hq1 p hp => ?_⟩
  set B := ⌈((Λ * s : ℕ) : ℝ) / q⌉₊
  have hB1 : (Λ : ℝ) * s ≤ q * B := by
    rw [mul_comm q, ← Nat.cast_mul]
    exact (div_le_iff₀ hq).1 (Nat.le_ceil _)
  have hB2 : q * B ≤ (Λ + 1) * s := by
    have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
      (show 0 ≤ ((Λ * s : ℕ) : ℝ) / q by positivity)).le hq.le
    rw [mul_add, mul_div_cancel₀ _ hq.ne'] at this
    exact this.trans (by push_cast; linarith)
  have h1 := slow_const (d := d) hq hq1 (s := s) (B := B)
    (le_trans (by rw [hΛ]; push_cast; linarith) hB1)
  have h2 : ((d : ℝ) ^ 2 * q) ^ (ρ * s) * B.choose (ρ * s) ≤ (1 / 2) ^ s := by
    refine (fast_const (by positivity) ?_).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left s hρ1))
    have := mul_le_mul_of_nonneg_left hB2 (show (0 : ℝ) ≤ 6 * d ^ 2 by positivity)
    rw [hρ]
    push_cast
    linarith
  have h3 : clockBound d s (d * s) (ρ * s) B q ≤ ε / 2 := by
    refine le_trans ?_ hs
    have h4 : ((d * s : ℕ) + 1 : ℝ) ^ d ≤ ((d + 1) * s) ^ d :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    have h5 : (1 : ℝ) ≤ ((d + 1) * s) ^ d := one_le_pow₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
    unfold clockBound
    calc _ ≤ (s : ℝ) ^ d * (((d + 1) * s) ^ d * (1 / 2) ^ s + ((d + 1) * s) ^ d * (1 / 2) ^ s) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (h1.trans ?_) ?_) (by positivity)
          · exact le_mul_of_one_le_left (by positivity) h5
          · exact mul_le_mul h4 h2 (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, pow_mul' (s : ℝ) 2 d]; ring
  have h6 : errorBound d s (d * s) (ρ * s) B p ≤ ε / 2 := by
    have h7 : (0 : ℝ) < W * ((Λ + 1) * s) + 1 := by positivity
    calc errorBound d s (d * s) (ρ * s) B p = B * W * p := by rw [errorBound, Nat.cast_mul]
      _ ≤ B * W * (ε / 2 / (W * ((Λ + 1) * s) + 1) * q) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ε / 2 * (W * (q * B) / (W * ((Λ + 1) * s) + 1)) := by ring
      _ ≤ ε / 2 := by
          refine mul_le_of_le_one_right (by positivity) ((div_le_one h7).2 ?_)
          linarith [mul_le_mul_of_nonneg_left hB2 (Nat.cast_nonneg (α := ℝ) W)]
  linarith

/-! ### The threshold -/

open Classical in
/-- **Toom's rule with random updates protects one sector of the toric code**, uniformly in `q`.
After `T` small steps, for multiples `T` of the length `⌈Δ / q⌉` of a block, a fixed decoder that
sees the exact syndrome fails with exponentially small probability. The faces are active with the
probability `q`, independently of each other and of the local stochastic errors `P` of the rate
`p ≤ p₀ q`. The updates see the exact syndrome. The other sector and other `T` are not included. -/
theorem async_threshold (hd : 2 ≤ d) : ∃ p₀ > (0 : ℝ), ∃ Δ b L₀ : ℕ, 0 < Δ ∧ 0 < b ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ q > (0 : ℝ), q ≤ 1 / 2 → ∀ p ≥ (0 : ℝ), p ≤ p₀ * q →
      ∀ (M T : ℕ),
      T = M * ⌈Δ / q⌉₊ → ∀ P : Finset (Loc T d L) → ℝ, IsLocalStochastic P (fun _ => p) →
        ∑ ω : Finset (Act T d L) × Finset (Loc T d L) with
          ¬ ∃ C, IsChain 3 C ∧ boundary C = asyncErrors (active' ω.1) (newErrors ω.2) T +
            decoder (L / 5) (boundary (asyncErrors (active' ω.1) (newErrors ω.2) T)),
          faultWeight (fun _ => q) ω.1 * P ω.2 ≤ M * L ^ d * (1 / 2) ^ (L / b) := by
  obtain ⟨K, hK⟩ := exists_constants (d := d) (by omega)
  set x : ℝ := 1 / (12 * 5 ^ d) with hx
  have h5 : (1 : ℝ) ≤ 5 ^ d := one_le_pow₀ (by norm_num)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; linarith
  set η := x ^ (2 * boxRate d K) with hη
  obtain ⟨s, g, R, Δ, p₀, hp₀, hΔ, hs2, hg, hR, hbound⟩ := hK (η ^ (2 * K + 1) ^ d) (by positivity)
  refine ⟨p₀, hp₀, Δ, 10 * s, 10 * s * (2 * K + 2) + g + 16, hΔ, by omega, ?_⟩
  intro L _ hL q hq hq1 p hp hpq M T hT P hP
  have hrate : 0 < boxRate d K := by unfold boxRate; omega
  -- the number of boxes, and the length of the walks
  set n := L / s + 1 with hn
  set a := L / (10 * s) with ha
  have ha1 : 2 * K + 2 ≤ a := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  have hdiv : 10 * a ≤ L / s := (Nat.le_div_iff_mul_le (by omega)).2 (by
    have := Nat.div_mul_le_self L (10 * s); nlinarith)
  set l := n / 5 - 2 * K - 1 with hl
  have hsn : L ≤ s * n := by have := Nat.lt_div_mul_add (a := L) (b := s) (by omega); nlinarith
  have hsn' : s * n ≤ 2 * L := by have := Nat.div_mul_le_self L s; nlinarith
  have hnL : n ≤ L := by nlinarith
  have hrange : (g + R + 2) * n + L ≤ K * L := by
    refine le_of_mul_le_mul_left ?_ (show 0 < s by omega)
    nlinarith [Nat.mul_le_mul_left (g + R + 2) hsn', Nat.mul_le_mul_right L hR]
  have hpar : Params d L n s g R K := ⟨hd, NeZero.pos L, hsn, hg, by nlinarith⟩
  have : NeZero n := ⟨by omega⟩
  have hscale : (2 * K + l + 1) * L ≤ (L / 5 + 1) * n := by
    have e1 : 5 * (2 * K + l + 1) ≤ n := by omega
    have e2 : L ≤ 5 * (L / 5 + 1) := by omega
    nlinarith [Nat.mul_le_mul e1 e2]
  have hη1 : η ≤ 1 := pow_le_one₀ hx0.le hx1
  have hW : ∀ ω : Finset (Act T d L) × Finset (Loc T d L),
      0 ≤ faultWeight (fun _ => q) ω.1 * P ω.2 := fun ω =>
    mul_nonneg (faultWeight_nonneg (fun _ => hq.le) (fun _ => by linarith) _) (hP.nonneg _)
  have hcr := sum_crowded_le_of (T := M) hW
    (S := fun ω => badUpTo n g R ⌈Δ / q⌉₊ M (active' ω.1) (newErrors ω.2))
    (fun ω m w hw => by
      cases m with
      | zero => exact absurd hw.1 (Set.notMem_empty _)
      | succ m => exact ⟨⟨m, hw.2⟩, rfl⟩) (by positivity : 0 < η) hη1
    (fun V => by
      refine le_trans ?_ (sum_bad_le hq.le (by linarith) hP hp hsn (by omega) hrange hT.ge
        (by positivity) hη1 (hbound q hq hq1 p hpq) V)
      rw [sum_filter, sum_filter]
      refine sum_le_sum fun ω _ => ?_
      split_ifs with h1 h2
      exacts [le_rfl, absurd (fun z hz => (h1 z hz).1) h2, hW ω, le_rfl]) hrate l
  refine (sum_le_sum_of_subset_of_nonneg (fun ω hω => mem_filter.2 ⟨mem_univ _, ?_⟩)
    fun ω _ _ => hW ω).trans (hcr.trans ?_)
  · by_contra hC
    have h1 := trivial_blocks hpar hrange hnL (isChain_newErrors ω.2) (by omega) (by omega) hscale
      (by omega) hC M le_rfl
    rw [← hT] at h1
    exact (mem_filter.1 hω).2 (decoder_correct (by omega) h1)
  · have h1 : η ^ (1 / (2 * boxRate d K) : ℝ) = x := by
      have := Real.pow_rpow_inv_natCast hx0.le (n := 2 * boxRate d K) (by omega)
      rw [← this, hη]
      push_cast
      rw [one_div]
    have h2 : 6 * 5 ^ d * x = 1 / 2 := by rw [hx]; field_simp; norm_num
    rw [h1, h2]
    have h3 : (n : ℝ) ^ d ≤ L ^ d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnL) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity) (by positivity)

end SweepRule.Dim
