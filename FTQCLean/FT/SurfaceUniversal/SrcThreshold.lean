/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.SrcFactory

/-!
# The threshold and the choice of distance and factory level

The arithmetic of the threshold with thirty inputs per round of distillation: the 15-to-1 round
takes fifteen `|T⟩` and fifteen `|Y⟩` inputs, so a round of the factory of level `k + 1` fails with
weight `3 (δ + C(30, 3) u³) + (δ + 30 u)³`.

* `factoryBound30_le`: the closed form of this recursion, with `3 C(30, 3) + 4 · 30³ = 120180`.
* `exists_distance_le_log_two`: a distance `d ≥ 2`, logarithmic in `1 / η`, with
  `c d³ ρ^d ≤ η`.
* `surface_threshold_numbers30`: the distance `K + 2` and the factory level `r`, with
  `K + 2, 3 ^ r ≤ a log (N / ε) + b`, that suffice for `N` operations;
  `surface_threshold_numbers30_sq`: the same for `k N²` operations.
* `pthSrc`: the explicit threshold, and `round15`, `round7`: the rounds chosen once and for all.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (eq. (17.13), Protocol 17.7) and Theorem 10.4.
-/

open Finset Matrix

/-- `exists_distance_le_log` with `d ≥ 2` (so that a grown patch of size `d - 1 ≥ 1` exists). -/
theorem SurfaceComputation.exists_distance_le_log_two {c ρ η : ℝ} (hc : 0 ≤ c) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ d : ℕ, 2 ≤ d ∧ c * (d : ℝ) ^ 3 * ρ ^ d ≤ η ∧
      (d : ℝ) ≤ max 2 (2 / Real.log ρ⁻¹ * Real.log (48 * c / (Real.log ρ⁻¹ ^ 3 * η)) + 1) := by
  set s := Real.log ρ⁻¹ with hs
  have hs0 : 0 < s := Real.log_pos ((one_lt_inv₀ hρ0).mpr hρ1)
  set K := 48 * c / (s ^ 3 * η) with hK
  set x := 2 / s * Real.log K with hx
  refine ⟨max 2 ⌈x⌉₊, le_max_left _ _, ?_, ?_⟩
  · set d := max 2 ⌈x⌉₊
    have hd : x ≤ d := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right _ _)
    have hcube : (d : ℝ) ^ 3 ≤ 48 / s ^ 3 * Real.exp (s * d / 2) := by
      have h := Real.pow_div_factorial_le_exp (x := s * d / 2) (by positivity) 3
      have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf, div_le_iff₀ (by norm_num)] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [h]
    have hρd : ρ ^ d = Real.exp (-(s * d)) := by
      have hsl : s = -Real.log ρ := by rw [hs, Real.log_inv]
      rw [hsl, show -(-Real.log ρ * d) = d * Real.log ρ by ring, Real.exp_natCast_mul,
        Real.exp_log hρ0]
    have hexp : Real.exp (s * d / 2) * Real.exp (-(s * d)) = Real.exp (-(s * d / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hmain : c * (d : ℝ) ^ 3 * ρ ^ d ≤ c * (48 / s ^ 3) * Real.exp (-(s * d / 2)) := by
      rw [hρd, ← hexp]
      have := mul_le_mul_of_nonneg_left hcube hc
      have h2 : 0 ≤ Real.exp (-(s * d)) := (Real.exp_pos _).le
      calc c * (d : ℝ) ^ 3 * Real.exp (-(s * d))
          ≤ c * (48 / s ^ 3 * Real.exp (s * d / 2)) * Real.exp (-(s * d)) :=
            mul_le_mul_of_nonneg_right this h2
        _ = _ := by ring
    refine hmain.trans ?_
    rcases hc.eq_or_lt with hc0 | hc0
    · rw [← hc0]; simp [hη.le]
    · have hK0 : 0 < K := by positivity
      have hKe : c * (48 / s ^ 3) = K * η := by
        rw [hK]; field_simp
      rw [hKe]
      have hlog : Real.log K ≤ s * d / 2 := by
        have : Real.log K = s * x / 2 := by rw [hx]; field_simp
        rw [this]
        have := mul_le_mul_of_nonneg_left hd hs0.le
        linarith
      have : K * Real.exp (-(s * d / 2)) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
          _ ≤ Real.exp (s * d / 2) := Real.exp_le_exp.mpr hlog
          _ = 1 * Real.exp (s * d / 2) := (one_mul _).symm
      calc K * η * Real.exp (-(s * ↑d / 2)) = η * (K * Real.exp (-(s * d / 2))) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left this hη.le
        _ = η := mul_one η
  · push_cast
    refine max_le (le_max_left _ _) ?_
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Nat.ceil_eq_zero.mpr hx0]
      simp
    · exact le_max_of_le_right (Nat.ceil_lt_add_one hx0.le).le

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

/-- **Closed form of the factory bound with thirty inputs**: with the
constant `120180 = 3 C(30, 3) + 4 · 30³`. -/
theorem factoryBound30_le {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ)
    (hD : 32 * 120180 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1) :
    ∀ k, factoryBound 30 3 3 ε₀ δ k ≤
      ε₀ * (4 * 120180 * ε₀ ^ 2) ^ ((3 ^ k - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3)
  | 0 => by
    simp only [factoryBound, pow_zero, Nat.sub_self, Nat.zero_div, mul_one]
    have : 0 ≤ 3 * δ + 4 * δ ^ 3 := by positivity
    linarith
  | k + 1 => by
    set D := 3 * δ + 4 * δ ^ 3 with hDdef
    set u := factoryBound 30 3 3 ε₀ δ k with hu
    set x := ε₀ * (4 * 120180 * ε₀ ^ 2) ^ ((3 ^ k - 1) / 2) with hx
    have hD0 : 0 ≤ D := by positivity
    have hu0 : 0 ≤ u := factoryBound_nonneg hε hδ k
    have hx0 : 0 ≤ x := by positivity
    have ih : u ≤ x + 2 * D := factoryBound30_le hε hδ hD k
    have hstep : factoryBound 30 3 3 ε₀ δ (k + 1) ≤ D + 120180 * u ^ 3 := by
      simp only [factoryBound]
      rw [← hu]
      have h1 := add_pow_three_le hδ (by positivity : (0 : ℝ) ≤ 30 * u)
      have hc : ((30 : ℕ).choose 3 : ℝ) = 4060 := by
        norm_num [Nat.choose_eq_descFactorial_div_factorial]
      push_cast at h1 ⊢
      rw [hc]
      nlinarith
    have hcube : u ^ 3 ≤ 4 * (x ^ 3 + (2 * D) ^ 3) :=
      (pow_le_pow_left₀ hu0 ih 3).trans (add_pow_three_le hx0 (by positivity))
    have hsmall : 32 * 120180 * D ^ 3 ≤ D := by
      have := mul_le_mul_of_nonneg_right hD hD0
      nlinarith
    have hx3 : 4 * 120180 * x ^ 3 =
        ε₀ * (4 * 120180 * ε₀ ^ 2) ^ ((3 ^ (k + 1) - 1) / 2) := by
      rw [three_pow_half_succ, pow_succ (4 * 120180 * ε₀ ^ 2) (3 * ((3 ^ k - 1) / 2)), pow_mul',
        hx]
      ring
    rw [← hx3]
    nlinarith

/-- **The choice of distance and level with thirty inputs per round** (as
`surface_threshold_numbers`), with distance at least two. -/
theorem surface_threshold_numbers30 {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 120180 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        cG * N * uniformBound c Δ p (K + 2) +
          N * factoryBound 30 3 3 ε₀ (cR * uniformBound c Δ p (K + 2)) r ≤ ε := by
  set ρ := 2 * Real.exp 1 * Δ * Real.sqrt p with hρdef
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hρ0 : 0 < ρ := by have := Real.sqrt_pos.2 hp; positivity
  set s := Real.log ρ⁻¹ with hs
  have hs0 : 0 < s := Real.log_pos ((one_lt_inv₀ hρ0).mpr hr)
  set c' := c / (Real.exp 1 * Δ * (1 - ρ)) with hc'def
  have hc' : 0 ≤ c' := by
    have : 0 < 1 - ρ := by linarith
    positivity
  set M := 2 * (cG + 8 * cR) + 8000 * cR + 1 with hMdef
  have hM : 0 < M := by positivity
  set X := 48 * c' * M / s ^ 3 with hX
  set q := 4 * 120180 * ε₀ ^ 2 with hqdef
  have hq0 : 0 < q := by positivity
  set Lq := Real.log q⁻¹ with hLq
  have hLq0 : 0 < Lq := Real.log_pos ((one_lt_inv₀ hq0).mpr hq)
  have hlq : Real.log q = -Lq := by rw [hLq, Real.log_inv, neg_neg]
  refine ⟨max (2 / s) (6 / Lq),
    max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9), ?_⟩
  intro N ε hN hε hε1
  set Y := (N : ℝ) / ε with hYdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hY : 1 ≤ Y := by rw [hYdef, le_div_iff₀ hε]; linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have ha1 : 2 / s ≤ max (2 / s) (6 / Lq) := le_max_left _ _
  have ha2 : 6 / Lq ≤ max (2 / s) (6 / Lq) := le_max_right _ _
  have hb1 : 2 / s * |Real.log X| + 2 ≤
      max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9) := le_max_left _ _
  have hb2 : 6 * |Real.log (2 * ε₀)| / Lq + 9 ≤
      max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9) := le_max_right _ _
  set η := ε / (N * M) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨d, hd2, hdβ, hdlog⟩ := exists_distance_le_log_two hc' hρ0 hr hη
  obtain ⟨K, rfl⟩ : ∃ K, d = K + 2 := ⟨d - 2, by omega⟩
  have hXY : 48 * c' / (Real.log ρ⁻¹ ^ 3 * η) = X * Y := by
    rw [hX, hYdef, hηdef, ← hs]
    field_simp
  have hlogXY : Real.log (X * Y) ≤ |Real.log X| + Real.log Y := by
    rcases eq_or_ne X 0 with h0 | h0
    · rw [h0, zero_mul, Real.log_zero]
      positivity
    · rw [Real.log_mul h0 (by positivity)]
      linarith [le_abs_self (Real.log X)]
  set β := uniformBound c Δ p (K + 2) with hβdef
  have hβeq : β = c' * ((K + 2 : ℕ) : ℝ) ^ 3 * ρ ^ (K + 2) := uniformBound_eq c hΔ (K + 2) hr
  have hβ : β ≤ η := hβeq ▸ hdβ
  have hβ0 : 0 ≤ β := by rw [hβeq]; positivity
  set x := ε / (2 * N * ε₀) with hxdef
  have hx : 0 < x := by positivity
  obtain ⟨j, hqj, hjlog⟩ := exists_pow_le_of_log hq0 hq hx
  obtain ⟨r, hr1, hr2⟩ := exists_three_pow j
  have hlogx : Real.log x / Real.log q ≤ (Real.log Y + |Real.log (2 * ε₀)|) / Lq := by
    have hxe : x = (2 * ε₀ * Y)⁻¹ := by
      rw [hxdef, hYdef]
      field_simp
    rw [hxe, Real.log_inv, Real.log_mul (by positivity) (by positivity), hlq, neg_div_neg_eq]
    apply div_le_div_of_nonneg_right _ hLq0.le
    linarith [le_abs_self (Real.log (2 * ε₀))]
  have hj : (j : ℝ) ≤ (Real.log Y + |Real.log (2 * ε₀)|) / Lq + 1 := by
    refine hjlog.trans ?_
    gcongr
    exact max_le (by positivity) hlogx
  refine ⟨K, r, ?_, ?_, ?_⟩
  · rw [hXY] at hdlog
    refine hdlog.trans (max_le ?_ ?_)
    · have : 0 ≤ max (2 / s) (6 / Lq) * Real.log Y := by
        have := le_trans (by positivity : (0 : ℝ) ≤ 2 / s) ha1
        positivity
      linarith [hb1, (by positivity : (0 : ℝ) ≤ 2 / s * |Real.log X|)]
    · have h1 : 2 / s * Real.log (X * Y) ≤ 2 / s * (|Real.log X| + Real.log Y) := by
        gcongr
      have h2 : 2 / s * Real.log Y ≤ max (2 / s) (6 / Lq) * Real.log Y :=
        mul_le_mul_of_nonneg_right ha1 hlogY
      nlinarith
  · have h3 : (3 : ℝ) ^ r ≤ 3 * (2 * j + 1) := by exact_mod_cast hr2
    have h4 : (3 : ℝ) * (2 * j + 1) ≤
        6 / Lq * Real.log Y + (6 * |Real.log (2 * ε₀)| / Lq + 9) := by
      have e : (6 : ℝ) * ((Real.log Y + |Real.log (2 * ε₀)|) / Lq + 1) + 3 =
          6 / Lq * Real.log Y + (6 * |Real.log (2 * ε₀)| / Lq + 9) := by
        ring
      have e2 : (3 : ℝ) * (2 * j + 1) = 6 * j + 3 := by ring
      linarith
    have h5 : 6 / Lq * Real.log Y ≤ max (2 / s) (6 / Lq) * Real.log Y :=
      mul_le_mul_of_nonneg_right ha2 hlogY
    linarith
  · set δ := cR * β with hδdef
    have hδ0 : 0 ≤ δ := by positivity
    have hδs : δ ≤ 1 / 8000 := by
      have h2 : η ≤ 1 / M := by
        rw [hηdef, div_le_div_iff₀ (by positivity) hM, one_mul]
        exact mul_le_mul_of_nonneg_right (hε1.trans hN1) hM.le
      have h3 : cR * (1 / M) ≤ 1 / 8000 := by
        rw [mul_one_div, div_le_div_iff₀ hM (by norm_num)]
        linarith
      calc δ ≤ cR * η := mul_le_mul_of_nonneg_left hβ hcR
        _ ≤ cR * (1 / M) := mul_le_mul_of_nonneg_left h2 hcR
        _ ≤ 1 / 8000 := h3
    have hD4 : 3 * δ + 4 * δ ^ 3 ≤ 4 * δ := by
      have hsq : δ ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hδ0 hδs 2
        norm_num at this ⊢
        linarith
      have e : δ ^ 3 = δ * δ ^ 2 := by ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_left hsq hδ0]
    have hD : 32 * 120180 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 3 * δ + 4 * δ ^ 3 := by positivity
      have : (3 * δ + 4 * δ ^ 3) ^ 2 ≤ (4 / 8000) ^ 2 := by
        apply pow_le_pow_left₀ h0
        linarith
      calc 32 * 120180 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 32 * 120180 * (4 / 8000) ^ 2 := by gcongr
        _ ≤ 1 := by norm_num
    have hqJ : q ^ ((3 ^ r - 1) / 2) ≤ q ^ j :=
      pow_le_pow_of_le_one hq0.le hq.le (by omega)
    have hslotb : factoryBound 30 3 3 ε₀ δ r ≤ ε / (2 * N) + 8 * δ := by
      have h1 : ε₀ * q ^ ((3 ^ r - 1) / 2) ≤ ε₀ * x :=
        mul_le_mul_of_nonneg_left (hqJ.trans hqj) hε₀.le
      have h2 : ε₀ * x = ε / (2 * N) := by rw [hxdef]; field_simp
      have hfb : factoryBound 30 3 3 ε₀ δ r ≤
          ε₀ * q ^ ((3 ^ r - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3) := factoryBound30_le hε₀.le hδ0 hD r
      linarith
    have hfin : cG * N * β + N * (ε / (2 * N) + 8 * δ) ≤ ε := by
      have e1 : (N : ℝ) * (ε / (2 * N)) = ε / 2 := by field_simp
      have e2 : (cG + 8 * cR) * N * η ≤ ε / 2 := by
        rw [hηdef]
        have : (cG + 8 * cR) * N * (ε / (N * M)) = (cG + 8 * cR) / M * ε := by
          field_simp
        rw [this]
        have : (cG + 8 * cR) / M ≤ 1 / 2 := by
          rw [div_le_iff₀ hM]
          linarith
        calc (cG + 8 * cR) / M * ε ≤ 1 / 2 * ε := mul_le_mul_of_nonneg_right this hε.le
          _ = ε / 2 := by ring
      have e3 : (cG + 8 * cR) * N * β ≤ (cG + 8 * cR) * N * η :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      calc cG * N * β + N * (ε / (2 * N) + 8 * δ)
          = (cG + 8 * cR) * N * β + N * (ε / (2 * N)) := by rw [hδdef]; ring
        _ ≤ (cG + 8 * cR) * N * η + ε / 2 := by rw [e1]; linarith
        _ ≤ ε := by linarith
    have hu : N * factoryBound 30 3 3 ε₀ δ r ≤ N * (ε / (2 * N) + 8 * δ) :=
      mul_le_mul_of_nonneg_left hslotb hNpos.le
    linarith

/-- **The choice of distance and level for `k N²` operations**, with the same logarithmic growth in
`N / ε`: a program of `N` operations on at most `N` qubits has at most `k N²` operations when the
waiting patches are counted. -/
theorem surface_threshold_numbers30_sq {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 120180 * ε₀ ^ 2 < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        k * (N : ℝ) ^ 2 * (uniformBound c Δ p (K + 2) +
          factoryBound 30 3 3 ε₀ (cR * uniformBound c Δ p (K + 2)) r) ≤ ε := by
  obtain ⟨a, b, h⟩ := surface_threshold_numbers30 hΔ hc zero_le_one hcR hp hr hε₀ hq
  refine ⟨2 * max a 0, b + max a 0 * Real.log k, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨K, r, hK, hr3, hb⟩ :=
    h (k * N ^ 2) ε (one_le_mul hk (Nat.one_le_pow _ _ hN)) hε hε1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : a * Real.log ((k * N ^ 2 : ℕ) / ε) + b ≤
      2 * max a 0 * Real.log (N / ε) + (b + max a 0 * Real.log k) := by
    have hlε : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
    have hlk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    have e1 : Real.log ((k * N ^ 2 : ℕ) / ε) = Real.log k + 2 * Real.log N - Real.log ε := by
      push_cast
      rw [Real.log_div (by positivity) hε.ne', Real.log_mul hk0.ne' (by positivity), Real.log_pow]
      norm_num
    rw [e1, Real.log_div hN0.ne' hε.ne']
    have hA : a * (Real.log k + 2 * Real.log N - Real.log ε) ≤
        max a 0 * (Real.log k + 2 * Real.log N - Real.log ε) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hB : 0 ≤ max a 0 * -Real.log ε := mul_nonneg (le_max_right _ _) hlε
    linarith
  refine ⟨K, r, hK.trans hlog, hr3.trans hlog, le_of_eq_of_le ?_ hb⟩
  push_cast
  ring

/-- **The threshold of the constructed library**: below it the cluster bounds of the library
(degree `40`), of the growth (degree `20` with margin `1 / 4`) and the factory bound with leaf
weight `injWeight 0 p` converge. -/
noncomputable def pthSrc : ℝ :=
  min ((2 * Real.exp 1 * 80) ^ 2)⁻¹ (700 * SurfaceDelivery.injWeight 0 1)⁻¹

/-- The threshold is positive. -/
theorem pthSrc_pos : 0 < pthSrc := by
  unfold pthSrc SurfaceDelivery.injWeight
  have := Real.exp_pos 1
  apply lt_min <;> positivity

/-- Below the threshold: the library, the growth and the factory bound converge. -/
theorem lt_pthSrc {p : ℝ} (hp : 0 ≤ p) (h : p < pthSrc) :
    2 * Real.exp 1 * (40 : ℕ) * Real.sqrt p < 1 ∧
      2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4 ∧
      4 * 120180 * SurfaceDelivery.injWeight 0 p ^ 2 < 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : p < ((2 * Real.exp 1 * 80) ^ 2)⁻¹ := h.trans_le (min_le_left _ _)
  have h2 : p < (700 * SurfaceDelivery.injWeight 0 1)⁻¹ := h.trans_le (min_le_right _ _)
  have hs : Real.sqrt p < (2 * Real.exp 1 * 80)⁻¹ := by
    rw [Real.sqrt_lt' (by positivity), inv_pow]
    exact h1
  have hs' : 2 * Real.exp 1 * 80 * Real.sqrt p < 1 := by
    have := mul_lt_mul_of_pos_left hs (by positivity : (0 : ℝ) < 2 * Real.exp 1 * 80)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  refine ⟨by push_cast; nlinarith, by nlinarith, ?_⟩
  set C := SurfaceDelivery.injWeight 0 1 with hC
  have hC0 : 0 < C := by
    rw [hC]; unfold SurfaceDelivery.injWeight; positivity
  have hw : SurfaceDelivery.injWeight 0 p = C * p := by
    rw [hC]; unfold SurfaceDelivery.injWeight; ring
  have hCp : C * p < 1 / 700 := by
    have := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 700 * C)
    rw [mul_inv_cancel₀ (by positivity)] at this
    linarith
  have hCp0 : 0 ≤ C * p := by positivity
  rw [hw]
  nlinarith

/-- The 15-to-1 round chosen once and for all. -/
noncomputable def round15 : LogicalRound In15 vin15 PrepState.magicT.vec :=
  Classical.choice nonempty_round15

/-- The 7-to-1 round chosen once and for all. -/
noncomputable def round7 :
    LogicalRound (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec :=
  Classical.choice nonempty_round7

end SurfaceComputation
