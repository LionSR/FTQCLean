/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.MalTower
import FTQCLean.FT.Universal.ParBook

/-!
# Theorem 10.4 with wait locations below the threshold of eq. (14.61)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 in the circuit
model of Definition 10.1, with the threshold of Theorem 14.7 and eq. (14.61) (p. 273),
Sections 13.5, 14.7.2 and 15.5.1.

`FProg.threshold_gateSet_wait` and `FProg.threshold_wait_quadratic` hold below
`wThreshold = 1 / (2 C(1363, 2) · 1836 ^ 2) ≈ 1.6 · 10⁻¹³`. This file restates them below the
two-type threshold `thrW ≥ 3.381 · 10⁻¹³` (`MalTower`): the ordinary locations below the
threshold `1 / W_mal` of eq. (14.61) for the refined malignant pairs, the injections below the
threshold `1 / 105` of eq. (14.61) for the distillation. The constant `K` of the size bound now
depends on `p`: as `p` approaches the threshold the levels and the rounds of distillation
needed grow without bound. The book allows this: its overhead depends on `p / p_T`
(Theorem 10.4, Section 14.7.2).

## Main definitions

* `FProg.errWm`: the error bound at `r` rounds and level `l` with the refined counts.

## Main statements

* `FProg.statDist_ftNoisyW_le_mal`, `FProg.exists_rl_wBound_mal`: the error, and the choice of
  `r` and `l` for a fixed `p` below `thrW`.
* `FProg.wThreshold_lt_thrW`: the new threshold is larger than `wThreshold`.
* `FProg.threshold_cliffordT_wait_mal`, `FProg.threshold_gateSet_wait_mal`,
  `FProg.threshold_wait_quadratic_mal`: Theorem 10.4 with wait locations below `thrW`.

## Remarks on the book

**Scope restriction (threshold):** the threshold is the two-type threshold `thrW` of `MalTower`
with its restrictions (refined pairs instead of minimal malignant sets, the factor `1836 ^ 2`
for wait locations, one count for every exRec type, a closed-form bound on the injection rate).
The other restrictions are those of `FProg.threshold_wait_quadratic`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Theorem 14.7 and eq. (14.61), Sections 14.7.2 and 15.5.1.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The error bound at `r` rounds and the level `l`, refined counts**, for a word of `k` gates
on `m` qubits at the rate `p`: `2 N ^ 2 (W_mal p) ^ (2 ^ l) / W_mal` for the
`N = 56 · 15 ^ r k + 7 m + 3` locations of the program, each preceded by at most `2 N` wait
locations, and the error `√X + X / 2` of the distilled magic states,
`X = k 105 ^ (2 ^ r - 1) (injW p) ^ (2 ^ r)`. -/
noncomputable def errWm (p : ℝ) (r l k m : ℕ) : ℝ :=
  2 * (locU r k m : ℝ) ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l) +
    (√(k * (105 ^ (2 ^ r - 1) * injW p ^ 2 ^ r)) +
      k * (105 ^ (2 ^ r - 1) * injW p ^ 2 ^ r) / 2)

/-- The bound on the injection rate is nonnegative below `1 / W_mal`. -/
theorem injW_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / (wMal : ℝ)) : 0 ≤ injW p := by
  have hw : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  have h : 0 < 1 - (wMal : ℝ) * p := by
    rw [lt_div_iff₀ hw] at hp
    linarith
  rw [injW_eq]
  positivity

/-- **The threshold of eq. (14.61) is larger than `wThreshold`**:
`1 / (2 C(1363, 2) · 1836 ^ 2) < 3381 · 10⁻¹⁶ ≤ thrW`. -/
theorem wThreshold_lt_thrW : wThreshold < thrW := by
  refine lt_of_lt_of_le ?_ le_thrW
  rw [wThreshold, wC_eq]
  norm_num

/-- **The error at `r` rounds and the level `l`, below the threshold of eq. (14.61)**: as
`statDist_ftNoisyW_le`, below `thrW`, with the bound `errWm`. -/
theorem statDist_ftNoisyW_le_mal (gl : List (RGate ι)) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thrW) {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errWm p r l gl.length (Fintype.card ι) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_ftW gl r l) ν
  have hC : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  obtain ⟨hp1, -⟩ := lt_of_lt_thrW hp0 hp
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_wtower_mal (uSched gl r) (isSched_uSched gl r)
    (isFull_uSched gl r) hp0 hp1 l ν' fun L => by rw [hr]; exact hν L
  set N₀ := (progKs (wordCirc gl r)
    (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 with hN₀
  set q : ℝ := injW p with hq
  set δ : ℝ := 1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l with hδ
  have hq0 : 0 ≤ q := injW_nonneg hp0 hp1
  have hδ0 : 0 ≤ δ := by positivity
  have hD : ∀ j, (uProg gl r).wlen (fun j => j.val) j ≤ 2 * N₀ := fun j =>
    ((uProg gl r).wlen_le _ j).trans (by have := j.isLt; omega)
  have hrr : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq0, hδ0]
  obtain ⟨ν₁, ho₁, hr₁⟩ := QSpec.profileReduces_wfill (uProg gl r) (fun j => j.val) hD I hrr
    ν₀ hr₀
  have h := statDist_prog_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (plain_wordCirc gl r) hq0 (by positivity : (0 : ℝ) ≤ 2 * N₀ * δ) ν₁ fun L => by
      refine (hr₁ L).trans (le_of_eq ?_)
      change (fun b => if b then q else ((2 * N₀ : ℕ) : ℝ) * δ) ((uProg gl r).injKind L) =
        if (uProg gl r).injKind L = true then q else 2 * N₀ * δ
      cases (uProg gl r).injKind L <;> simp
  have hw : wordLaw gl = (ccirc gl.get).adaptLaw (embed (cmag gl.get).ι sigmaT) :=
    (adaptLaw_ccirc_word gl).symm
  rw [Fac.dep_depth, ← hw] at h
  refine le_of_eq_of_le (congrArg (fun d => statDist d (wordLaw gl))
    (ho₁.trans (ho₀.trans ho)).symm) ?_
  have hk : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := by
    exact_mod_cast card_TIdx_le gl.get
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  have hN : (N₀ : ℝ) ≤ locU r gl.length (Fintype.card ι) := by
    exact_mod_cast length_uProg_le gl r
  have hN' : (N₀ : ℝ) * (2 * N₀ * δ) ≤ 2 * (locU r gl.length (Fintype.card ι) : ℝ) ^ 2 * δ := by
    have := mul_le_mul hN hN (Nat.cast_nonneg _) (by positivity)
    nlinarith
  unfold errWm
  refine le_trans h (add_le_add hN'
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

/-- **The number of distillation rounds below the threshold of eq. (14.61), in logs**:
`y = max 1 (log (min 1 (ε² / 16) / (k + 1)) / log (105 injW p))`. -/
noncomputable def yWm (p ε : ℝ) (k : ℕ) : ℝ :=
  max 1 (Real.log (min 1 (ε ^ 2 / 16) / (k + 1)) / Real.log (105 * injW p))

/-- **The locations of the program below the threshold of eq. (14.61), bounded in logs**:
`840 y⁴ k + 7 m + 3`, `y = yWm p ε k`. -/
noncomputable def lbWm (p ε : ℝ) (k m : ℕ) : ℝ := 840 * yWm p ε k ^ 4 * k + 7 * m + 3

/-- **The number of levels below the threshold of eq. (14.61), in logs**, for `L` locations:
`x = max 1 (log (W_mal ε / (4 L²)) / log (W_mal p))`. -/
noncomputable def xWm (p ε L : ℝ) : ℝ :=
  max 1 (Real.log ((wMal : ℝ) * ε / (4 * L ^ 2)) / Real.log ((wMal : ℝ) * p))

/-- The number `y` of distillation rounds below the threshold of eq. (14.61) is at least `1`. -/
theorem one_le_yWm (p ε : ℝ) (k : ℕ) : 1 ≤ yWm p ε k := le_max_left _ _

/-- The number `x` of levels below the threshold of eq. (14.61) is at least `1`. -/
theorem one_le_xWm (p ε L : ℝ) : 1 ≤ xWm p ε L := le_max_left _ _

/-- The bound `840 y⁴ k + 7 m + 3` on the locations is positive. -/
theorem lbWm_pos (p ε : ℝ) (k m : ℕ) : 0 < lbWm p ε k m := by
  unfold lbWm
  have := one_le_yWm p ε k
  positivity

/-- The bound on the injection rate is positive for `0 < p < 1 / W_mal`. -/
theorem injW_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / (wMal : ℝ)) : 0 < injW p := by
  have hw : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  have h : 0 < 1 - (wMal : ℝ) * p := by
    rw [lt_div_iff₀ hw] at hp
    linarith
  rw [injW_eq]
  positivity

/-- **A logarithmic quotient bounded linearly**: for `v < 0`, `c ≥ 0`, `Λ ≥ 1` and
`u ≥ -c Λ`, `max 1 (u / v) ≤ (1 + c / (-v)) Λ`. -/
theorem max_one_div_le_mul {u v c Λ : ℝ} (hv : v < 0) (hc : 0 ≤ c) (hΛ : 1 ≤ Λ)
    (hu : -(c * Λ) ≤ u) : max 1 (u / v) ≤ (1 + c / -v) * Λ := by
  have hcv : 0 ≤ c / -v := div_nonneg hc (by linarith)
  refine max_le (by nlinarith) ?_
  rw [div_le_iff_of_neg hv]
  have h : c / -v * v = -c := by
    have hv' : v ≠ 0 := hv.ne
    field_simp
  calc (1 + c / -v) * Λ * v = Λ * v + c / -v * v * Λ := by ring
    _ = Λ * v - c * Λ := by rw [h]; ring
    _ ≤ u := by nlinarith

/-- **The number of levels below the threshold of eq. (14.61), bounded linearly in `Λ`**: if
`4 L ² / (W_mal ε) ≤ S ² (c Λ) ^ 8` with `log S ≤ Λ`, `Λ ≥ 1` and `c ≥ 1`, then
`xWm p ε L ≤ (1 + (2 + 8 c) / (-log (W_mal p))) Λ` for `W_mal p < 1`. -/
theorem xWm_le_mul {p ε L S Λ c : ℝ} (hb : Real.log ((wMal : ℝ) * p) < 0) (hc : 1 ≤ c)
    (hΛ : 1 ≤ Λ) (hS0 : 0 < S) (hS : Real.log S ≤ Λ) (hL : 0 < L) (hε : 0 < ε)
    (hq : 4 * L ^ 2 / ((wMal : ℝ) * ε) ≤ S ^ 2 * (c * Λ) ^ 8) :
    xWm p ε L ≤ (1 + (2 + 8 * c) / -Real.log ((wMal : ℝ) * p)) * Λ := by
  have hC : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  have hcΛ : 0 < c * Λ := by nlinarith
  have hlog : Real.log (4 * L ^ 2 / ((wMal : ℝ) * ε)) ≤ 2 * Λ + 8 * (c * Λ) := by
    calc _ ≤ Real.log (S ^ 2 * (c * Λ) ^ 8) := Real.log_le_log (by positivity) hq
      _ = 2 * Real.log S + 8 * Real.log (c * Λ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
      _ ≤ 2 * Λ + 8 * (c * Λ) := by
          have := Real.log_le_sub_one_of_pos hcΛ
          linarith
  refine max_one_div_le_mul hb (by linarith) hΛ ?_
  rw [← inv_div, Real.log_inv]
  nlinarith

/-- **The choice of the rounds and the level below the threshold of eq. (14.61)**: as
`exists_rl_wChoice`, for `0 < p < thrW`, with the contraction `W_mal p < 1` of the ordinary
rate and `105 injW p < 1` of the distillation (`lt_of_lt_thrW`). -/
theorem exists_rl_wChoice_mal (k m : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp : p < thrW)
    (hε : 0 < ε) :
    ∃ r l : ℕ, errWm p r l k m ≤ ε ∧
      (1836 * 459 : ℝ) ^ l * (locU r k m : ℝ) ^ 2 ≤
        842724 * xWm p ε (lbWm p ε k m) ^ 20 * lbWm p ε k m ^ 2 := by
  obtain ⟨hp1, hq1⟩ := lt_of_lt_thrW hp0.le hp
  have hC : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  have hy1 := one_le_yWm p ε k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hLb := lbWm_pos p ε k m
  have hx1 := one_le_xWm p ε (lbWm p ε k m)
  -- the rounds of distillation
  have hi0 := injW_pos hp0 hp1
  have hq0 : 0 < 105 * injW p := by positivity
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  set δ := min 1 (ε ^ 2 / 16) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨r, hr1, hr2⟩ := DRec.exists_pow_two_pow_le hq0 hq1 (by positivity : 0 < δ / (k + 1))
    (by norm_num : (1 : ℝ) ≤ 15)
  change (15 : ℝ) ^ r ≤ 15 * yWm p ε k ^ Real.logb 2 15 at hr2
  have h15 : (15 : ℝ) ^ r ≤ 15 * yWm p ε k ^ 4 := by
    refine hr2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by exact_mod_cast DRec.logb_two_fifteen_le_four)
  have hloc : (locU r k m : ℝ) ≤ lbWm p ε k m := by
    unfold locU lbWm
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h15 hk]
  -- the levels
  set Lb := lbWm p ε k m
  have hc0 : 0 < (wMal : ℝ) * p := by positivity
  have hc1 : (wMal : ℝ) * p < 1 := by
    rw [lt_div_iff₀ hC] at hp1
    linarith
  obtain ⟨l, hl1, hl2⟩ := DRec.exists_pow_two_pow_le hc0 hc1
    (by positivity : 0 < (wMal : ℝ) * ε / (4 * Lb ^ 2)) (by norm_num : (1 : ℝ) ≤ 842724)
  change (842724 : ℝ) ^ l ≤ 842724 * xWm p ε Lb ^ Real.logb 2 842724 at hl2
  have hB : (842724 : ℝ) ^ l ≤ 842724 * xWm p ε Lb ^ 20 := by
    refine hl2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast logb_two_842724_le)
  have hloc0 : (0 : ℝ) ≤ locU r k m := Nat.cast_nonneg _
  have hloc2 : (locU r k m : ℝ) ^ 2 ≤ Lb ^ 2 := pow_le_pow_left₀ hloc0 hloc 2
  refine ⟨r, l, ?_, ?_⟩
  · have t1 : 2 * (locU r k m : ℝ) ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l) ≤
        ε / 2 := by
      calc 2 * (locU r k m : ℝ) ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l)
          ≤ 2 * Lb ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * ε / (4 * Lb ^ 2))) := by gcongr
        _ = ε / 2 := by field_simp; ring
    set X := (k : ℝ) * (105 ^ (2 ^ r - 1) * injW p ^ 2 ^ r)
    have hX0 : 0 ≤ X := by positivity
    have hXδ : X ≤ δ := by
      have hle : (105 : ℝ) ^ (2 ^ r - 1) * injW p ^ 2 ^ r ≤ (105 * injW p) ^ 2 ^ r := by
        calc (105 : ℝ) ^ (2 ^ r - 1) * injW p ^ 2 ^ r
            ≤ 105 ^ 2 ^ r * injW p ^ 2 ^ r :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 105) (Nat.sub_le _ _))
                (by positivity)
          _ = (105 * injW p) ^ 2 ^ r := (mul_pow _ _ _).symm
      calc X ≤ k * (δ / (k + 1)) := mul_le_mul_of_nonneg_left (hle.trans hr1) hk
        _ ≤ δ := by
            rw [mul_div_assoc', div_le_iff₀ hk1]
            nlinarith
    have hX1 : X ≤ 1 := hXδ.trans (min_le_left _ _)
    have hsq : √X ≤ ε / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [hXδ.trans (min_le_right _ _)]
    have hXs : X ≤ √X := by
      nlinarith [Real.sq_sqrt hX0, Real.sqrt_nonneg X, Real.sqrt_le_one.mpr hX1]
    unfold errWm
    linarith
  · calc (1836 * 459 : ℝ) ^ l * (locU r k m : ℝ) ^ 2
        = (842724 : ℝ) ^ l * (locU r k m : ℝ) ^ 2 := by norm_num
      _ ≤ (842724 * xWm p ε Lb ^ 20) * Lb ^ 2 := by gcongr

/-- **The choice of the rounds and the level below the threshold of eq. (14.61)**: for a rate
`p` below `thrW` there is a constant `K` (depending on `p`) such that, for every word of `k`
gates on `m ≥ 1` qubits and every `ε > 0`, there are `r` and `l` with size bound
`(1836 · 459) ^ l (56 · 15 ^ r k + 7 m + 3) ^ 2` at most `K T ^ 2 log (2 + T / ε) ^ 28`,
`T = k + 2 m`, and, when `ε < 1`, with `errWm` at most `ε`. -/
theorem exists_rl_wBound_mal {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thrW) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k m : ℕ), 0 < m → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
      (ε < 1 → errWm p r l k m ≤ ε) ∧
      (1836 * 459 : ℝ) ^ l * (locU r k m : ℝ) ^ 2 ≤ wBound K 28 (k + 2 * m) ε := by
  have hl2 := Real.log_two_gt_d9
  set cy : ℝ := 1 + 5 / -Real.log (105 * injW p) with hcy
  set cx : ℝ := 1 + (2 + 8 * cy) / -Real.log ((wMal : ℝ) * p) with hcx
  set K₀ : ℝ := 842724 * 15 ^ 20 * 840 ^ 2 with hK₀
  set K : ℝ := max K₀ (842724 * 840 ^ 2 * cx ^ 20 * cy ^ 8) with hK
  refine ⟨K, le_max_of_le_left (by positivity), ?_⟩
  intro k m hm ε hε
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold wBound
  push_cast
  set T : ℝ := k + 2 * m with hT
  set Λ := Real.log (2 + T / ε) with hΛ
  have hTε : 0 ≤ T / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hΛh : 1 / 2 ≤ Λ := by linarith
  have hbase : (1836 * 459 : ℝ) ^ 0 * (locU 0 k m : ℝ) ^ 2 ≤ K * T ^ 2 * Λ ^ 28 := by
    have hloc : (locU 0 k m : ℝ) ≤ 56 * T := by
      unfold locU
      push_cast
      linarith
    have hΛ28 : (1 / 2 : ℝ) ^ 28 ≤ Λ ^ 28 := pow_le_pow_left₀ (by norm_num) hΛh 28
    calc (1836 * 459 : ℝ) ^ 0 * (locU 0 k m : ℝ) ^ 2 = (locU 0 k m : ℝ) ^ 2 := by ring
      _ ≤ (56 * T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hloc 2
      _ ≤ K₀ * T ^ 2 * (1 / 2) ^ 28 := by
        rw [hK₀]
        nlinarith [sq_nonneg T]
      _ ≤ K * T ^ 2 * Λ ^ 28 := by
        gcongr
        exact le_max_left _ _
  rcases le_or_gt 1 ε with h1 | h1
  · exact ⟨0, 0, fun h => absurd h1 (not_le.mpr h), hbase⟩
  rcases hp0.eq_or_lt with rfl | hp0
  · refine ⟨0, 0, fun _ => ?_, hbase⟩
    simp [errWm, injW_eq, hε.le]
  obtain ⟨hp1, hq1⟩ := lt_of_lt_thrW hp0.le hp
  have hC : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  have ha : Real.log (105 * injW p) < 0 :=
    Real.log_neg (by have := injW_pos hp0 hp1; positivity) hq1
  have hb : Real.log ((wMal : ℝ) * p) < 0 := by
    refine Real.log_neg (by positivity) ?_
    rw [lt_div_iff₀ hC] at hp1
    linarith
  have hcy1 : 1 ≤ cy := by
    have : 0 ≤ 5 / -Real.log (105 * injW p) := div_nonneg (by norm_num) (by linarith)
    linarith
  have hcx1 : 1 ≤ cx := by
    have : 0 ≤ (2 + 8 * cy) / -Real.log ((wMal : ℝ) * p) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨r, l, he, hs⟩ := exists_rl_wChoice_mal k m hp0 hp hε
  refine ⟨r, l, fun _ => he, hs.trans ?_⟩
  have hTε' : T ≤ T / ε := le_div_self (by positivity) hε h1.le
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hΛ0 : 0 < Λ := by linarith
  have hy : yWm p ε k ≤ cy * Λ := by
    refine max_one_div_le_mul ha (by norm_num) hΛ1 ?_
    have hmin : min 1 (ε ^ 2 / 16) = ε ^ 2 / 16 := min_eq_right (by nlinarith)
    have hεi : Real.log ε⁻¹ ≤ Λ := by
      refine Real.log_le_log (by positivity) ?_
      have : ε⁻¹ ≤ T / ε := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have hk1 : Real.log (k + 1) ≤ Λ := Real.log_le_log (by positivity) (by linarith)
    have h16 : Real.log 16 ≤ 2 * Λ := by
      have h := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ (2 + T / ε) ^ 2 by nlinarith)
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    rw [hmin, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv] at *
    push_cast
    linarith
  have hcΛ : 1 ≤ cy * Λ := by nlinarith
  have hLb : lbWm p ε k m ≤ 840 * T * (cy * Λ) ^ 4 := by
    unfold lbWm
    have h4 : yWm p ε k ^ 4 ≤ (cy * Λ) ^ 4 :=
      pow_le_pow_left₀ (by linarith [one_le_yWm p ε k]) hy 4
    have h1' : 1 ≤ (cy * Λ) ^ 4 := one_le_pow₀ hcΛ
    nlinarith [mul_le_mul_of_nonneg_left h4 hk,
      mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ m by positivity)]
  have hLpos := lbWm_pos p ε k m
  have hx : xWm p ε (lbWm p ε k m) ≤ cx * Λ := by
    refine xWm_le_mul hb hcy1 hΛ1 (by positivity) le_rfl hLpos hε ?_
    rw [div_le_iff₀ (by positivity)]
    have hT2 : T ^ 2 ≤ ε * (2 + T / ε) ^ 2 := by
      have hε2 : ε * (T / ε) ^ 2 ≤ ε * (2 + T / ε) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTε (by linarith) 2) hε.le
      have : T ^ 2 ≤ ε * (T / ε) ^ 2 := by
        have he : ε * (T / ε) ^ 2 = T ^ 2 / ε := by field_simp
        rw [he]
        exact le_div_self (sq_nonneg T) hε h1.le
      linarith
    have hW : (4 * 840 ^ 2 : ℝ) ≤ wMal := by rw [wMal_eq]; norm_num
    calc 4 * lbWm p ε k m ^ 2 ≤ 4 * (840 * T * (cy * Λ) ^ 4) ^ 2 := by
          gcongr
      _ = 4 * 840 ^ 2 * (cy * Λ) ^ 8 * T ^ 2 := by ring
      _ ≤ 4 * 840 ^ 2 * (cy * Λ) ^ 8 * (ε * (2 + T / ε) ^ 2) := by gcongr
      _ ≤ wMal * (cy * Λ) ^ 8 * (ε * (2 + T / ε) ^ 2) := by gcongr
      _ = (2 + T / ε) ^ 2 * (cy * Λ) ^ 8 * ((wMal : ℝ) * ε) := by ring
  have hx0 : 0 ≤ xWm p ε (lbWm p ε k m) := by linarith [one_le_xWm p ε (lbWm p ε k m)]
  clear_value K K₀ cx cy Λ T
  calc 842724 * xWm p ε (lbWm p ε k m) ^ 20 * lbWm p ε k m ^ 2
      ≤ 842724 * (cx * Λ) ^ 20 * (840 * T * (cy * Λ) ^ 4) ^ 2 := by gcongr
    _ = (842724 * 840 ^ 2 * cx ^ 20 * cy ^ 8) * T ^ 2 * Λ ^ 28 := by ring
    _ ≤ K * T ^ 2 * Λ ^ 28 := by
      gcongr
      rw [hK]
      exact le_max_right _ _

/-- **The threshold theorem with wait locations for Clifford + `T` words, below the threshold
of eq. (14.61)**: as `threshold_cliffordT_wait`, for every rate `p < thrW`, with a constant `K`
depending on `p`.

**Scope restriction:** as `threshold_wait_quadratic_mal`. -/
theorem threshold_cliffordT_wait_mal :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤ wBound K 28 (gl.length + 2 * Fintype.card ι) ε := by
  intro p hp0 hp
  obtain ⟨K, hK0, hK⟩ := exists_rl_wBound_mal hp0 hp
  refine ⟨K, hK0, fun {ι} _ _ _ gl ε hε => ?_⟩
  obtain ⟨r, l, hb, hs⟩ := hK gl.length (Fintype.card ι) Fintype.card_pos hε
  refine ⟨r, l, isSched_ftW gl r l, isFull_ftW gl r l, fun ν hν => ?_,
    (ftSizeW_le gl r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_ftNoisyW_le_mal gl r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans h

/-- **The threshold theorem with wait locations for circuits over a finite gate set, below the
threshold of eq. (14.61)**: as `threshold_gateSet_wait`, for every rate `p < thrW`, with a
constant `K` depending on `p`.

**Scope restriction:** as `threshold_wait_quadratic_mal`, and ideal circuits without
intermediate measurements. -/
theorem threshold_gateSet_wait_mal {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤ wBound K 36 (c.length + 2 * Fintype.card ι) ε := by
  intro p hp0 hp
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_cliffordT_wait_mal hp0 hp
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨K, -, hK⟩ := wBound_comp hK₁ hK₂
  refine ⟨K, fun {ι} _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, herr, hsize⟩ := h₁ gl (half_pos hε)
  refine ⟨gl, r, l, hS, hF, fun ν hν => ?_,
    hsize.trans (hK c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

/-- **The threshold theorem for the basic model of fault tolerance below the threshold of
eq. (14.61)** (Gottesman, Theorem 10.4 with Theorem 14.7), in the circuit model of
Definition 10.1: as `threshold_wait_quadratic`, for every rate `p` below the two-type threshold
`thrW ≥ 3.381 · 10⁻¹³` of eq. (14.61) (`le_thrW`), with a constant `K` depending on `p`.

**Scope restriction:** the threshold is `thrW` of `MalTower` (refined malignant pairs, the
factor `1836 ^ 2` for wait locations, one count for all exRec types, a closed-form bound on the
injection rate); otherwise as `threshold_wait_quadratic`. -/
theorem threshold_wait_quadratic_mal {G : Type} [Finite G] {κ lam : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Finite (lam g)]
    (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ,
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : MCircuit κ lam ι R) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate (ι ⊕ R))) (r l : ℕ),
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (mLaw V c.instrs) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤
            wBound K 36 (c.instrs.length + 2 * (Fintype.card ι + Fintype.card R)) ε := by
  classical
  intro p hp0 hp
  have : ∀ g, Fintype (lam g) := fun g => Fintype.ofFinite (lam g)
  obtain ⟨K, hK⟩ := threshold_gateSet_wait_mal (deferU V) hp0 hp
  refine ⟨K, fun {ι R} _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, r, l, hS, hF, herr, hsize⟩ := hK (c.instrs.map defer) hε
  refine ⟨gl, r, l, hS, hF, fun ν hν => ?_, ?_⟩
  · rw [mLaw_eq_gateSetLaw]
    exact herr ν hν
  · rwa [List.length_map, Fintype.card_sum] at hsize

end FProg

end MemTower

end HilbertMB
