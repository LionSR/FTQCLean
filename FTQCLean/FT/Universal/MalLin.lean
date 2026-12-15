/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.MalPar
import FTQCLean.FT.Universal.CrFinal

/-!
# Theorem 10.4 with the size of the book below the threshold of eq. (14.61)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 in the circuit
model of Definition 10.1, with the threshold of Theorem 14.7 and eq. (14.61) (p. 273),
Sections 13.5, 14.7.2 (eqs. (14.58) to (14.60)) and 15.5.1.

`FProg.threshold_lin` (size `K T log (2 + T / ε) ^ 28` for circuits in time steps) and
`CRec.threshold_adaptive` (classical records and control) hold below `wThreshold`. This file
restates them below the two-type threshold `thrW` of `MalTower`, with a constant depending on
the rate, as in `MalPar`.

## Main definitions

* `FProg.errLm`: the error bound of a word in time steps with the refined counts.

## Main statements

* `FProg.statDist_ftNoisyL_le_mal`, `FProg.exists_rl_linBound_mal`,
  `CRec.statDist_ftNoisyA_le_mal`: the error and the choice of `r` and `l`.
* `FProg.threshold_cliffordT_lin_mal`, `FProg.threshold_gateSet_lin_mal`,
  `FProg.threshold_lin_mal`: Theorem 10.4 with the size of the book below `thrW`.
* `CRec.threshold_aword_lin_mal`, `CRec.threshold_adaptive_mal`: the same with classical records
  and classical control.

## Remarks on the book

**Scope restriction (threshold):** the threshold is `thrW` of `MalTower` with its restrictions;
the other restrictions are those of `FProg.threshold_lin` and `CRec.threshold_adaptive`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Theorem 14.7 and eq. (14.61), Sections 14.7.2 and 15.5.1.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The error bound at `r` rounds and the level `l`, refined counts**, for a word of `k`
gates whose scheduled program has at most `N` locations and at most `N` locations attributed to
each location: `N ^ 2 (W_mal p) ^ (2 ^ l) / W_mal` and the error `√X + X / 2` of the distilled
magic states, `X = k 105 ^ (2 ^ r - 1) (injW p) ^ (2 ^ r)`. -/
noncomputable def errLm (p : ℝ) (r l k N : ℕ) : ℝ :=
  (N : ℝ) ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l) +
    (√(k * (105 ^ (2 ^ r - 1) * injW p ^ 2 ^ r)) +
      k * (105 ^ (2 ^ r - 1) * injW p ^ 2 ^ r) / 2)

/-- **The error of a word in time steps below the threshold of eq. (14.61)**: as
`statDist_ftNoisyL_le`, below `thrW`, with the bound `errLm`. -/
theorem statDist_ftNoisyL_le_mal [Nonempty ι] (gl : List (RGate ι)) (σ : Fin gl.length → ℕ)
    (hσ : WSched gl.get σ) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thrW) {I : Type}
    [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errLm p r l gl.length (linN r (wsize gl σ)) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_ftL gl σ r l) ν
  obtain ⟨hp1, -⟩ := lt_of_lt_thrW hp0 hp
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_wtower_mal (linSched gl σ r) (isSched_linSched hσ r)
    (isFull_linSched hσ r) hp0 hp1 l ν' fun L => by rw [hr]; exact hν L
  set N := linN r (wsize gl σ) with hN
  set q : ℝ := injW p with hq
  set δ : ℝ := 1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l with hδ
  have hq0 : 0 ≤ q := injW_nonneg hp0 hp1
  have hδ0 : 0 ≤ δ := by positivity
  have hrr : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq0, hδ0]
  obtain ⟨ν₁, ho₁, hr₁⟩ := QSpec.profileReduces_wfill (uProg gl r) (wordTime gl σ r)
    (wlen_wordTime_le gl σ r) I hrr ν₀ hr₀
  have h := statDist_prog_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (plain_wordCirc gl r) hq0 (by positivity : (0 : ℝ) ≤ N * δ) ν₁ fun L => by
      refine (hr₁ L).trans (le_of_eq ?_)
      change (fun b => if b then q else (N : ℝ) * δ) ((uProg gl r).injKind L) =
        if (uProg gl r).injKind L = true then q else N * δ
      cases (uProg gl r).injKind L <;> simp
  have hw : wordLaw gl = (ccirc gl.get).adaptLaw (embed (cmag gl.get).ι sigmaT) :=
    (adaptLaw_ccirc_word gl).symm
  rw [Fac.dep_depth, ← hw] at h
  refine le_of_eq_of_le (congrArg (fun d => statDist d (wordLaw gl))
    (ho₁.trans (ho₀.trans ho)).symm) ?_
  have hk : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := by
    exact_mod_cast card_TIdx_le gl.get
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  have hN₀ : (((progKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (length_uProg_le gl r).trans ((Nat.le_add_right _ _).trans
      (locU_add_span_le gl σ r))
  have hN' : (((progKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 : ℕ) : ℝ) * (N * δ) ≤
      (N : ℝ) ^ 2 * δ := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hN₀ (by positivity)
  unfold errLm
  refine le_trans h (add_le_add hN'
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

/-- **The choice of the rounds and the level for a word in time steps below the threshold of
eq. (14.61)**: as `exists_rl_linChoice`, for `0 < p < thrW`, with `y = yWm p ε k` and
`x = xWm p ε L`, `L = 150000 y⁴ W`. -/
theorem exists_rl_linChoice_mal (k W : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp : p < thrW)
    (hε : 0 < ε) (hW : 0 < W) :
    ∃ r l : ℕ, errLm p r l k (linN r W) ≤ ε ∧
      (1836 * 459 : ℝ) ^ l * (linN r W : ℝ) ≤
        842724 * xWm p ε (150000 * yWm p ε k ^ 4 * W) ^ 20 * (150000 * yWm p ε k ^ 4 * W) := by
  obtain ⟨hp1, hq1⟩ := lt_of_lt_thrW hp0.le hp
  have hC : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  have hy1 := one_le_yWm p ε k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  set Lb : ℝ := 150000 * yWm p ε k ^ 4 * W with hLbd
  have hLb : 0 < Lb := by positivity
  have hx1 := one_le_xWm p ε Lb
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
  have hloc : (linN r W : ℝ) ≤ Lb := by
    unfold linN
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h15 (by positivity : (0 : ℝ) ≤ W)]
  -- the levels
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
  have hloc0 : (0 : ℝ) ≤ linN r W := Nat.cast_nonneg _
  have hloc2 : (linN r W : ℝ) ^ 2 ≤ Lb ^ 2 := pow_le_pow_left₀ hloc0 hloc 2
  refine ⟨r, l, ?_, ?_⟩
  · have t1 : (linN r W : ℝ) ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l) ≤ ε / 4 := by
      calc (linN r W : ℝ) ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l)
          ≤ Lb ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * ε / (4 * Lb ^ 2))) := by gcongr
        _ = ε / 4 := by field_simp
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
    unfold errLm
    linarith
  · calc (1836 * 459 : ℝ) ^ l * (linN r W : ℝ)
        = (842724 : ℝ) ^ l * (linN r W : ℝ) := by norm_num
      _ ≤ (842724 * xWm p ε Lb ^ 20) * Lb := by gcongr

/-- **The choice of the rounds and the level below the threshold of eq. (14.61)**
(Section 14.7.2, eqs. (14.58) to (14.60)): for a rate `p` below `thrW` there is a constant `K`
(depending on `p`) such that, for all `k ≤ W` with `W ≥ 1` and every `ε > 0`, there are `r` and
`l` with size bound `(1836 · 459) ^ l 10⁴ 15 ^ r W` at most `K W log (2 + W / ε) ^ 24` and,
when `ε < 1`, with `errLm` at most `ε`. -/
theorem exists_rl_linBound_mal {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thrW) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k W : ℕ), k ≤ W → 0 < W → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
      (ε < 1 → errLm p r l k (linN r W) ≤ ε) ∧
      (1836 * 459 : ℝ) ^ l * (linN r W : ℝ) ≤ polyBound K 24 W ε := by
  have hl2 := Real.log_two_gt_d9
  set cy : ℝ := 1 + 7 / -Real.log (105 * injW p) with hcy
  set cx : ℝ := 1 + (2 + 8 * cy) / -Real.log ((wMal : ℝ) * p) with hcx
  set K₀ : ℝ := 842724 * 19 ^ 20 * 2400000 with hK₀
  set K : ℝ := max K₀ (842724 * 150000 * cx ^ 20 * cy ^ 4) with hK
  refine ⟨K, le_max_of_le_left (by positivity), ?_⟩
  intro k W hkW hW ε hε
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hkW' : (k : ℝ) ≤ W := by exact_mod_cast hkW
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold polyBound
  set Λ := Real.log (2 + W / ε) with hΛ
  have hTε : 0 ≤ (W : ℝ) / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hΛh : 1 / 2 ≤ Λ := by linarith
  have hbase : (1836 * 459 : ℝ) ^ 0 * (linN 0 W : ℝ) ≤ K * W * Λ ^ 24 := by
    have hΛ24 : (1 / 2 : ℝ) ^ 24 ≤ Λ ^ 24 := pow_le_pow_left₀ (by norm_num) hΛh 24
    unfold linN
    push_cast
    calc _ = 10000 * (W : ℝ) := by ring
      _ ≤ K₀ * W * (1 / 2) ^ 24 := by
        rw [hK₀]
        nlinarith
      _ ≤ K * W * Λ ^ 24 := by
        gcongr
        exact le_max_left _ _
  rcases le_or_gt 1 ε with h1 | h1
  · exact ⟨0, 0, fun h => absurd h1 (not_le.mpr h), hbase⟩
  rcases hp0.eq_or_lt with rfl | hp0
  · refine ⟨0, 0, fun _ => ?_, hbase⟩
    simp [errLm, injW_eq, hε.le]
  obtain ⟨hp1, hq1⟩ := lt_of_lt_thrW hp0.le hp
  have hC : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  have ha : Real.log (105 * injW p) < 0 :=
    Real.log_neg (by have := injW_pos hp0 hp1; positivity) hq1
  have hb : Real.log ((wMal : ℝ) * p) < 0 := by
    refine Real.log_neg (by positivity) ?_
    rw [lt_div_iff₀ hC] at hp1
    linarith
  have hcy1 : 1 ≤ cy := by
    have : 0 ≤ 7 / -Real.log (105 * injW p) := div_nonneg (by norm_num) (by linarith)
    linarith
  have hcx1 : 1 ≤ cx := by
    have : 0 ≤ (2 + 8 * cy) / -Real.log ((wMal : ℝ) * p) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨r, l, he, hs⟩ := exists_rl_linChoice_mal k W hp0 hp hε hW
  refine ⟨r, l, fun _ => he, hs.trans ?_⟩
  have hTε' : (W : ℝ) ≤ W / ε := le_div_self (by positivity) hε h1.le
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
      have : ε⁻¹ ≤ W / ε := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (by positivity) hW1
      linarith
    have hk1 : Real.log (k + 1) ≤ Λ := Real.log_le_log (by positivity) (by linarith)
    have h16 : Real.log 16 ≤ 4 * Λ := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      linarith
    rw [hmin, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv] at *
    push_cast
    linarith
  have hcΛ : 1 ≤ cy * Λ := by nlinarith
  set Lb : ℝ := 150000 * yWm p ε k ^ 4 * W with hLbd
  have hLb : Lb ≤ 150000 * W * (cy * Λ) ^ 4 := by
    have h4 : yWm p ε k ^ 4 ≤ (cy * Λ) ^ 4 :=
      pow_le_pow_left₀ (by linarith [one_le_yWm p ε k]) hy 4
    nlinarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ W by positivity)]
  have hLpos : 0 < Lb := by have := one_le_yWm p ε k; positivity
  have hx : xWm p ε Lb ≤ cx * Λ := by
    refine xWm_le_mul hb hcy1 hΛ1 (by positivity) le_rfl hLpos hε ?_
    rw [div_le_iff₀ (by positivity)]
    have hT2 : (W : ℝ) ^ 2 ≤ ε * (2 + W / ε) ^ 2 := by
      have hε2 : ε * ((W : ℝ) / ε) ^ 2 ≤ ε * (2 + W / ε) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTε (by linarith) 2) hε.le
      have : (W : ℝ) ^ 2 ≤ ε * (W / ε) ^ 2 := by
        have he : ε * ((W : ℝ) / ε) ^ 2 = W ^ 2 / ε := by field_simp
        rw [he]
        exact le_div_self (sq_nonneg _) hε h1.le
      linarith
    have hWC : (4 * 150000 ^ 2 : ℝ) ≤ wMal := by rw [wMal_eq]; norm_num
    calc 4 * Lb ^ 2 ≤ 4 * (150000 * W * (cy * Λ) ^ 4) ^ 2 := by gcongr
      _ = 4 * 150000 ^ 2 * (cy * Λ) ^ 8 * (W : ℝ) ^ 2 := by ring
      _ ≤ 4 * 150000 ^ 2 * (cy * Λ) ^ 8 * (ε * (2 + W / ε) ^ 2) := by gcongr
      _ ≤ wMal * (cy * Λ) ^ 8 * (ε * (2 + W / ε) ^ 2) := by gcongr
      _ = (2 + W / ε) ^ 2 * (cy * Λ) ^ 8 * ((wMal : ℝ) * ε) := by ring
  have hx0 : 0 ≤ xWm p ε Lb := by linarith [one_le_xWm p ε Lb]
  clear_value K K₀ cx cy Λ Lb
  calc 842724 * xWm p ε Lb ^ 20 * Lb
      ≤ 842724 * (cx * Λ) ^ 20 * (150000 * W * (cy * Λ) ^ 4) := by gcongr
    _ = (842724 * 150000 * cx ^ 20 * cy ^ 4) * W * Λ ^ 24 := by ring
    _ ≤ K * W * Λ ^ 24 := by
      gcongr
      rw [hK]
      exact le_max_right _ _

/-- **Theorem 10.4 for Clifford + `T` words in time steps below the threshold of
eq. (14.61)**: as `threshold_cliffordT_lin`, for every rate `p < thrW`, with a constant `K`
depending on `p`.

**Scope restriction:** as `threshold_cliffordT_lin`, with the threshold `thrW` of
`MalTower`. -/
theorem threshold_cliffordT_lin_mal :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι))
        (σ : Fin gl.length → ℕ), WSched gl.get σ → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
          (ftL gl σ r l).spec.IsSched (ftL gl σ r l).time ∧
          (ftL gl σ r l).spec.IsFull (ftL gl σ r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (ftSizeL gl σ r l : ℝ) ≤ polyBound K 24 (wsize gl σ) ε := by
  intro p hp0 hp
  obtain ⟨K, hK0, hK⟩ := exists_rl_linBound_mal hp0 hp
  refine ⟨K, hK0, fun {ι} _ _ _ gl σ hσ ε hε => ?_⟩
  have hm := Fintype.card_pos (α := ι)
  obtain ⟨r, l, hb, hs⟩ := hK gl.length (wsize gl σ) (by unfold wsize; omega)
    (by unfold wsize; omega) hε
  refine ⟨r, l, isSched_ftL hσ r l, isFull_ftL hσ r l, fun ν hν => ?_,
    (ftSizeL_le hσ r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_ftNoisyL_le_mal gl σ hσ r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans h

/-- **Theorem 10.4 for circuits in time steps over a finite gate set below the threshold of
eq. (14.61)**: as `threshold_gateSet_lin`, for every rate `p < thrW`, with a constant `K`
depending on `p`.

**Scope restriction:** as `threshold_lin_mal`, and ideal circuits without intermediate
measurements. -/
theorem threshold_gateSet_lin_mal {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (List (Σ g, κ g ↪ ι))),
        LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε →
          ∃ (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r l : ℕ),
            (ftL gl σ r l).spec.IsSched (ftL gl σ r l).time ∧
            (ftL gl σ r l).spec.IsFull (ftL gl σ r l).time ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c.flatten) ≤ ε) ∧
            (ftSizeL gl σ r l : ℝ) ≤ polyBound K 28 (sizeT gFoot c) ε := by
  intro p hp0 hp
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_cliffordT_lin_mal hp0 hp
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_sched U
  obtain ⟨K, -, hK⟩ := polyBound_comp_lin hK₁ hK₂
  refine ⟨K, fun {ι} _ _ _ c hc ε hε => ?_⟩
  obtain ⟨gl, σ, hσ, hlen, hgl⟩ := h₂ c hc (half_pos hε)
  obtain ⟨r, l, hS, hF, herr, hsize⟩ := h₁ gl σ hσ (half_pos hε)
  have hT : 0 < sizeT gFoot c := by
    have := Fintype.card_pos (α := ι)
    unfold sizeT
    omega
  refine ⟨gl, σ, r, l, hS, hF, fun ν hν => ?_, hsize.trans (hK _ _ hT hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c.flatten)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

/-- **The threshold theorem for the basic model of fault tolerance with the size of the book,
below the threshold of eq. (14.61)** (Gottesman, Theorem 10.4 with Theorem 14.7): as
`threshold_lin`, for every rate `p` below the two-type threshold `thrW ≥ 3.381 · 10⁻¹³` of
eq. (14.61), with a constant `K` depending on `p`.

**Scope restriction:** the threshold is `thrW` of `MalTower` (refined malignant pairs, the
factor `1836 ^ 2` for wait locations, one count for all exRec types, a closed-form bound on the
injection rate); otherwise as `threshold_lin`. -/
theorem threshold_lin_mal {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Fintype (lam g)]
    (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ,
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : LCircuit κ lam ι R) {ε : ℝ}, 0 < ε →
          ∃ (gl : List (RGate (ι ⊕ R))) (σ : Fin gl.length → ℕ) (r l : ℕ),
            (ftL gl σ r l).spec.IsSched (ftL gl σ r l).time ∧
            (ftL gl σ r l).spec.IsFull (ftL gl σ r l).time ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (mLaw V c.toM.instrs) ≤ ε) ∧
            (ftSizeL gl σ r l : ℝ) ≤ polyBound K 28 c.size ε := by
  classical
  intro p hp0 hp
  obtain ⟨K, hK⟩ := threshold_gateSet_lin_mal (deferU V) hp0 hp
  refine ⟨K, fun {ι R} _ _ _ _ _ c ε hε => ?_⟩
  have hf : (MInstr.foot : MInstr κ lam ι R → Finset (ι ⊕ R)) = gFoot ∘ defer :=
    funext fun a => (gFoot_defer a).symm
  have hc : LayersDisj gFoot (c.layers.map (List.map defer)) :=
    (layersDisj_map defer gFoot c.layers).mpr (hf ▸ c.disj)
  obtain ⟨gl, σ, r, l, hS, hF, herr, hsize⟩ := hK _ hc hε
  refine ⟨gl, σ, r, l, hS, hF, fun ν hν => ?_, ?_⟩
  · rw [mLaw_eq_gateSetLaw, LCircuit.toM, List.map_flatten]
    exact herr ν hν
  · rwa [sizeT_map, ← hf] at hsize

end FProg

end MemTower

end HilbertMB

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

section Word

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter ι R) {Out : Type} (rd : (ι → F2) → (R → F2) → Out)
  [Fintype Out] [DecidableEq Out] [Fintype R]

/-- **The error of an adaptive word below the threshold of eq. (14.61)**: as
`statDist_ftNoisyA_le`, below `thrW`, with the bound `errLm`. -/
theorem statDist_ftNoisyA_le_mal [Nonempty ι] (hg : SlotsInj g) {σ : Fin k → ℕ}
    (hσ : AWSched g σ) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thrW) {I : Type}
    [Fintype I] (ν : AdvNoise (ftNoisyA g rd σ r l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (awLaw g rd) ≤ errLm p r l k (linN r (awsize g σ)) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_ftA g rd σ r l) ν
  obtain ⟨hp1, -⟩ := lt_of_lt_thrW hp0 hp
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_wtower_mal (alinSched g rd σ r)
    (isSched_alinSched g rd hσ r) (isFull_alinSched g rd hσ r) hp0 hp1 l ν'
    fun L => by rw [hr]; exact hν L
  set N := linN r (awsize g σ) with hN
  set q : ℝ := injW p with hq
  set δ : ℝ := 1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l with hδ
  have hq0 : 0 ≤ q := injW_nonneg hp0 hp1
  have hδ0 : 0 ≤ δ := by positivity
  have hrr : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq0, hδ0]
  obtain ⟨ν₁, ho₁, hr₁⟩ := QSpec.profileReduces_wfill (auProg g rd r) (awordTime g rd σ r)
    (wlen_awordTime_le g rd σ r) I hrr ν₀ hr₀
  have h := statDist_prog_comp_le (accirc g rd) (amag g rd) (Fac.depth r)
    (plain_awCirc g rd r) hq0 (by positivity : (0 : ℝ) ≤ N * δ) ν₁ fun L => by
      refine (hr₁ L).trans (le_of_eq ?_)
      change (fun b => if b then q else (N : ℝ) * δ) ((auProg g rd r).injKind L) =
        if (auProg g rd r).injKind L = true then q else N * δ
      cases (auProg g rd r).injKind L <;> simp
  have hw : awLaw g rd = (accirc g rd).adaptLaw (embed (amag g rd).ι sigmaT) :=
    (adaptLaw_accirc g hg rd).symm
  rw [Fac.dep_depth, ← hw] at h
  refine le_of_eq_of_le (congrArg (fun d => statDist d (awLaw g rd))
    (ho₁.trans (ho₀.trans ho)).symm) ?_
  have hk : (Fintype.card (TIdx (sh g)) : ℝ) ≤ k := by
    exact_mod_cast card_TIdx_le (sh g)
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  have hN₀ : (((progKs (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (length_auProg_le g rd r).trans ((Nat.le_add_right _ _).trans
      (locA_add_span_le g rd σ r))
  have hN' : (((progKs (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 : ℕ) : ℝ) * (N * δ) ≤
      (N : ℝ) ^ 2 * δ := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hN₀ (by positivity)
  unfold errLm
  refine le_trans h (add_le_add hN'
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

end Word

/-- **Theorem 10.4 for adaptive words in time steps below the threshold of eq. (14.61)**: as
`threshold_aword_lin`, for every rate `p < thrW`, with a constant `K` depending on `p`.

**Scope restriction:** as `threshold_aword_lin`, with the threshold `thrW` of `MalTower`. -/
theorem threshold_aword_lin_mal :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ι R Out : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        [Fintype Out] [DecidableEq Out] {k : ℕ} (g : Fin k → ALetter ι R)
        (rd : (ι → F2) → (R → F2) → Out) (σ : Fin k → ℕ), SlotsInj g → AWSched g σ →
        ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
          (ftA g rd σ r l).spec.IsSched (ftA g rd σ r l).time ∧
          (ftA g rd σ r l).spec.IsFull (ftA g rd σ r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyA g rd σ r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (awLaw g rd) ≤ ε) ∧
          (ftSizeA g rd σ r l : ℝ) ≤ polyBound K 24 (awsize g σ) ε := by
  intro p hp0 hp
  obtain ⟨K, hK0, hK⟩ := exists_rl_linBound_mal hp0 hp
  refine ⟨K, hK0, ?_⟩
  intro ι R Out _ _ _ _ _ _ _ k g rd σ hg hσ ε hε
  have hm := Fintype.card_pos (α := ι)
  obtain ⟨r, l, hb, hs⟩ := hK k (awsize g σ) (by unfold awsize; omega)
    (by unfold awsize; omega) hε
  refine ⟨r, l, isSched_ftA g rd hσ r l, isFull_ftA g rd hσ r l, fun ν hν => ?_,
    (ftSizeA_le g rd hσ r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_ftNoisyA_le_mal g rd hg hσ r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_awLaw g rd hg)).trans h

section Adaptive

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

/-- **The threshold theorem with classical records and classical control below the threshold
of eq. (14.61)** (Theorem 10.4 with Theorem 14.7, in the basic model of Definition 10.1): as
`threshold_adaptive`, for every rate `p` below the two-type threshold `thrW ≥ 3.381 · 10⁻¹³`
of eq. (14.61), with a constant `Kc` depending on `p`.

**Scope restriction:** the threshold is `thrW` of `MalTower` (refined malignant pairs, the
factor `1836 ^ 2` for wait locations, one count for all exRec types, a closed-form bound on the
injection rate); otherwise as `threshold_adaptive`. -/
theorem threshold_adaptive_mal (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ Kc : ℝ,
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
            (ftC c w r l).spec.IsSched (ftC c w r l).time ∧
            (ftC c w r l).spec.IsFull (ftC c w r l).time ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyC c w r l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (ftSizeC c w r l : ℝ) ≤ polyBound Kc 28 c.size ε := by
  intro p hp0 hp
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_aword_lin_mal hp0 hp
  obtain ⟨K₂, hK₂, h₂⟩ := exists_cword V
  obtain ⟨Kc, -, hK⟩ := polyBound_comp_lin hK₁ hK₂
  refine ⟨Kc, fun {ι R} _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨w, hsz, hw⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, herr, hsize⟩ := h₁ (cword c w).get cRd (csched c w)
    (slotsInj_cword c w) (awSched_csched c w) (half_pos hε)
  have hT : 0 < c.size := by
    have := Fintype.card_pos (α := ι)
    unfold ACircuit.size sizeT
    omega
  refine ⟨w, r, l, hS, hF, fun ν hν => ?_, hsize.trans (hK _ _ hT hε hsz)⟩
  have h := (statDist_triangle ν.out (awLaw (cword c w).get cRd) (aLaw V c)).trans
    (add_le_add (herr ν hν) hw)
  linarith

end Adaptive

end CRec
