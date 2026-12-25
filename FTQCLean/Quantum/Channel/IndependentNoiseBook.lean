/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.IndependentNoise
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 1.1 with the book's constants

`FTQCLean.Quantum.Channel.IndependentNoise` builds the `t`-site error map of Theorem 1.1 and
bounds its distance with a prefactor `1 + (1 + a)^n` and under a smallness hypothesis that the
printed statement does not carry (`exists_siteErrors_approx_choose_of_card_le`); the printed
proof has gaps at eqs. (1.60), (1.63) and (1.65) (recorded there). This file proves the
printed statement itself, with the constants `5` and `4e + 2`.

The argument: the bound `5 C(n, t + 1) ((4e + 2) ε)^(t+1)` is trivial when it exceeds `1`, since
the zero map (no Kraus operator) is a `t`-qubit error map and an independent channel has diamond
norm `1`. When it is at most `1`, the inequality `(n / (t + 1))^(t+1) ≤ C(n, t + 1)` forces
`(4e + 2) ε n < t + 1`. In that regime the per-site Kraus decomposition of Lemma 1.3 has
`‖A₀ - I‖ ≤ 2ε` and `∑ ‖A_k‖² ≤ ε`, the hypothesis of Lemma 1.2 (b) holds, and the prefactor
`1 + (1 + 2ε)^n ≤ 1 + e^{(t+1)/6}` is absorbed by the gap between `3e` and `4e + 2`.

The hypothesis `ε ≤ (t + 1)/(n - t - 1)` (read in `ℝ`) is used only to exclude `t ≥ n`, where the
right side vanishes; `ε ≤ 1/3` is not used. The statement with `t + 1 ≤ n` in place of both is
`theorem_1_1_of_succ_le`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), §1.3.4, Theorem 1.1, Lemmas 1.2 and 1.3.

## Main statements

* `IndependentNoise.pow_div_le_choose`: `(n / k)^k ≤ C(n, k)` for `k ≤ n`.
* `IndependentNoise.theorem_1_1_of_succ_le`: **Theorem 1.1** for every `t < n`, any `ε`.
* `IndependentNoise.theorem_1_1`: **Theorem 1.1** as printed.
-/

open Matrix

namespace IndependentNoise

/-- The lower bound `(n / k)^k ≤ C(n, k)` for `k ≤ n`. -/
theorem pow_div_le_choose {n k : ℕ} (hk : k ≤ n) : ((n : ℝ) / k) ^ k ≤ n.choose k := by
  induction n, hk using Nat.le_induction with
  | base =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [div_self (show (k : ℝ) ≠ 0 by positivity), one_pow, Nat.choose_self, Nat.cast_one]
  | succ n hkn ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hk0 hkn
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hrel : (n.choose k : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k) := by
      have h := Nat.choose_mul_succ_eq n k
      have h' : ((n.choose k * (n + 1) : ℕ) : ℝ) = (((n + 1).choose k * (n + 1 - k) : ℕ) : ℝ) := by
        rw [h]
      push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)] at h'
      exact h'
    have hpos : (0 : ℝ) < (n : ℝ) + 1 - k := by linarith
    -- Bernoulli: `1 - k / (n + 1) ≤ (n / (n + 1))^k`.
    have hb := one_add_mul_le_pow (a := -(1 / ((n : ℝ) + 1)))
      (by
        have : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith) k
    have hq : 1 + -(1 / ((n : ℝ) + 1)) = n / (n + 1) := by
      field_simp
      ring
    rw [hq, div_pow] at hb
    have hb' : ((n : ℝ) + 1 - k) * ((n : ℝ) + 1) ^ k ≤ (n : ℝ) ^ k * (n + 1) := by
      have h1 : (0 : ℝ) < ((n : ℝ) + 1) ^ k := by positivity
      rw [le_div_iff₀ h1] at hb
      have h2 : (1 + (k : ℝ) * -(1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) = (n : ℝ) + 1 - k := by
        field_simp
        ring
      nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have key : (((n : ℝ) + 1) / k) ^ k * ((n : ℝ) + 1 - k) ≤ (n.choose k : ℝ) * ((n : ℝ) + 1) := by
      calc (((n : ℝ) + 1) / k) ^ k * ((n : ℝ) + 1 - k)
          = ((n : ℝ) / k) ^ k * (((n : ℝ) + 1 - k) * ((n : ℝ) + 1) ^ k / (n : ℝ) ^ k) := by
            rw [div_pow, div_pow]
            field_simp
        _ ≤ ((n : ℝ) / k) ^ k * ((n : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            linarith
        _ ≤ (n.choose k : ℝ) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
    rw [hrel] at key
    push_cast
    exact le_of_mul_le_mul_right key hpos

/-- `e^{1/6} ≤ 4/3`. -/
private theorem exp_one_sixth_le : Real.exp (1 / 6) ≤ 4 / 3 := by
  have h6 : Real.exp (1 / 6) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have he := Real.exp_one_lt_d9
  refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : (6 : ℕ) ≠ 0)).1 ?_
  rw [h6]
  norm_num at he ⊢
  linarith

/-- **Gottesman, Theorem 1.1** (§1.3.4), with the hypothesis on `ε` replaced by `t + 1 ≤ n`:
let `ℰ = ⨂ᵢ ℰᵢ` be an independent channel of `n ≥ 1` qubit channels with `‖ℰᵢ - ℐ‖_◇ < ε`.
Then there is a `t`-qubit error map `ℰ̃` with `‖ℰ - ℰ̃‖_◇ < 5 C(n, t + 1) ((4e + 2) ε)^(t+1)`.
No smallness of `ε` is needed. For `t ≥ n` the right side is `0` and the claim fails; the printed
hypothesis `ε ≤ (t + 1)/(n - t - 1)` excludes these `t` (`theorem_1_1`). -/
theorem theorem_1_1_of_succ_le {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : ι → KrausFamily (ZMod 2) (ZMod 2)} (hK : ∀ i, (K i).IsTP) {ε : ℝ} {t : ℕ}
    (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) < ε)
    (hkn : t + 1 ≤ Fintype.card ι) :
    ∃ F : KrausFamily (ι → ZMod 2) (ι → ZMod 2), F.IsSiteErrors t ∧
      diamondNorm ((ManyBody.prodFamily K).map - F.map) <
        5 * (Fintype.card ι).choose (t + 1) * ((4 * Real.exp 1 + 2) * ε) ^ (t + 1) := by
  set n := Fintype.card ι with hn
  set c : ℝ := 4 * Real.exp 1 + 2 with hc
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hc12 : 12 ≤ c := by rw [hc]; norm_num at he1; linarith
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hε0 : 0 < ε := (diamondNorm_nonneg _).trans_lt (hε i₀)
  have hC1 : (1 : ℝ) ≤ n.choose (t + 1) := by exact_mod_cast Nat.choose_pos hkn
  set R : ℝ := 5 * n.choose (t + 1) * (c * ε) ^ (t + 1) with hR
  by_cases hbig : 1 < R
  · -- The zero map.
    refine ⟨⟨Empty, Empty.elim⟩, fun j => j.elim, ?_⟩
    have h0 : (⟨Empty, Empty.elim⟩ : KrausFamily (ι → ZMod 2) (ι → ZMod 2)).map = 0 :=
      LinearMap.ext fun ρ => by simp [KrausFamily.map_apply]
    rw [h0, sub_zero]
    exact (diamondNorm_map_le_one (KrausFamily.IsTP.prodFamily hK)).trans_lt hbig
  · push Not at hbig
    have hk0 : (0 : ℝ) < (t + 1 : ℕ) := by positivity
    -- `c ε n < t + 1`.
    have hsmall : c * ε * n < t + 1 := by
      have h1 : ((n : ℝ) / (t + 1 : ℕ)) ^ (t + 1) * (c * ε) ^ (t + 1) ≤ 1 / 5 := by
        have := mul_le_mul_of_nonneg_right (pow_div_le_choose hkn)
          (pow_nonneg (by positivity : (0 : ℝ) ≤ c * ε) (t + 1))
        rw [hR] at hbig
        linarith
      rw [← mul_pow] at h1
      have h2 : (n : ℝ) / (t + 1 : ℕ) * (c * ε) < 1 := by
        by_contra h3
        push Not at h3
        have := one_le_pow₀ (n := t + 1) h3
        linarith
      rw [div_mul_eq_mul_div, div_lt_one hk0] at h2
      push_cast at h2
      linarith
    have hnk : (t + 1 : ℝ) ≤ n := by exact_mod_cast hkn
    have hεsmall : ε ≤ 1 / 12 := by
      have : c * ε ≤ 1 := by nlinarith
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    set a : ℝ := (√(1 - ε / 2))⁻¹ * (√((2 : ℕ) : ℝ) * ε) + ε / 2 with ha
    set b : ℝ := ((2 : ℕ) : ℝ) * (ε / 2) with hb
    have hb' : b = ε := by rw [hb]; push_cast; ring
    have ha0 : 0 ≤ a := by positivity
    have ha2 : a ≤ 2 * ε := by
      have hs : (√(1 - ε / 2))⁻¹ * √2 ≤ 3 / 2 := by
        have hpos : 0 < √(1 - ε / 2) := Real.sqrt_pos.mpr (by linarith)
        rw [inv_mul_le_iff₀ hpos]
        have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
        have h3 : √(1 - ε / 2) * √(1 - ε / 2) = 1 - ε / 2 :=
          Real.mul_self_sqrt (by linarith)
        nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 - ε / 2)]
      have : (√(1 - ε / 2))⁻¹ * (√((2 : ℕ) : ℝ) * ε) ≤ 3 / 2 * ε := by
        push_cast
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hs hε0.le
      rw [ha]
      linarith
    have hab : a + b ≤ 3 * ε := by rw [hb']; linarith
    have hnt : ((n : ℝ) - t - 1) * ((√(1 - ε / 2))⁻¹ * (√((2 : ℕ) : ℝ) * ε) + ε / 2 +
        ((2 : ℕ) : ℝ) * (ε / 2)) ≤ t + 1 := by
      change ((n : ℝ) - t - 1) * (a + b) ≤ t + 1
      have h1 : ((n : ℝ) - t - 1) * (a + b) ≤ n * (3 * ε) :=
        mul_le_mul (by linarith) hab (by positivity) (by positivity)
      nlinarith
    obtain ⟨F, hF, hbound⟩ := exists_siteErrors_approx_choose_of_card_le
      (X := fun _ : ι => ZMod 2) hK (D := 2) (fun _ => by simp) hε0.le (by linarith)
      (fun i => (hε i).le) t hnt
    refine ⟨F, hF, hbound.trans_lt ?_⟩
    change (1 + (1 + a) ^ n) * (n.choose (t + 1) * (Real.exp 1 * (a + b)) ^ (t + 1)) < R
    -- The prefactor.
    have hpre : (1 + a) ^ n ≤ (4 / 3) ^ (t + 1) := by
      calc (1 + a) ^ n ≤ Real.exp a ^ n :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) n
        _ = Real.exp (n * a) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp ((t + 1 : ℕ) * (1 / 6)) := by
            refine Real.exp_le_exp.mpr ?_
            push_cast
            have : (n : ℝ) * a ≤ n * (2 * ε) := mul_le_mul_of_nonneg_left ha2 (by positivity)
            nlinarith
        _ = Real.exp (1 / 6) ^ (t + 1) := by rw [Real.exp_natCast_mul]
        _ ≤ (4 / 3) ^ (t + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_sixth_le _
    have hbase : (Real.exp 1 * (a + b)) ^ (t + 1) ≤ (3 * Real.exp 1 * ε) ^ (t + 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [Real.exp_pos 1]
    have hone : (1 : ℝ) ≤ (4 / 3) ^ (t + 1) := one_le_pow₀ (by norm_num)
    have hpos : 0 < (n.choose (t + 1) : ℝ) * (3 * Real.exp 1 * ε) ^ (t + 1) := by positivity
    calc (1 + (1 + a) ^ n) * (n.choose (t + 1) * (Real.exp 1 * (a + b)) ^ (t + 1))
        ≤ (2 * (4 / 3) ^ (t + 1)) * (n.choose (t + 1) * (3 * Real.exp 1 * ε) ^ (t + 1)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hbase (by positivity))
            (by positivity) (by positivity)
      _ = 2 * n.choose (t + 1) * (4 / 3 * (3 * Real.exp 1 * ε)) ^ (t + 1) := by
          rw [mul_pow (4 / 3 : ℝ) (3 * Real.exp 1 * ε)]
          ring
      _ = 2 * n.choose (t + 1) * (4 * Real.exp 1 * ε) ^ (t + 1) := by
          rw [show (4 : ℝ) / 3 * (3 * Real.exp 1 * ε) = 4 * Real.exp 1 * ε by ring]
      _ ≤ 2 * n.choose (t + 1) * (c * ε) ^ (t + 1) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
            (by positivity)
          rw [hc]
          nlinarith
      _ < R := by
          rw [hR]
          have : 0 < (n.choose (t + 1) : ℝ) * (c * ε) ^ (t + 1) := by positivity
          nlinarith

/-- **Gottesman, Theorem 1.1**, as printed (§1.3.4): let `ℰ = ⨂ᵢ ℰᵢ` be an independent channel of
qubit channels with `‖ℰᵢ - ℐ‖_◇ < ε ≤ (t + 1)/(n - t - 1)` and `ε ≤ 1/3`. Then there is a
`t`-qubit error map `ℰ̃` with `‖ℰ - ℰ̃‖_◇ < 5 C(n, t + 1) ((4e + 2) ε)^(t+1)`.

The quotient `(t + 1)/(n - t - 1)` is read in `ℝ`. The set of qubits is nonempty (`n ≥ 1`):
with no qubit the hypothesis `‖ℰᵢ - ℐ‖_◇ < ε` is empty, `ε` may be negative, and the conclusion
`‖ℰ - ℰ̃‖_◇ < 0` fails; the book's `ε` is positive, as it bounds a norm. The hypothesis
`ε ≤ 1/3` is not needed. -/
theorem theorem_1_1 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : ι → KrausFamily (ZMod 2) (ZMod 2)} (hK : ∀ i, (K i).IsTP) {ε : ℝ} (t : ℕ)
    (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) < ε)
    (hεt : ε ≤ (t + 1) / ((Fintype.card ι : ℝ) - t - 1)) (_hε13 : ε ≤ 1 / 3) :
    ∃ F : KrausFamily (ι → ZMod 2) (ι → ZMod 2), F.IsSiteErrors t ∧
      diamondNorm ((ManyBody.prodFamily K).map - F.map) <
        5 * (Fintype.card ι).choose (t + 1) * ((4 * Real.exp 1 + 2) * ε) ^ (t + 1) := by
  refine theorem_1_1_of_succ_le hK hε ?_
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hε0 : 0 < ε := (diamondNorm_nonneg _).trans_lt (hε i₀)
  -- `t + 1 ≤ n`, otherwise the hypothesis forces `ε < 0`.
  by_contra h
  have hlt : (Fintype.card ι : ℝ) - t - 1 < 0 := by
    have : (Fintype.card ι : ℝ) ≤ t := by exact_mod_cast (show Fintype.card ι ≤ t by omega)
    linarith
  have : (t + 1 : ℝ) / ((Fintype.card ι : ℝ) - t - 1) < 0 :=
    div_neg_of_pos_of_neg (by positivity) hlt
  linarith

end IndependentNoise
