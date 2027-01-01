/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Diamond.IndependentNoise

/-!
# Theorem 2.6 with strict inequalities

`IndependentNoise.diamondNorm_logical_sub_id_le` proves Theorem 2.6 with `‖E_i - I‖_◇ ≤ ε` and a
non-strict conclusion. The book assumes `‖E_i - I‖_◇ < ε ≤ (t + 1)/(n - t - 1)` and concludes the
strict bound `‖D ∘ E ∘ U - I‖_◇ < 2 C(n, t + 1) (e ε)^(t+1)`. The strict form follows from the
non-strict one applied to the largest of the finitely many norms `‖E_i - I‖_◇`, which is
smaller than `ε`.

The quotient `(t + 1)/(n - t - 1)` is read in `ℝ`. For `t ≥ n` it is negative, which excludes
these `t`: there the right side of eq. (2.44) is `0`, and the strict bound fails. For
`t + 1 = n` the book's quotient has denominator `0` and imposes no condition, while the real
quotient is `0`; `diamondNorm_logical_sub_id_lt_of_succ_le` states the theorem with the
hypothesis multiplied out, which covers that case.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), §2.4, Theorem 2.6, eq. (2.44).

## Main statements

* `IndependentNoise.diamondNorm_logical_sub_id_lt_of_succ_le`: **Theorem 2.6** for `t < n`,
  with `(n - t - 1) ε ≤ t + 1`.
* `IndependentNoise.diamondNorm_logical_sub_id_lt`: **Theorem 2.6** as printed.
-/

open Matrix

namespace IndependentNoise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **Gottesman, Theorem 2.6** (eq. (2.44)), for `t < n`: let `E = ⨂ i, E_i` be an independent
channel on `n` sites with `‖E_i - I‖_◇ < ε` and `(n - t - 1) ε ≤ t + 1`, and let `V` and `D` be
the encoder and decoder of a code correcting all errors on at most `t` sites. Then
`‖D ∘ E ∘ V - I‖_◇ < 2 C(n, t + 1) (e ε)^(t + 1)`. -/
theorem diamondNorm_logical_sub_id_lt_of_succ_le {K : ∀ i, KrausFamily (X i) (X i)}
    (hK : ∀ i, (K i).IsTP) {ε : ℝ} (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) < ε)
    {t : ℕ} (hkn : t + 1 ≤ Fintype.card ι) (hεt : ((Fintype.card ι : ℝ) - t - 1) * ε ≤ t + 1)
    {k : Type} [Fintype k] [DecidableEq k] {V : Matrix (∀ i, X i) k ℂ} (hV : Vᴴ * V = 1)
    {D : KrausFamily (∀ i, X i) k} (hD : IsQECCWith V D (siteErrors X t)) :
    diamondNorm (D.map ∘ₗ (KrausFamily.pi K).map ∘ₗ (KrausFamily.single V).map - LinearMap.id) <
      2 * ((Fintype.card ι).choose (t + 1) * (Real.exp 1 * ε) ^ (t + 1)) := by
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by omega))
  obtain ⟨ε', hle, hlt, hε'0⟩ : ∃ ε' : ℝ, (∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ ε') ∧
      ε' < ε ∧ 0 ≤ ε' := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i => diamondNorm ((K i).map - LinearMap.id)) hne
    exact ⟨_, fun i => hi₀ i (Finset.mem_univ i), hε i₀, diamondNorm_nonneg _⟩
  have hnt : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - t - 1 := by
    have : ((t + 1 : ℕ) : ℝ) ≤ Fintype.card ι := by exact_mod_cast hkn
    push_cast at this
    linarith
  refine (diamondNorm_logical_sub_id_le hK hε'0 hle
    ((mul_le_mul_of_nonneg_left hlt.le hnt).trans hεt) hV hD).trans_lt ?_
  have hC : (0 : ℝ) < (Fintype.card ι).choose (t + 1) := by exact_mod_cast Nat.choose_pos hkn
  have hpow : (Real.exp 1 * ε') ^ (t + 1) < (Real.exp 1 * ε) ^ (t + 1) :=
    pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlt (Real.exp_pos 1))
      (mul_nonneg (Real.exp_pos 1).le hε'0) (Nat.succ_ne_zero t)
  have := mul_lt_mul_of_pos_left hpow hC
  linarith

/-- **Gottesman, Theorem 2.6**, as printed (eq. (2.44)): let `E = ⨂ i, E_i` be an independent
channel with `‖E_i - I‖_◇ < ε ≤ (t + 1)/(n - t - 1)`, and let `V` and `D` be the encoder and
decoder of a code on the `n` sites correcting all errors on at most `t` sites. Then
`‖D ∘ E ∘ V - I‖_◇ < 2 C(n, t + 1) (e ε)^(t + 1)`.

The quotient `(t + 1)/(n - t - 1)` is read in `ℝ`. The set of sites is nonempty (`n ≥ 1`): with
no site the hypothesis `‖E_i - I‖_◇ < ε` is empty, `ε` may be negative, and the conclusion
`‖D ∘ E ∘ V - I‖_◇ < 0` fails; the book's `ε` is positive, as it bounds a norm. -/
theorem diamondNorm_logical_sub_id_lt [Nonempty ι] {K : ∀ i, KrausFamily (X i) (X i)}
    (hK : ∀ i, (K i).IsTP) {ε : ℝ} (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) < ε)
    {t : ℕ} (hεt : ε ≤ (t + 1) / ((Fintype.card ι : ℝ) - t - 1))
    {k : Type} [Fintype k] [DecidableEq k] {V : Matrix (∀ i, X i) k ℂ} (hV : Vᴴ * V = 1)
    {D : KrausFamily (∀ i, X i) k} (hD : IsQECCWith V D (siteErrors X t)) :
    diamondNorm (D.map ∘ₗ (KrausFamily.pi K).map ∘ₗ (KrausFamily.single V).map - LinearMap.id) <
      2 * ((Fintype.card ι).choose (t + 1) * (Real.exp 1 * ε) ^ (t + 1)) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hε0 : 0 < ε := (diamondNorm_nonneg _).trans_lt (hε i₀)
  have hkn : t + 1 ≤ Fintype.card ι := by
    by_contra h
    have hneg : (Fintype.card ι : ℝ) - t - 1 < 0 := by
      have : (Fintype.card ι : ℝ) ≤ t := by exact_mod_cast (show Fintype.card ι ≤ t by omega)
      linarith
    have : (t + 1 : ℝ) / ((Fintype.card ι : ℝ) - t - 1) < 0 :=
      div_neg_of_pos_of_neg (by positivity) hneg
    linarith
  refine diamondNorm_logical_sub_id_lt_of_succ_le hK hε hkn ?_ hV hD
  rcases (show (0 : ℝ) ≤ (Fintype.card ι : ℝ) - t - 1 by
      have : ((t + 1 : ℕ) : ℝ) ≤ Fintype.card ι := by exact_mod_cast hkn
      push_cast at this
      linarith).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    positivity
  · rw [le_div_iff₀ hpos] at hεt
    linarith

end IndependentNoise
