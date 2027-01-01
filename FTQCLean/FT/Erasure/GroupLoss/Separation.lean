/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.RecoveryConverse

/-!
# Two finite separations for checks of weight at most six

At erasure probability one fifth local recovery already excludes rate
one half. At one third, the loss classes and local recovery together
exclude rate three tenths. All comparisons use exact rationals.
-/

open Finset Real Capacity

namespace GroupLoss

private theorem binom_two (z : ℝ) : binomialExcess 3 2 z = z ^ 3 ∧
    binomialExcess 4 2 z = 4 * z ^ 3 * (1 - z) + 2 * z ^ 4 ∧
    binomialExcess 5 2 z = 10 * z ^ 3 * (1 - z) ^ 2 + 10 * z ^ 4 * (1 - z) + 3 * z ^ 5 := by
  norm_num [binomialExcess.eq_sum, sum_range_succ, Nat.choose]
  constructor <;> ring

/-- Exact values of the recovery slope and ceiling at `p = 1/5` for the weight-six pattern. -/
theorem weightSix_fifth_values :
    recoverySlope (1 / 5) 6 2 3 = 67493617031686 / 95367431640625 ∧
    recoveryCeiling (1 / 5) 6 2 3 1 = 16311922465734 / 33746808515843 := by
  simp only [recoveryCeiling, recoverySlope, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two _).1, (binom_two _).2.1]
  norm_num [recoveryGain]

/-- Exact values of the recovery slope and ceiling at `p = 1/3` for the weight-six pattern. -/
theorem weightSix_third_values :
    recoverySlope (1 / 3) 6 2 4 = 88773333544 / 94143178827 ∧
    recoveryCeiling (1 / 3) 6 2 4 1 = 39917930225 / 133160000316 := by
  simp only [recoveryCeiling, recoverySlope, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two _).2.1, (binom_two _).2.2]
  norm_num [recoveryGain]

/-- At p = 1/5, both the base comparison and a nonzero tangent
separate from the bounded-check Delfosse–Zémor ceiling. -/
theorem weightSix_separation :
    recoveryCeiling (1 / 5) 6 2 3 1 < 4834 / 10000 ∧
      recoveryBase (1 / 5) 6 = 606 / 1231 ∧ 5021 / 10000 < delfosseZemor (1 / 5) 6 := by
  rw [weightSix_fifth_values.2]
  norm_num [recoveryBase, delfosseZemor]

/-- At p = 1/3 the fourth line needs both corrections to cross 3/10. -/
theorem weightSix_third_separation :
    recoveryCeiling (1 / 3) 6 2 4 1 < 3 / 10 ∧
      3 / 10 < recoveryBase (1 / 3) 6 ∧ 3 / 10 < rateCeiling (1 / 3) 6 2 4 1 := by
  rw [weightSix_third_values.2]
  simp only [rateCeiling, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two _).2.1, (binom_two _).2.2]
  norm_num [recoveryBase]

variable {ι k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]
    {S : StabCode ι} {M : κ → Pauli ι}

private theorem weightSix_converse (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    {p R c : ℝ} {t : ℕ} (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hR : R * Fintype.card ι ≤ S.numLogical) (h : recoveryCeiling p 6 2 t 1 < R)
    (hc : 1 / c ≤ (recoverySlope p 6 2 t * (R - recoveryCeiling p 6 2 t 1)) ^ 2 / (32 * p))
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / c) := by
  refine (entFidelity_iid_le_of_recoveryRate (t := t) hM hp hp' (by decide) hw
    (sub_nonneg.mpr h.le) (by simpa only [add_sub_cancel] using hR) U hD).trans (exp_le_exp.mpr ?_)
  rw [neg_div, neg_div, neg_le_neg_iff, mul_div_assoc, div_eq_mul_one_div _ c]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

/-- Erasure probability 1/5, coding rate at least 1/2. -/
theorem entFidelity_iid_weightSix (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 5)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 46200) := by
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
  refine weightSix_converse (t := 3) (R := 1 / 2) hM hw (by norm_num) (by norm_num)
    (by linarith only [hc]) (by linarith only [weightSix_separation.1]) ?_ U hD
  rw [weightSix_fifth_values.1, weightSix_fifth_values.2]
  norm_num

/-- Erasure probability 1/3, coding rate at least 3/10. -/
theorem entFidelity_iid_weightSix_third (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    (hR : 3 * Fintype.card ι ≤ 10 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 3)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 236000000) := by
  have hc : 3 * (Fintype.card ι : ℝ) ≤ 10 * S.numLogical := by exact_mod_cast hR
  refine weightSix_converse hM hw (by norm_num) (by norm_num)
    (by linarith only [hc]) weightSix_third_separation.1 ?_ U hD
  rw [weightSix_third_values.1, weightSix_third_values.2]
  norm_num

/-- Exact algebraic form of the singleton-class improvement criterion over Delfosse–Zémor
Theorem 3.8 for any group size bound `B ≥ 1` and group density `γ`. -/
theorem rateCeiling_lt_delfosseZemor_of_mul_gt {p γ : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    {w B : ℕ} (hw : 0 < w) (hB : 0 < B)
    (h : B * γ * (1 - (1 - 2 * p) * (1 - p) ^ (w - 1)) < w * p) :
    rateCeiling p w (2 * B) (2 * B) γ < delfosseZemor p w := by
  have hden : 0 < 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) := by
    have h1 : (1 - p) ^ (w - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : (1 - 2 * p) * (1 - p) ^ (w - 1) ≤ 1 - 2 * p :=
      mul_le_of_le_one_right (by linarith) h1
    linarith
  have hdz : 1 - delfosseZemor p w = 2 * p / (1 - (1 - 2 * p) * (1 - p) ^ (w - 1)) := by
    unfold delfosseZemor
    field_simp [hden.ne']
    ring
  apply rateCeiling_lt_delfosseZemor hp hp' hw (by omega)
  rw [hdz, ← mul_div_assoc, lt_div_iff₀ hden, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- **Universal regime beating Delfosse–Zémor Theorem 3.8.** For every `0 < p < 1/2`,
every check weight `w` and group size bound `B ≥ 1` with `B * γ ≤ w * p` (in particular
for i.i.d. erasures `B = 1, γ = 1` whenever `w ≥ 3` and `1 / w ≤ p < 1 / 2`), the
singleton loss-class ceiling is strictly below `delfosseZemor p w`. -/
theorem rateCeiling_lt_delfosseZemor_of_le_mul {p γ : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    {w B : ℕ} (hw : 0 < w) (hB : 0 < B) (hγ : 0 ≤ γ) (h : (B : ℝ) * γ ≤ w * p) :
    rateCeiling p w (2 * B) (2 * B) γ < delfosseZemor p w := by
  have hpos : 0 < (1 - 2 * p) * (1 - p) ^ (w - 1) := by
    have h1 : 0 < 1 - 2 * p := by linarith
    have h2 : 0 < 1 - p := by linarith
    positivity
  have hlt : 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) < 1 := by linarith
  have hBγ : 0 ≤ (B : ℝ) * γ := by positivity
  refine rateCeiling_lt_delfosseZemor_of_mul_gt hp hp' hw hB ?_
  rcases hBγ.eq_or_lt with h0 | hposBγ
  · rw [← h0, zero_mul]
    positivity
  · exact (mul_lt_of_lt_one_right hposBγ hlt).trans_le h

/-- **Infinite-family strong converse at the Delfosse–Zémor boundary.** For every
`w ≥ 3` and every i.i.d. erasure rate `p ∈ [1 / w, 1 / 2)`, every stabilizer code
generated by checks of weight at most `w` whose rate meets or exceeds the Delfosse–Zémor
Theorem 3.8 ceiling `delfosseZemor p w` has exponentially decaying entanglement fidelity
with an explicit strictly positive exponent. -/
theorem entFidelity_iid_le_exp_at_delfosseZemor {ι k : Type} {κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]
    {S : StabCode ι} {M : κ → Pauli ι} {p : ℝ} {w : ℕ}
    (hM : S.IsGeneratedBy M) (hp : 0 < p) (hp' : p < 1 / 2)
    (hw : ∀ i, (M i).weight ≤ w) (hw0 : 0 < w) (hwp : 1 ≤ (w : ℝ) * p)
    (hR : delfosseZemor p w * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let c := (rateSlope p w 2 2 * (delfosseZemor p w - rateCeiling p w 2 2 1)) ^ 2 / (8 * p)
    0 < c ∧
      entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) ≤ exp (-((Fintype.card ι : ℝ) * c)) := by
  have hlt : rateCeiling p w 2 2 1 < delfosseZemor p w := by
    simpa only [Nat.cast_one, mul_one] using
      rateCeiling_lt_delfosseZemor_of_le_mul (B := 1) (γ := 1) hp hp' hw0 Nat.one_pos
        zero_le_one (by simpa using hwp)
  have hslope : 0 < rateSlope p w 2 2 := rateSlope_pos hp hp'.le w 2 2
  have hε : 0 < delfosseZemor p w - rateCeiling p w 2 2 1 := sub_pos.2 hlt
  refine ⟨by positivity, ?_⟩
  have hgap : (rateCeiling p w 2 2 1 + (delfosseZemor p w - rateCeiling p w 2 2 1)) *
      Fintype.card ι ≤ S.numLogical := by
    simpa only [add_sub_cancel] using hR
  have h := entFidelity_iid_le_of_rate hM hp hp'.le hw hε.le hgap U hD
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

/-- **Grouped infinite-family strong converse at the Delfosse–Zémor boundary.** For
independent correlated loss groups of size at most `B ≥ 1` with group density `γ = m / n`
satisfying `B * γ ≤ w * p` (in particular for equal-size groups `B * γ = 1` whenever
`1 ≤ w * p`), every stabilizer code whose checks touch at most `w` groups and whose rate
meets or exceeds `delfosseZemor p w` has exponentially decaying entanglement fidelity. -/
theorem fidelity_le_exp_at_delfosseZemor {ι β k : Type} {κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype k] [DecidableEq k]
    (b : ι → β) {S : StabCode ι} {M : κ → Pauli ι} {p γ : ℝ} {w B : ℕ}
    (hM : S.IsGeneratedBy M) (hp : 0 < p) (hp' : p < 1 / 2)
    (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w) (hw0 : 0 < w)
    (hB : ∀ j, (Fintype.preimage b {j}).card ≤ B) (hB0 : 0 < B)
    (hγ : γ * Fintype.card ι = Fintype.card β) (hγ0 : 0 ≤ γ)
    (hwp : (B : ℝ) * γ ≤ (w : ℝ) * p)
    (hR : delfosseZemor p w * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let c := (rateSlope p w (2 * B) (2 * B) *
      (delfosseZemor p w - rateCeiling p w (2 * B) (2 * B) γ)) ^ 2 / (8 * p * B)
    0 < c ∧ fidelity b (fun _ => p) U D ≤ exp (-((Fintype.card ι : ℝ) * c)) := by
  have hlt : rateCeiling p w (2 * B) (2 * B) γ < delfosseZemor p w :=
    rateCeiling_lt_delfosseZemor_of_le_mul hp hp' hw0 hB0 hγ0 hwp
  have hslope : 0 < rateSlope p w (2 * B) (2 * B) := rateSlope_pos hp hp'.le w (2 * B) (2 * B)
  have hε : 0 < delfosseZemor p w - rateCeiling p w (2 * B) (2 * B) γ := sub_pos.2 hlt
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB0
  refine ⟨by positivity, ?_⟩
  have hgap : (rateCeiling p w (2 * B) (2 * B) γ +
      (delfosseZemor p w - rateCeiling p w (2 * B) (2 * B) γ)) * Fintype.card ι ≤ S.numLogical := by
    simpa only [add_sub_cancel] using hR
  have h := fidelity_le_of_rate b hM hp hp'.le hw hB hγ hε.le hgap U hD
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

end GroupLoss
