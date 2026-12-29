/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.RecoveryConverse
import FTQCLean.FT.Erasure.Separation

/-!
# Universal boundary converses and distance-two sharpenings for local commutation recovery

Built directly on `RecoveryRate` and `RecoveryConverse`, this module records:

* `GroupLoss.recoveryBase_two`: at check weight `w = 2`, the zero-trial recovery ceiling
  `recoveryBase p 2` vanishes identically for every `0 < p`.
* `GroupLoss.fidelity_le_exp_at_delfosseZemor_all` and
  `GroupLoss.entFidelity_iid_le_exp_at_delfosseZemor_all`: for **every** check weight `w ≥ 2`,
  group size bound `B ≥ 1`, and erasure rate `0 < p < 1/2` (removing any `w p ≥ 1` or
  minimum-distance hypothesis), every stabilizer code whose rate meets or exceeds the
  Delfosse–Zémor Theorem 3.8 ceiling `delfosseZemor p w` has exponentially decaying
  entanglement fidelity with an explicit strictly positive exponent.
* Distance `d ≥ 2` (single-group-correctable) `4×` exponent sharpenings:
  `GroupLoss.entFidelity_iid_weightSix_distTwo` (`F_e ≤ exp(-n / 11600)` at
  `w = 6, p = 1/5, R ≥ 1/2`) and `GroupLoss.entFidelity_iid_weightSix_third_distTwo`
  (`F_e ≤ exp(-n / 59000000)` at `w = 6, p = 1/3, R ≥ 3/10`).
* Weight-`4` separation at `p = 1/10`, where `w(1 - R_DZ) < 2` so singleton loss classes alone
  do not improve `delfosseZemor (1/10) 4 > 0.5201`: `recoveryBase (1/10) 4 = 207/457 < 0.453`
  gives `F_e ≤ exp(-n / 11000)` unconditionally (`exp(-n / 2710)` at `d ≥ 2`) for `R ≥ 1/2`,
  and combining local commutation recovery with singleton loss classes unlocks `t = 2` to push
  `recoveryCeiling (1/10) 4 2 2 1 < 0.4203`, yielding `F_e ≤ exp(-n / 78000)` unconditionally
  (`exp(-n / 19500)` at `d ≥ 2`) even at rate `9/20 = 0.45`.
-/

open Finset Real Capacity binomialExcess

namespace GroupLoss

/-- At check weight two, the local-commutation zero-trial rate ceiling vanishes identically. -/
theorem recoveryBase_two {p : ℝ} (hp : 0 < p) : recoveryBase p 2 = 0 := by
  have hs : 1 - (1 - 2 * p) * (1 - p) ^ (2 - 1) - p * (1 - 2 * p) ^ (2 - 1) = 2 * p := by
    norm_num
    ring
  unfold recoveryBase
  rw [hs, div_self (by linarith : 2 * p ≠ 0), sub_self]

section Converses

variable {ι β k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype k] [DecidableEq k] (b : ι → β) {S : StabCode ι} {M : κ → Pauli ι} {p : ℝ} {w B : ℕ}

private theorem recoveryBaseSlope_pos (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w) :
    0 < 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1) := by
  rw [← recoverySlope_zero hp' hw Nat.one_pos]
  exact recoverySlope_pos hp hp' hw 1 0

/-- **Unconditional grouped strong converse at `recoveryBase p w`**, requiring only `w ≥ 2`
and `0 < p ≤ 1/2` (no distance or `w p ≥ 1` hypothesis). -/
theorem fidelity_le_of_recoveryBase (hM : S.IsGeneratedBy M)
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (sites b {j}).card ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (recoveryBase p w + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let A := 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1)
    fidelity b (fun _ => p) U D ≤
      exp (-(Fintype.card ι * (A * ε) ^ 2) / (32 * p * B)) := by
  have hl : (lossFactor b S : ℝ) ≤ 2 := by exact_mod_cast (lossFactor_bounds b S).2
  have h := fidelity_le_of_line b hp hp' hB (recoveryBaseSlope_pos hp hp' hw) hl
    (meanLogical_ge_recoveryBase b hM hp hp' hw hg) hε hgap U hD
  refine h.trans_eq (congrArg exp ?_)
  ring

/-- **Sharpened grouped strong converse at `recoveryBase p w`** when single loss groups are
correctable (`lossFactor = 1`), improving the exponent by `4×`. -/
theorem fidelity_le_of_recoveryBase_correctable (hM : S.IsGeneratedBy M)
    (hc : ∀ j, S.CorrectsErasure (sites b {j}))
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (sites b {j}).card ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (recoveryBase p w + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let A := 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1)
    fidelity b (fun _ => p) U D ≤
      exp (-(Fintype.card ι * (A * ε) ^ 2) / (8 * p * B)) := by
  have hl : (lossFactor b S : ℝ) ≤ 1 := by rw [lossFactor_eq_one b S hc]; norm_num
  have h := fidelity_le_of_line b hp hp' hB (recoveryBaseSlope_pos hp hp' hw) hl
    (meanLogical_ge_recoveryBase b hM hp hp' hw hg) hε hgap U hD
  refine h.trans_eq (congrArg exp ?_)
  ring

/-- **Memoryless i.i.d. strong converse at `recoveryBase p w`**, unconditional in distance. -/
theorem entFidelity_iid_le_of_recoveryBase (hM : S.IsGeneratedBy M)
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (M i).weight ≤ w)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (recoveryBase p w + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let A := 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1)
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤
      exp (-(Fintype.card ι * (A * ε) ^ 2) / (32 * p)) := by
  have hh (i : κ) : (blocks id (M i).toSymp).card ≤ w := by rw [blocks_id]; exact hg i
  have h := fidelity_le_of_recoveryBase (B := 1) id hM hp hp' hw hh (by simp) hε hgap U hD
  rw [fidelity, channel_map_id hp.le (by linarith)] at h
  simpa only [Nat.cast_one, mul_one] using h

/-- **Memoryless i.i.d. strong converse at `recoveryBase p w`** for distance `d ≥ 2`,
improving the exponent by `4×`. -/
theorem entFidelity_iid_le_of_recoveryBase_distTwo (hM : S.IsGeneratedBy M)
    (hd : S.DistGE 2) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (M i).weight ≤ w)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (recoveryBase p w + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let A := 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1)
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤
      exp (-(Fintype.card ι * (A * ε) ^ 2) / (8 * p)) := by
  have hc (j : ι) : S.CorrectsErasure (sites id {j}) := by
    rw [sites_id]
    exact StabCode.correctsErasure_of_card_lt hd (by simp)
  have hh (i : κ) : (blocks id (M i).toSymp).card ≤ w := by rw [blocks_id]; exact hg i
  have h := fidelity_le_of_recoveryBase_correctable (B := 1) id hM hc hp hp' hw hh
    (by simp) hε hgap U hD
  rw [fidelity, channel_map_id hp.le (by linarith)] at h
  simpa only [Nat.cast_one, mul_one] using h

/-- **Memoryless i.i.d. strong converse at `recoveryCeiling p w 2 t 1`** for distance `d ≥ 2`,
sharpening `entFidelity_iid_le_of_recoveryRate` by `4×` in the exponent. -/
theorem entFidelity_iid_le_of_recoveryRate_distTwo (hM : S.IsGeneratedBy M)
    (hd : S.DistGE 2) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (M i).weight ≤ w)
    {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (recoveryCeiling p w 2 t 1 + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤
      exp (-(Fintype.card ι * (recoverySlope p w 2 t * ε) ^ 2) / (8 * p)) := by
  have hc (j : ι) : S.CorrectsErasure (sites id {j}) := by
    rw [sites_id]
    exact StabCode.correctsErasure_of_card_lt hd (by simp)
  have hh (i : κ) : (blocks id (M i).toSymp).card ≤ w := by rw [blocks_id]; exact hg i
  have h := fidelity_le_of_recoveryRate (B := 1) (γ := 1) (t := t) id hM hp hp' hw hh
    (by simp) (by simp) hε hgap U hD
  rw [fidelity, channel_map_id hp.le (by linarith), lossFactor_eq_one id S hc] at h
  simpa only [Nat.cast_one, div_one, mul_one] using h

/-- **Universal grouped exponential strong converse at the Delfosse–Zémor boundary.**
For **every** check block-weight `w ≥ 2`, **every** group size bound `B ≥ 1`, and
**every** erasure rate `0 < p < 1/2` (removing any `B γ ≤ w p` or distance requirement),
every stabilizer code whose checks hit at most `w` loss groups and whose rate meets or
exceeds `delfosseZemor p w` has exponentially decaying grouped fidelity with an explicit
strictly positive exponent. -/
theorem fidelity_le_exp_at_delfosseZemor_all (hM : S.IsGeneratedBy M)
    (hp : 0 < p) (hp' : p < 1 / 2) (hw : 2 ≤ w) (hB0 : 0 < B)
    (hg : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (sites b {j}).card ≤ B)
    (hR : delfosseZemor p w * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let A := 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1)
    let c := (A * (delfosseZemor p w - recoveryBase p w)) ^ 2 / (32 * p * B)
    0 < c ∧ fidelity b (fun _ => p) U D ≤ exp (-((Fintype.card ι : ℝ) * c)) := by
  have hlt : recoveryBase p w < delfosseZemor p w := recoveryBase_lt_delfosseZemor hp hp' hw
  have hA : 0 < 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1) :=
    recoveryBaseSlope_pos hp hp'.le hw
  have hε : 0 < delfosseZemor p w - recoveryBase p w := sub_pos.2 hlt
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 hB0
  refine ⟨by positivity, ?_⟩
  have hgap : (recoveryBase p w + (delfosseZemor p w - recoveryBase p w)) * Fintype.card ι ≤
      S.numLogical := by
    simpa only [add_sub_cancel] using hR
  have h := fidelity_le_of_recoveryBase b hM hp hp'.le hw hg hB hε.le hgap U hD
  refine h.trans_eq (congrArg exp ?_)
  ring

/-- **Universal i.i.d. exponential strong converse at the Delfosse–Zémor boundary.**
For **every** check weight `w ≥ 2` and **every** i.i.d. erasure rate `0 < p < 1/2`
(removing any `w p ≥ 1` or minimum-distance requirement), every stabilizer code generated
by checks of weight at most `w` whose rate meets or exceeds `delfosseZemor p w` has
exponentially decaying entanglement fidelity with an explicit strictly positive exponent. -/
theorem entFidelity_iid_le_exp_at_delfosseZemor_all (hM : S.IsGeneratedBy M)
    (hp : 0 < p) (hp' : p < 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (M i).weight ≤ w)
    (hR : delfosseZemor p w * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let A := 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1)
    let c := (A * (delfosseZemor p w - recoveryBase p w)) ^ 2 / (32 * p)
    0 < c ∧
      entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) ≤ exp (-((Fintype.card ι : ℝ) * c)) := by
  have hlt : recoveryBase p w < delfosseZemor p w := recoveryBase_lt_delfosseZemor hp hp' hw
  have hA : 0 < 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1) :=
    recoveryBaseSlope_pos hp hp'.le hw
  have hε : 0 < delfosseZemor p w - recoveryBase p w := sub_pos.2 hlt
  refine ⟨by positivity, ?_⟩
  have hgap : (recoveryBase p w + (delfosseZemor p w - recoveryBase p w)) * Fintype.card ι ≤
      S.numLogical := by
    simpa only [add_sub_cancel] using hR
  have h := entFidelity_iid_le_of_recoveryBase hM hp hp'.le hw hg hε.le hgap U hD
  refine h.trans_eq (congrArg exp ?_)
  ring

end Converses

/-! ### Concrete finite separations and distance-two sharpenings -/

private theorem binom_two_all (z : ℝ) :
    binomialExcess 2 2 z = 0 ∧
    binomialExcess 3 2 z = z ^ 3 ∧
    binomialExcess 4 2 z = 4 * z ^ 3 * (1 - z) + 2 * z ^ 4 ∧
    binomialExcess 5 2 z = 10 * z ^ 3 * (1 - z) ^ 2 + 10 * z ^ 4 * (1 - z) + 3 * z ^ 5 := by
  norm_num [binomialExcess.eq_sum, sum_range_succ, Nat.choose]
  constructor <;> ring

private theorem weightSix_fifth_values :
    recoverySlope (1 / 5) 6 2 3 = 67493617031686 / 95367431640625 ∧
    recoveryCeiling (1 / 5) 6 2 3 1 = 16311922465734 / 33746808515843 := by
  simp only [recoveryCeiling, recoverySlope, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two_all _).2.1, (binom_two_all _).2.2.1]
  norm_num [recoveryGain]

private theorem weightSix_third_values :
    recoverySlope (1 / 3) 6 2 4 = 88773333544 / 94143178827 ∧
    recoveryCeiling (1 / 3) 6 2 4 1 = 39917930225 / 133160000316 := by
  simp only [recoveryCeiling, recoverySlope, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two_all _).2.2.1, (binom_two_all _).2.2.2]
  norm_num [recoveryGain]

private theorem weightFour_tenth_values :
    recoverySlope (1 / 10) 4 2 2 = 67424143 / 312500000 ∧
    recoveryCeiling (1 / 10) 4 2 2 1 = 56674143 / 134848286 := by
  simp only [recoveryCeiling, recoverySlope, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two_all _).1, (binom_two_all _).2.1]
  norm_num [recoveryGain]

/-- At `w = 4, p = 1/10`, `w (1 - R_DZ) < 2` so singleton loss classes alone do not
improve `delfosseZemor (1/10) 4 > 0.5201`, yet `recoveryBase (1/10) 4 = 207/457 < 0.453`
beats it by over `6.7` percentage points, and combining local commutation recovery with
singleton loss classes unlocks `t = 2` to push `recoveryCeiling (1/10) 4 2 2 1 < 0.4203`
(nearly `10` percentage points below Delfosse–Zémor). -/
theorem weightFour_tenth_separation :
    recoveryCeiling (1 / 10) 4 2 2 1 < 4203 / 10000 ∧
      recoveryBase (1 / 10) 4 = 207 / 457 ∧
      5201 / 10000 < delfosseZemor (1 / 10) 4 := by
  rw [weightFour_tenth_values.2]
  norm_num [recoveryBase, delfosseZemor]

section Concrete

variable {ι k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]
  {S : StabCode ι} {M : κ → Pauli ι}

/-- At distance `d ≥ 2`, the `w = 6, p = 1/5` rate-`1/2` bound sharpens by `4×` to
`F_e ≤ exp(-n / 11600)`. -/
theorem entFidelity_iid_weightSix_distTwo (hM : S.IsGeneratedBy M) (hd : S.DistGE 2)
    (hw : ∀ i, (M i).weight ≤ 6) (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 5)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 11600) := by
  let ε := 1 / 2 - recoveryCeiling (1 / 5) 6 2 3 1
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightSix_separation.1]
  have hg : (recoveryCeiling (1 / 5) 6 2 3 1 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_recoveryRate_distTwo (t := 3) hM hd
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num) (by decide) hw hε hg U hD).trans
    (exp_le_exp.mpr ?_)
  unfold ε
  rw [weightSix_fifth_values.1, weightSix_fifth_values.2, neg_div, neg_div, neg_le_neg_iff,
    mul_div_assoc, div_eq_mul_one_div _ 11600]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

/-- At distance `d ≥ 2`, the `w = 6, p = 1/3` rate-`3/10` bound sharpens by `4×` to
`F_e ≤ exp(-n / 59000000)`. -/
theorem entFidelity_iid_weightSix_third_distTwo (hM : S.IsGeneratedBy M) (hd : S.DistGE 2)
    (hw : ∀ i, (M i).weight ≤ 6) (hR : 3 * Fintype.card ι ≤ 10 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 3)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 59000000) := by
  let ε := 3 / 10 - recoveryCeiling (1 / 3) 6 2 4 1
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightSix_third_separation.1]
  have hg : (recoveryCeiling (1 / 3) 6 2 4 1 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : 3 * (Fintype.card ι : ℝ) ≤ 10 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_recoveryRate_distTwo (t := 4) hM hd
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) (by decide) hw hε hg U hD).trans
    (exp_le_exp.mpr ?_)
  unfold ε
  rw [weightSix_third_values.1, weightSix_third_values.2, neg_div, neg_div, neg_le_neg_iff,
    mul_div_assoc, div_eq_mul_one_div _ 59000000]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

/-- At erasure rate `1/10`, every stabilizer code of rate at least `1/2` generated by
checks of weight at most `4` satisfies `F_e ≤ exp(-n / 11000)` unconditionally. -/
theorem entFidelity_iid_weightFour_tenth (hM : S.IsGeneratedBy M)
    (hw : ∀ i, (M i).weight ≤ 4) (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 10)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 11000) := by
  let ε := 1 / 2 - recoveryBase (1 / 10) 4
  have hε : 0 ≤ ε := by unfold ε; rw [weightFour_tenth_separation.2.1]; norm_num
  have hg : (recoveryBase (1 / 10) 4 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_recoveryBase hM (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num) (by decide) hw hε hg U hD).trans (exp_le_exp.mpr ?_)
  unfold ε
  rw [weightFour_tenth_separation.2.1, neg_div, neg_div, neg_le_neg_iff, mul_div_assoc,
    div_eq_mul_one_div _ 11000]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

/-- At distance `d ≥ 2`, the `w = 4, p = 1/10` rate-`1/2` bound sharpens to
`F_e ≤ exp(-n / 2710)`. -/
theorem entFidelity_iid_weightFour_tenth_distTwo (hM : S.IsGeneratedBy M) (hd : S.DistGE 2)
    (hw : ∀ i, (M i).weight ≤ 4) (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 10)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 2710) := by
  let ε := 1 / 2 - recoveryBase (1 / 10) 4
  have hε : 0 ≤ ε := by unfold ε; rw [weightFour_tenth_separation.2.1]; norm_num
  have hg : (recoveryBase (1 / 10) 4 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_recoveryBase_distTwo hM hd (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num) (by decide) hw hε hg U hD).trans (exp_le_exp.mpr ?_)
  unfold ε
  rw [weightFour_tenth_separation.2.1, neg_div, neg_div, neg_le_neg_iff, mul_div_assoc,
    div_eq_mul_one_div _ 2710]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

/-- Even at rate `9/20 = 0.45` (strictly below both `delfosseZemor (1/10) 4 > 0.5201` and
`recoveryBase (1/10) 4 ≈ 0.4530`), combining local commutation recovery with singleton loss
classes proves `F_e ≤ exp(-n / 78000)` unconditionally for every weight-`4` stabilizer code
at erasure rate `1/10`. -/
theorem entFidelity_iid_weightFour_tenth_rate45 (hM : S.IsGeneratedBy M)
    (hw : ∀ i, (M i).weight ≤ 4) (hR : 9 * Fintype.card ι ≤ 20 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 10)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 78000) := by
  let ε := 9 / 20 - recoveryCeiling (1 / 10) 4 2 2 1
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightFour_tenth_separation.1]
  have hg : (recoveryCeiling (1 / 10) 4 2 2 1 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : 9 * (Fintype.card ι : ℝ) ≤ 20 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_recoveryRate (t := 2) hM (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num) (by decide) hw hε hg U hD).trans (exp_le_exp.mpr ?_)
  unfold ε
  rw [weightFour_tenth_values.1, weightFour_tenth_values.2, neg_div, neg_div, neg_le_neg_iff,
    mul_div_assoc, div_eq_mul_one_div _ 78000]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

/-- At distance `d ≥ 2`, the `w = 4, p = 1/10` rate-`9/20` bound sharpens to
`F_e ≤ exp(-n / 19500)`. -/
theorem entFidelity_iid_weightFour_tenth_rate45_distTwo (hM : S.IsGeneratedBy M) (hd : S.DistGE 2)
    (hw : ∀ i, (M i).weight ≤ 4) (hR : 9 * Fintype.card ι ≤ 20 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 10)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 19500) := by
  let ε := 9 / 20 - recoveryCeiling (1 / 10) 4 2 2 1
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightFour_tenth_separation.1]
  have hg : (recoveryCeiling (1 / 10) 4 2 2 1 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : 9 * (Fintype.card ι : ℝ) ≤ 20 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_recoveryRate_distTwo (t := 2) hM hd
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) (by decide) hw hε hg U hD).trans
    (exp_le_exp.mpr ?_)
  unfold ε
  rw [weightFour_tenth_values.1, weightFour_tenth_values.2, neg_div, neg_div, neg_le_neg_iff,
    mul_div_assoc, div_eq_mul_one_div _ 19500]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

end Concrete

end GroupLoss
