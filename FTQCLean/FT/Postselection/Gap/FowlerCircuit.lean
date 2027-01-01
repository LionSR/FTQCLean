/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Threshold
import FTQCLean.FT.Postselection.Gap.Matching

/-!
# Postselection by the gap for Fowler's circuit

The surface code of distance `d = m + 1` with `T + 1` rounds of the syndrome circuit of Fowler
(`1206.0800v2`, Fig. 2) and depolarizing noise on every operation. A minimum-cost matching decoder
rejects a run if the gap is at most `g d log (p₀ / p)`, where `p₀` is the threshold proved for the
matching decoder in `FT/Surface/FowlerCircuit/Threshold.lean`: `1/980` for the printed circuit and
`1/760` for the circuit with six steps in a round. With `ρ = √(p / p₀)`, for every `p < p₀`:

* a run is accepted and fails with probability at most `5 (T + 2) d ρ ^ ((1 + g) d) / (1 - ρ)`
  (`eightStep_acceptedFail_le`), for every `g ≥ 0`;
* a run is rejected with probability at most `5 (T + 2) d ρ ^ ((1 - g) d) / (1 - ρ)`
  (`eightStep_rejected_le`).

Without postselection the exponent is `d` (`eightStep_logicalFail_le`). So for `g < 1` the exponent
grows by the factor `1 + g`, and the probability of rejection still vanishes exponentially in `d`.

Chen et al., arXiv:2510.05222, observe such a gain numerically and support it with a large-deviation
principle that they do not prove. Here the noise is circuit-level noise, the lines of the matching
graph and their rates come from the circuit, and nothing is assumed about them. Not proved: that the
exponents are optimal for this circuit, and anything for `p` between `p₀` and the true threshold.
-/

open Finset Matrix

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The probability that the gap of the syndrome is at most `γ`, so that the run is rejected. The
cost of a line `e` is `-log (lineRate b m p h e)`. -/
noncomputable def rejected (b : CheckBasis) (m T : ℕ) (p h γ : ℝ) : ℝ :=
  eventProb ((circuit b m T).depolWeight (strength p h)) fun Φ =>
    (problem b m T).SmallGap ((matchingGraph b m T).linkCost (lineRate b m p h)) γ
      ((problem b m T).H *ᵥ F2.indicator Φ)

/-- The probability that the gap of the syndrome is more than `γ`, so that the run is accepted, and
that the correction of the decoder leaves an error that flips the logical operator. -/
noncomputable def acceptedFail (p h γ : ℝ) (dec : Decoder (problem b m T)) : ℝ :=
  eventProb ((circuit b m T).depolWeight (strength p h)) fun Φ =>
    ¬ (problem b m T).SmallGap ((matchingGraph b m T).linkCost (lineRate b m p h)) γ
        ((problem b m T).H *ᵥ F2.indicator Φ) ∧
      (problem b m T).L *ᵥ (F2.indicator Φ +
        dec.decode ((problem b m T).H *ᵥ F2.indicator Φ)) ≠ 0

/-- The probability that some correction in the wrong class cannot be improved by more than `δ` by a
logical operator, under the summability condition of `logicalFail_le_of_sum_le`. -/
theorem isBiased_le_of_sum_le {p h : ℝ} (δ : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 100) (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hm : 1 ≤ m) {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ directions b, 2 * √(lineRate b m p h s(u, u + x)) /
      (ρ + 2 * √(lineRate b m p h s(u, u + x))) ≤ 1)
    (hK : ∀ e, ρ + 2 * √(lineRate b m p h e) ≤ K) :
    eventProb ((circuit b m T).depolWeight (strength p h)) (fun Φ => ∃ n,
        (problem b m T).IsBiased ((matchingGraph b m T).linkCost (lineRate b m p h)) δ
          (F2.indicator Φ) n) ≤
      ((T + 2) * (m + 1) : ℕ) * ((Real.exp (δ / 2) * 2 ^ 2) * (K * (ρ ^ m / (1 - ρ)))) := by
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ _).trans (hK s(0, 0))
  refine ((matchingGraph b m T).prob_isBiased_le neg_mem_directions
    (fun μ u v => sub_mem_directions) (fun μ e he => ?_)
    (h := (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))) (by cases b <;> decide)
    (d := m + 1) (fun a ha => le_of_eq ha) (fun b hb => ?_) (by omega) (S := startVertices m T)
    (fun a ha μ e he hae => ?_)
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hh) fun n => ?_)
    (κ := 2) one_le_two (rate_le hp.le hh hm) hρ0 hρ1 hsum hK0 (fun u x _ => hK _)).trans ?_
  · rcases lineRate_of_lab (p := p) (h := h) he with h1 | ⟨x, h1⟩ <;> rw [h1]
    · positivity
    · unfold dirRate
      split_ifs <;> positivity
  · have : b.2.1 = m + 1 := hb
    simp [this]
  · obtain ⟨ht, -, hY⟩ := mem_box_of_lab he hae
    obtain ⟨t, X, Y⟩ := a
    obtain rfl : X = 0 := ha
    simp only at ht hY
    refine mem_image.2 ⟨(t.toNat, Y.toNat), ?_, ?_⟩
    · refine mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩ <;> simp only <;> omega
    · simp only [Prod.mk.injEq, true_and]
      omega
  · unfold strength
    split_ifs <;> linarith
  · rw [Nat.add_sub_cancel]
    have : 0 ≤ 1 - ρ := by linarith
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_startVertices_le) (by positivity)

/-- The bound for biased corrections from the numerical bounds of `logicalFail_le_of_bounds`: it is
`e^(δ/2)` times the bound for the failure of the matching decoder. -/
theorem isBiased_le_of_bounds {p h N W₁ W₂ W₃ W₄ W₅ : ℝ} (δ : ℝ) (hN : 100 ≤ N) (hp : 0 < p)
    (hpN : p < 1 / N) (hh : 0 ≤ h) (hhp : h ≤ p) (hm : 1 ≤ m)
    (hW₀ : 0 ≤ W₁ ∧ 0 ≤ W₂ ∧ 0 ≤ W₃ ∧ 0 ≤ W₄ ∧ 0 ≤ W₅)
    (h₁ : (52 * p + 20 * h) / 15 ≤ W₁ ^ 2 / 4 * (N * p))
    (h₂ : (28 * p + 20 * h) / 15 ≤ W₂ ^ 2 / 4 * (N * p))
    (h₃ : 16 / 15 ≤ W₃ ^ 2 / 4 * N) (h₄ : 8 / 15 ≤ W₄ ^ 2 / 4 * N) (h₅ : 22 / 15 ≤ W₅ ^ 2 / 4 * N)
    (hsum : 4 * (W₁ / (1 + W₁)) + 2 * (W₂ / (1 + W₂)) + 2 * (W₃ / (1 + W₃)) +
      4 * (W₄ / (1 + W₄)) ≤ 1)
    (hsum' : 3 * (W₁ / (1 + W₁)) + 2 * (W₂ / (1 + W₂)) + 2 * (W₅ / (1 + W₅)) +
      4 * (W₄ / (1 + W₄)) ≤ 1)
    (hW : W₁ ≤ 1 / 4 ∧ W₂ ≤ 1 / 4 ∧ W₃ ≤ 1 / 4 ∧ W₄ ≤ 1 / 4 ∧ W₅ ≤ 1 / 4) :
    eventProb ((circuit b m T).depolWeight (strength p h)) (fun Φ => ∃ n,
        (problem b m T).IsBiased ((matchingGraph b m T).linkCost (lineRate b m p h)) δ
          (F2.indicator Φ) n) ≤
      Real.exp (δ / 2) * (5 * (T + 2) * (m + 1) * √(p * N) ^ (m + 1) / (1 - √(p * N))) := by
  have hN0 : 0 < N := by linarith
  have hpN' : p * N < 1 := (lt_div_iff₀ hN0).1 hpN
  have hp1 : p ≤ 1 / 100 := by nlinarith
  obtain ⟨hW₁, hW₂, hW₃, hW₄, hW₅⟩ := hW₀
  set ρ := √(p * N) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hpN')
  have hρ2 : ρ ^ 2 = N * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have s₁ := step_term_le hρ0 hW₁ (hρ2 ▸ h₁)
  have s₂ := step_term_le hρ0 hW₂ (hρ2 ▸ h₂)
  have s₃ := step_term_le (ε := 16 * p / 15) hρ0 hW₃ (by rw [hρ2]; nlinarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 hW₄ (by rw [hρ2]; nlinarith)
  have s₅ := step_term_le (ε := 22 * p / 15) hρ0 hW₅ (by rw [hρ2]; nlinarith)
  refine (isBiased_le_of_sum_le δ hp hp1 hh (hhp.trans hp1) hm hρ0 hρ1 (K := 5 / 4 * ρ)
    (sum_lineRate_le (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity)
      (by positivity) (by positivity) (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 hsum hsum')
    fun e => ?_).trans_eq ?_
  · have key : ∀ {W : ℝ}, W ≤ 1 / 4 → W * ρ ≤ 1 / 4 * ρ :=
      fun h => mul_le_mul_of_nonneg_right h hρ0.le
    induction e with
    | _ u v =>
      rw [lineRate_mk]
      unfold dirRate
      split_ifs
      · linarith [s₅.1, key hW.2.2.2.2]
      · linarith [s₁.1, key hW.1]
      · linarith [s₂.1, key hW.2.1]
      · linarith [s₃.1, key hW.2.2.1]
      · linarith [s₄.1, key hW.2.2.2.1]
      · rw [Real.sqrt_zero]
        linarith
  · push_cast
    ring

/-- **The printed circuit**: the probability that some correction in the wrong class cannot be
improved by more than `δ` is at most `e^(δ/2)` times the bound of `eightStep_logicalFail_le`. -/
theorem eightStep_isBiased_le {p : ℝ} (δ : ℝ) (hp : 0 < p) (hp0 : p < 1 / 980) (hm : 1 ≤ m) :
    eventProb ((circuit b m T).depolWeight (strength p p)) (fun Φ => ∃ n,
        (problem b m T).IsBiased ((matchingGraph b m T).linkCost (lineRate b m p p)) δ
          (F2.indicator Φ) n) ≤
      Real.exp (δ / 2) *
        (5 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1) / (1 - √(p * 980))) :=
  isBiased_le_of_bounds (W₁ := 0.13998) (W₂ := 0.11429) (W₃ := 0.06599) (W₄ := 0.04666)
    (W₅ := 0.0774) δ (by norm_num) hp hp0 hp.le le_rfl hm (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **The six-step circuit**: the bound for biased corrections, with the threshold `1/760`. -/
theorem sixStep_isBiased_le {p : ℝ} (δ : ℝ) (hp : 0 < p) (hp0 : p < 1 / 760) (hm : 1 ≤ m) :
    eventProb ((circuit b m T).depolWeight (strength p 0)) (fun Φ => ∃ n,
        (problem b m T).IsBiased ((matchingGraph b m T).linkCost (lineRate b m p 0)) δ
          (F2.indicator Φ) n) ≤
      Real.exp (δ / 2) *
        (5 * (T + 2) * (m + 1) * √(p * 760) ^ (m + 1) / (1 - √(p * 760))) :=
  isBiased_le_of_bounds (W₁ := 0.13508) (W₂ := 0.09912) (W₃ := 0.07493) (W₄ := 0.05299)
    (W₅ := 0.0879) δ (by norm_num) hp hp0 le_rfl hp.le hm (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- An accepted failure gives a correction with bias `-γ`. -/
theorem acceptedFail_le_isBiased {p h : ℝ} (γ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p h dec) :
    acceptedFail p h γ dec ≤ eventProb ((circuit b m T).depolWeight (strength p h)) fun Φ => ∃ n,
      (problem b m T).IsBiased ((matchingGraph b m T).linkCost (lineRate b m p h)) (-γ)
        (F2.indicator Φ) n :=
  eventProb_mono ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hh0) fun n =>
    by unfold strength; split_ifs <;> assumption).nonneg
    fun Φ hΦ => ⟨dec.decode ((problem b m T).H *ᵥ F2.indicator Φ),
      DistProblem.isBiased_of_fail hdec hΦ.1 hΦ.2⟩

/-- A rejected run has a correction with bias `γ`. -/
theorem rejected_le_isBiased {p h γ : ℝ} (hγ : 0 ≤ γ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) :
    rejected b m T p h γ ≤ eventProb ((circuit b m T).depolWeight (strength p h)) fun Φ => ∃ n,
      (problem b m T).IsBiased ((matchingGraph b m T).linkCost (lineRate b m p h)) γ
        (F2.indicator Φ) n :=
  eventProb_mono ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hh0) fun n =>
    by unfold strength; split_ifs <;> assumption).nonneg
    fun _ hΦ => DistProblem.exists_isBiased_of_smallGap hΦ hγ

/-- **The threshold for the gap**: `g d log (p₀ / p)` for the code of distance `d = m + 1`, where
`p₀ = 1 / N`. -/
noncomputable def gapThreshold (N : ℝ) (m : ℕ) (p g : ℝ) : ℝ :=
  -(g * (m + 1) * Real.log (p * N))

theorem gapThreshold_nonneg {N p g : ℝ} (hN : 0 < N) (hp : 0 < p) (hpN : p < 1 / N) (hg : 0 ≤ g) :
    0 ≤ gapThreshold N m p g := by
  have h1 : p * N < 1 := (lt_div_iff₀ hN).1 hpN
  have h2 : Real.log (p * N) ≤ 0 := Real.log_nonpos (by positivity) h1.le
  have h3 : 0 ≤ g * (m + 1) := by positivity
  unfold gapThreshold
  nlinarith

/-- The factor `e^(± γ/2)` is the power `ρ ^ (∓ g d)` of `ρ = √(p / p₀)`. -/
theorem exp_gapThreshold_mul {N p : ℝ} (a g : ℝ) (hN : 0 < N) (hp : 0 < p) :
    Real.exp (a * gapThreshold N m p g / 2) * √(p * N) ^ (m + 1) =
      √(p * N) ^ ((1 - a * g) * (m + 1)) := by
  have h0 : 0 < p * N := by positivity
  have h1 : 0 < √(p * N) := Real.sqrt_pos.2 h0
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h1, ← Real.exp_add,
    Real.log_sqrt h0.le]
  unfold gapThreshold
  push_cast
  congr 1
  ring

/-- **Accepted runs fail with a larger exponent** (circuit-level noise, the printed circuit). For
`p < 1/980`, a matching decoder that rejects a run if the gap is at most `g d log (1 / (980 p))`
accepts the run and fails with probability at most `5 (T + 2) d ρ ^ ((1 + g) d) / (1 - ρ)`, where
`d = m + 1` and `ρ = √(980 p)`. Without postselection the bound has the exponent `d`
(`eightStep_logicalFail_le`). Compare the numerical observations of arXiv:2510.05222. -/
theorem eightStep_acceptedFail_le {p : ℝ} (g : ℝ) (hp : 0 < p) (hp0 : p < 1 / 980) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p p dec) :
    acceptedFail p p (gapThreshold 980 m p g) dec ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ ((1 + g) * (m + 1)) / (1 - √(p * 980)) := by
  refine (acceptedFail_le_isBiased _ hp.le (by linarith) hp.le (by linarith) hdec).trans
    ((eightStep_isBiased_le _ hp hp0 hm).trans_eq ?_)
  have h := exp_gapThreshold_mul (m := m) (-1) g (by norm_num : (0 : ℝ) < 980) hp
  rw [neg_one_mul, neg_one_mul, sub_neg_eq_add] at h
  rw [← h]
  ring

/-- **Few runs are rejected** (circuit-level noise, the printed circuit): for `p < 1/980` the gap is
at most `g d log (1 / (980 p))` with probability at most
`5 (T + 2) d ρ ^ ((1 - g) d) / (1 - ρ)`, where `d = m + 1` and `ρ = √(980 p)`. For `g < 1` this
vanishes exponentially in `d`. -/
theorem eightStep_rejected_le {p g : ℝ} (hg : 0 ≤ g) (hp : 0 < p) (hp0 : p < 1 / 980)
    (hm : 1 ≤ m) :
    rejected b m T p p (gapThreshold 980 m p g) ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ ((1 - g) * (m + 1)) / (1 - √(p * 980)) := by
  refine (rejected_le_isBiased (gapThreshold_nonneg (by norm_num) hp hp0 hg) hp.le (by linarith)
    hp.le (by linarith)).trans ((eightStep_isBiased_le _ hp hp0 hm).trans_eq ?_)
  have h := exp_gapThreshold_mul (m := m) 1 g (by norm_num : (0 : ℝ) < 980) hp
  rw [one_mul, one_mul] at h
  rw [← h]
  ring

/-- **Accepted runs fail with a larger exponent**, for the circuit with six steps in a round and
the threshold `1/760`. -/
theorem sixStep_acceptedFail_le {p : ℝ} (g : ℝ) (hp : 0 < p) (hp0 : p < 1 / 760) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p 0 dec) :
    acceptedFail p 0 (gapThreshold 760 m p g) dec ≤
      5 * (T + 2) * (m + 1) * √(p * 760) ^ ((1 + g) * (m + 1)) / (1 - √(p * 760)) := by
  refine (acceptedFail_le_isBiased _ hp.le (by linarith) le_rfl zero_le_one hdec).trans
    ((sixStep_isBiased_le _ hp hp0 hm).trans_eq ?_)
  have h := exp_gapThreshold_mul (m := m) (-1) g (by norm_num : (0 : ℝ) < 760) hp
  rw [neg_one_mul, neg_one_mul, sub_neg_eq_add] at h
  rw [← h]
  ring

/-- **Few runs are rejected**, for the circuit with six steps in a round and the threshold
`1/760`. -/
theorem sixStep_rejected_le {p g : ℝ} (hg : 0 ≤ g) (hp : 0 < p) (hp0 : p < 1 / 760)
    (hm : 1 ≤ m) :
    rejected b m T p 0 (gapThreshold 760 m p g) ≤
      5 * (T + 2) * (m + 1) * √(p * 760) ^ ((1 - g) * (m + 1)) / (1 - √(p * 760)) := by
  refine (rejected_le_isBiased (gapThreshold_nonneg (by norm_num) hp hp0 hg) hp.le (by linarith)
    le_rfl zero_le_one).trans ((sixStep_isBiased_le _ hp hp0 hm).trans_eq ?_)
  have h := exp_gapThreshold_mul (m := m) 1 g (by norm_num : (0 : ℝ) < 760) hp
  rw [one_mul, one_mul] at h
  rw [← h]
  ring

end FowlerCircuit
