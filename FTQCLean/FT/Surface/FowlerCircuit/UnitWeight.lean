/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.OutputLaw
import FTQCLean.FT.Surface.FowlerCircuit.FowlerThreshold
import FTQCLean.FT.Counting.Peierls

/-!
# Matching with weight one for every line

Fowler (`1206.0800v2`, p. 3) gives every line of the matching graph the weight `1`. The threshold
theorems of `Threshold.lean` are for a decoder that weights a line by `-log` of the bound for its
rate. This file treats the decoder of the source, on the same circuits and with the same noise.

The count is the one of the source: at most `11` continuations of a path at every vertex, and a
factor `2 √ε` for each line, where `ε` bounds the rates of all lines. This needs `ε < 1/484`. The
source takes `ε < 14 p / 5` and gets `p < 5/6776`. The largest bound in `LinkRates.lean` is
`72 p / 15` for the printed circuit with eight steps and `52 p / 15` for the circuit with six steps.
So the thresholds are

* `5/11616 > 4.3 · 10⁻⁴` for the printed circuit (`eightStep_unitWeight_logicalFail_le`);
* `15/25168 > 5.9 · 10⁻⁴` for the circuit with six steps (`sixStep_unitWeight_logicalFail_le`).

Lines that end on an open boundary can have twice this rate. A path has at most two of them, so this
costs a factor `4` and does not change the threshold.

## Main definitions

* `IsUnitMatchingDecoder`: decoders whose correction has the fewest lines.

## Main statements

* `unitWeight_logicalFail_le`: the bound for a common bound `ε` of the rates.
* `eightStep_unitWeight_tvDist_memoryLaw_le`, `sixStep_unitWeight_tvDist_memoryLaw_le`: the same for
  the output law of the quantum circuit.
-/

open Finset Matrix QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- **A matching decoder with weight `1` for every line**: the correction has the right syndrome and
the least number of faults that belong to a line. -/
def IsUnitMatchingDecoder (dec : Decoder (problem b m T)) : Prop :=
  dec.IsMinCost fun μ => if ((matchingGraph b m T).lab μ).isSome then 1 else 0

/-- Matching decoders with weight `1` exist. -/
theorem exists_isUnitMatchingDecoder :
    ∃ dec : Decoder (problem b m T), IsUnitMatchingDecoder dec :=
  ⟨_, (problem b m T).isMinCost_minCostDecoder _⟩

/-- Equal weights `-log ε` for all lines give the same decoders as the weight `1`. -/
theorem IsUnitMatchingDecoder.isMinCost {dec : Decoder (problem b m T)}
    (hdec : IsUnitMatchingDecoder dec) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    dec.IsMinCost ((matchingGraph b m T).linkCost fun _ => ε) := by
  have hcost : ∀ e, F2.cost ((matchingGraph b m T).linkCost fun _ => ε) e =
      -Real.log ε * F2.cost
        (fun μ => if ((matchingGraph b m T).lab μ).isSome then 1 else 0) e := by
    intro e
    unfold F2.cost
    rw [mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    unfold MatchingGraph.linkCost
    rcases h : (matchingGraph b m T).lab μ with _ | e' <;> simp [h]
  refine ⟨hdec.1, fun f e he => ?_⟩
  rw [hcost, hcost]
  exact mul_le_mul_of_nonneg_left (hdec.2 f e he) (neg_nonneg.2 (Real.log_nonpos hε0 hε1))

/-- Every bound of the table is at most the largest one. -/
theorem lineRate_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (e : Sym2 (ℤ × ℤ × ℤ)) :
    lineRate b m p h e ≤ (52 * p + 20 * h) / 15 := by
  induction e with
  | _ u v =>
    rw [lineRate_mk]
    unfold dirRate
    split_ifs <;> first | exact le_rfl | (apply div_le_div_of_nonneg_right <;> linarith) |
      positivity

theorem card_directions_le : (directions b).card ≤ 12 := by
  cases b <;> decide

/-- **The failure probability of matching with weight `1`.** Let `ε = (52 p + 20 h) / 15` be the
bound for all rates, and `ρ = 22 √ε < 1`. -/
theorem unitWeight_logicalFail_le {p h : ℝ} (hp : 0 < p) (hh : 0 ≤ h) (hm : 1 ≤ m)
    (hε : (52 * p + 20 * h) / 15 < 1 / 484) {dec : Decoder (problem b m T)}
    (hdec : IsUnitMatchingDecoder dec) :
    logicalFail p h dec ≤ 5 * (T + 2) * (m + 1) *
      (22 * √((52 * p + 20 * h) / 15)) ^ (m + 1) / (1 - 22 * √((52 * p + 20 * h) / 15)) := by
  set ε := (52 * p + 20 * h) / 15 with hεdef
  have hε0 : 0 < ε := by positivity
  have hs0 : 0 < √ε := Real.sqrt_pos.2 hε0
  have hs1 : 22 * √ε < 1 := (Fowler.twentyTwo_mul_sqrt_lt_one_iff hε0.le).2 hε
  have hstr : ∀ n, strength p h n ≤ 1 := fun n => by
    unfold strength
    split_ifs <;> linarith
  rw [logicalFail, hdec.1.failProb_eq]
  refine ((matchingGraph b m T).prob_logicalFail_le (ε := fun _ => ε) neg_mem_directions
    (fun μ u v => sub_mem_directions) (fun _ _ _ => by linarith) (fun _ _ _ => hε0)
    (h := (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))) (by cases b <;> decide)
    (d := m + 1) (fun a ha => le_of_eq ha) (fun b hb => ?_) (by omega) (S := startVertices m T)
    (fun a ha μ e he hae => ?_) (hdec.isMinCost hε0.le (by linarith))
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hh) hstr)
    (κ := 2) one_le_two (fun e => (rate_le hp.le hh hm e).trans ?_)
    (ρ := 22 * √ε) (K := 24 * √ε) (by positivity) hs1 (fun u => ?_) (by positivity)
    (fun _ _ _ => by linarith)).trans ?_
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
  · refine mul_le_mul_of_nonneg_left (lineRate_le hp.le hh e) ?_
    unfold MatchingGraph.boundaryFactor
    split_ifs <;> norm_num
  · have hterm : 2 * √ε / (22 * √ε + 2 * √ε) = 1 / 12 := by
      field_simp
      norm_num
    rw [sum_const, hterm, nsmul_eq_mul]
    have : ((directions b).card : ℝ) ≤ 12 := by exact_mod_cast card_directions_le
    linarith
  · have h1 : 0 < 1 - 22 * √ε := by linarith
    have hc : ((startVertices m T).card : ℝ) ≤ (T + 2) * (m + 1) := by
      exact_mod_cast card_startVertices_le
    rw [Nat.add_sub_cancel]
    calc ((startVertices m T).card : ℝ) *
          (2 ^ 2 * (24 * √ε * ((22 * √ε) ^ m / (1 - 22 * √ε))))
        ≤ (T + 2) * (m + 1) * (2 ^ 2 * (24 * √ε * ((22 * √ε) ^ m / (1 - 22 * √ε)))) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 48 / 11 * ((T + 2) * (m + 1) * (22 * √ε) ^ (m + 1) / (1 - 22 * √ε)) := by ring
      _ ≤ 5 * ((T + 2) * (m + 1) * (22 * √ε) ^ (m + 1) / (1 - 22 * √ε)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

/-- `22 √ε` in terms of the threshold. -/
theorem twentyTwo_mul_sqrt {ε x : ℝ} (h : 484 * ε = x) : 22 * √ε = √x := by
  rw [← h, Real.sqrt_mul (by norm_num), show (484 : ℝ) = 22 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **Matching with weight `1` on the printed circuit** (Fowler `1206.0800v2`, p. 3, with the
circuits of his Fig. 2): for `p < 5/11616 ≈ 4.30 · 10⁻⁴` the decoder fails with probability at most
`5 (T + 2) d ρ ^ d / (1 - ρ)`, with `d = m + 1` and `ρ = √(11616 p / 5)`. The source has the
threshold `7.4 · 10⁻⁴`, from a bound for the rates that these circuits do not satisfy; see
`docs/paper-gaps/fowler_line_rates.tex`. -/
theorem eightStep_unitWeight_logicalFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 5 / 11616) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsUnitMatchingDecoder dec) :
    logicalFail p p dec ≤
      5 * (T + 2) * (m + 1) * √(11616 / 5 * p) ^ (m + 1) / (1 - √(11616 / 5 * p)) := by
  rw [← twentyTwo_mul_sqrt (ε := (52 * p + 20 * p) / 15) (by ring)]
  exact unitWeight_logicalFail_le hp hp.le hm (by linarith) hdec

/-- **Matching with weight `1` on the circuit with six steps**, with threshold
`15/25168 ≈ 5.96 · 10⁻⁴`. -/
theorem sixStep_unitWeight_logicalFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 15 / 25168) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsUnitMatchingDecoder dec) :
    logicalFail p 0 dec ≤
      5 * (T + 2) * (m + 1) * √(25168 / 15 * p) ^ (m + 1) / (1 - √(25168 / 15 * p)) := by
  rw [← twentyTwo_mul_sqrt (ε := (52 * p + 20 * 0) / 15) (by ring)]
  exact unitWeight_logicalFail_le hp le_rfl hm (by linarith) hdec

/-- The bound for the corrected logical operator of the quantum circuit with eight steps. -/
theorem eightStep_unitWeight_tvDist_memoryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 5 / 11616)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)} (hdec : IsUnitMatchingDecoder dec) :
    tvDist (memoryLaw p p dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(11616 / 5 * p) ^ (m + 1) / (1 - √(11616 / 5 * p)) :=
  (tvDist_memoryLaw_eq hp.le (by linarith) hp.le (by linarith) dec).trans_le
    (eightStep_unitWeight_logicalFail_le hp hp0 hm hdec)

/-- The bound for the corrected logical operator of the quantum circuit with six steps. -/
theorem sixStep_unitWeight_tvDist_memoryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 15 / 25168)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)} (hdec : IsUnitMatchingDecoder dec) :
    tvDist (memoryLaw p 0 dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(25168 / 15 * p) ^ (m + 1) / (1 - √(25168 / 15 * p)) :=
  (tvDist_memoryLaw_eq hp.le (by linarith) le_rfl zero_le_one dec).trans_le
    (sixStep_unitWeight_logicalFail_le hp hp0 hm hdec)

end FowlerCircuit
