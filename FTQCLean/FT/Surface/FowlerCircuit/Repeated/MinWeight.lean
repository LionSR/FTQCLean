/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Threshold

/-!
# Minimum-weight matching for the circuit with repeated measurements

The surface code circuit of `1009.3686`, Fig. 1, measures its ancillas in every round and never
resets them. Here all gates, waiting qubits and measurements fail with the same probability `p`, and
the input state is noiseless (`standardRates`).

Fowler (`1206.0800v2`) bounds the rate of every line by `14 p / 5` and obtains the threshold
`5 / 6776 ≈ 7.4 · 10⁻⁴` for minimum-weight matching. This bound of the rates holds for the circuit
of this file (`tvDist_repeatedLaw_le_of_minWeight`). The diagonal lines have much smaller rates than
the others. With the sum over all kinds of lines, **minimum-weight matching has a threshold of at
least `1.5 · 10⁻³`**. Weights that depend on the kind of the line give at least `1.66 · 10⁻³`.

## Main definitions

* `standardRates p`: the failure probabilities.
* `standardWeight`: the weights by the kinds of the lines.

## Main statements

* `tvDist_repeatedLaw_le_of_minWeight`: **the bound of Fowler**, for `p < 5 / 6776`.
* `tvDist_repeatedLaw_minWeight_le`, `tendsto_tvDist_repeatedLaw_minWeight`: **the threshold
  `3 / 2000` of minimum-weight matching**.
* `tvDist_repeatedLaw_minWeight_le_of_le_thousandth`: the bound for `p ≤ 10⁻³`, which decreases by
  the factor `33 / 40` with the distance.
* `tvDist_repeatedLaw_weighted_le`, `tendsto_tvDist_repeatedLaw_weighted`: **the threshold
  `1.66 · 10⁻³`** of weighted matching.
-/

open Finset Matrix ComposableFT

namespace FowlerCircuit

variable {b : CheckBasis} {m T : ℕ} {p : ℝ}

/-- All operations fail with probability `p`, and the input state is noiseless. -/
def standardRates (p : ℝ) : OpRates := ⟨p, p, p, 0, 0⟩

theorem isValid_standardRates (hp : 0 ≤ p) (hp1 : p ≤ 1) : (standardRates p).IsValid :=
  ⟨hp, hp, hp, le_rfl, le_rfl, hp1, hp1, by simpa [standardRates] using hp1, zero_le_one⟩

theorem isBounded_standardRates (hp : 0 ≤ p) {p₀ : ℝ} (h : p ≤ p₀) :
    (standardRates p).IsBounded p₀ p₀ p₀ p₀ 0 :=
  ⟨h, h, by simpa [standardRates] using h, hp.trans h, by simpa [standardRates] using h, le_rfl,
    by linarith⟩

/-! ### The bound of Fowler -/

/-- Every line has a rate of at most `14 p / 5`, up to the factor two at the open boundaries. -/
theorem lineVal_repeatedRates_le (hp : 0 ≤ p) (l : Sym2 (ℤ × ℤ × ℤ)) :
    lineVal b m (repeatedRates b p p p p 0) l ≤ lineVal b m (equalWeight (14 / 5 * p)) l := by
  obtain ⟨h1, h2⟩ := max_rates hp
  refine lineVal_mono (fun k s => ?_) l
  cases k <;> cases b <;> cases s <;> simp only [repeatedRates, equalWeight, h1, h2, reduceCtorEq,
    ite_false, ite_true, Bool.false_eq_true] <;> linarith

/-- **Fowler's bound for minimum-weight matching** (`1206.0800v2`). If all operations fail with
probability `p < 5/6776 ≈ 7.4 · 10⁻⁴`, the corrected logical operator is within
`5 (T + 2) d ρ ^ d / (1 - ρ)` of its noiseless value, with `d = m + 1` and `ρ = 22 √(14 p / 5)`. -/
theorem tvDist_repeatedLaw_le_of_minWeight (hp : 0 < p) (hp0 : p < 5 / 6776) (hm : 1 ≤ m)
    {dec : Decoder (repeatedProblem b m T ∅)}
    (hdec : IsMinWeightMatching (repeatedGraph b m T ∅) dec) :
    tvDist (repeatedLaw (standardRates p) ∅ dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * (22 * √(14 / 5 * p)) ^ (m + 1) / (1 - 22 * √(14 / 5 * p)) := by
  have he := isValid_standardRates hp.le (by linarith)
  exact (tvDist_repeatedLaw_le he hdec.1).trans
    (isPatchGraph_repeatedGraph.failProb_le_of_minWeight
      (fun _ _ _ => sub_mem_directions_of_repeatedGraph) (isLocalStochastic_repeatedNoise he)
      (by positivity) (by linarith)
      (fun l => (repeatedRate_le he (isBounded_standardRates hp.le le_rfl) hm l).trans
        (mul_le_mul_of_nonneg_left (lineVal_repeatedRates_le hp.le l)
          (boundaryFactor_two_nonneg l))) hdec)

/-! ### The sum over the kinds of lines -/

/-- Equal weights are admissible for `p ≤ 1.5 · 10⁻³`. -/
theorem isAdmissible_equalWeight : IsAdmissible
    (repeatedRates b (3 / 2000) (3 / 2000) (3 / 2000) (3 / 2000) 0) (equalWeight (9 / 200))
    (497 / 500) := by
  obtain ⟨a, a'⟩ := max_rates (p := 3 / 2000) (by norm_num)
  refine ⟨fun k s => ?_, fun k s => ?_, fun k s hk => ?_, by norm_num, by norm_num, fun k s => ?_,
    ?_, ?_⟩
  · unfold equalWeight; split_ifs <;> norm_num
  · unfold equalWeight; split_ifs <;> norm_num
  · norm_num [equalWeight, hk]
  · cases k <;> cases s <;> cases b <;>
      simp only [repeatedRates, equalWeight, a, a', reduceCtorEq, ite_false] <;> norm_num
  · cases b <;> simp only [bulkSum, repeatedRates, equalWeight, a, a', reduceCtorEq, ite_false] <;>
      norm_num
  · cases b <;> simp only [sideSum, repeatedRates, equalWeight, a, a', reduceCtorEq, ite_false] <;>
      norm_num

/-- Equal weights for `p ≤ 10⁻³`, with a smaller decay rate. -/
theorem isAdmissible_equalWeight_thousandth : IsAdmissible
    (repeatedRates b (1 / 1000) (1 / 1000) (1 / 1000) (1 / 1000) 0) (equalWeight (37 / 1000))
    (33 / 40) := by
  obtain ⟨a, a'⟩ := max_rates (p := 1 / 1000) (by norm_num)
  refine ⟨fun k s => ?_, fun k s => ?_, fun k s hk => ?_, by norm_num, by norm_num, fun k s => ?_,
    ?_, ?_⟩
  · unfold equalWeight; split_ifs <;> norm_num
  · unfold equalWeight; split_ifs <;> norm_num
  · norm_num [equalWeight, hk]
  · cases k <;> cases s <;> cases b <;>
      simp only [repeatedRates, equalWeight, a, a', reduceCtorEq, ite_false] <;> norm_num
  · cases b <;> simp only [bulkSum, repeatedRates, equalWeight, a, a', reduceCtorEq, ite_false] <;>
      norm_num
  · cases b <;> simp only [sideSum, repeatedRates, equalWeight, a, a', reduceCtorEq, ite_false] <;>
      norm_num

/-- A decoder of minimum weight is a weighted matching decoder for equal weights. -/
theorem isWeightedMatching_equalWeight {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {dec : Decoder (repeatedProblem b m T ∅)}
    (hdec : IsMinWeightMatching (repeatedGraph b m T ∅) dec) :
    IsWeightedMatching (equalWeight c) dec :=
  isPatchGraph_repeatedGraph.isMinCost_of_isMinWeightMatching
    (fun _ _ _ => sub_mem_directions_of_repeatedGraph) hc0 hc1 hdec

/-- **Minimum-weight matching for the circuit of `1009.3686`, Fig. 1.** If all operations fail with
probability `p ≤ 1.5 · 10⁻³`, the corrected logical operator is within
`(2500/3) (T + 2) (m + 1) (497/500) ^ (m + 1)` of its noiseless value. -/
theorem tvDist_repeatedLaw_minWeight_le (hp : 0 ≤ p) (hp0 : p ≤ 3 / 2000) (hm : 1 ≤ m)
    {dec : Decoder (repeatedProblem b m T ∅)}
    (hdec : IsMinWeightMatching (repeatedGraph b m T ∅) dec) :
    tvDist (repeatedLaw (standardRates p) ∅ dec) (pointDistOn (some 0)) ≤
      2500 / 3 * (T + 2) * (m + 1) * (497 / 500) ^ (m + 1) := by
  refine (tvDist_repeatedLaw_le_of_isAdmissible (isValid_standardRates hp (by linarith))
    (isBounded_standardRates hp hp0) hm isAdmissible_equalWeight (Or.inr rfl)
    (isWeightedMatching_equalWeight (by norm_num) (by norm_num) hdec)).trans_eq ?_
  norm_num
  ring

/-- **Minimum-weight matching for `p ≤ 10⁻³`**: the distance to the noiseless output decreases by
the factor `33 / 40` with the distance of the code. -/
theorem tvDist_repeatedLaw_minWeight_le_of_le_thousandth (hp : 0 ≤ p) (hp0 : p ≤ 1 / 1000)
    (hm : 1 ≤ m) {dec : Decoder (repeatedProblem b m T ∅)}
    (hdec : IsMinWeightMatching (repeatedGraph b m T ∅) dec) :
    tvDist (repeatedLaw (standardRates p) ∅ dec) (pointDistOn (some 0)) ≤
      200 / 7 * (T + 2) * (m + 1) * (33 / 40) ^ (m + 1) := by
  refine (tvDist_repeatedLaw_le_of_isAdmissible (isValid_standardRates hp (by linarith))
    (isBounded_standardRates hp hp0) hm isAdmissible_equalWeight_thousandth (Or.inr rfl)
    (isWeightedMatching_equalWeight (by norm_num) (by norm_num) hdec)).trans_eq ?_
  norm_num
  ring

/-- **Minimum-weight matching has a threshold of at least `1.5 · 10⁻³`** for the circuit of
`1009.3686`, Fig. 1. -/
theorem tendsto_tvDist_repeatedLaw_minWeight (hp : 0 ≤ p) (hp0 : p ≤ 3 / 2000)
    {dec : ∀ n, Decoder (repeatedProblem b (n + 1) (n + 1) ∅)}
    (hdec : ∀ n, IsMinWeightMatching (repeatedGraph b (n + 1) (n + 1) ∅) (dec n)) :
    Filter.Tendsto (fun n => tvDist (repeatedLaw (standardRates p) ∅ (dec n)) (pointDistOn
        (some 0)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 497 / 500) (by norm_num) (by norm_num))
  refine (tvDist_repeatedLaw_minWeight_le hp hp0 (Nat.succ_pos n) (hdec n)).trans_eq ?_
  norm_num
  ring

/-! ### Weighted matching -/

/-- The numbers `y` in the weights `-log y` of the lines, for a noiseless input state. -/
noncomputable def standardWeight (b : CheckBasis) : LineKind → Bool → ℝ
  | .h, _ => match b with | .Z => 7 / 100 | .X => 9 / 200
  | .v, _ => match b with | .Z => 9 / 200 | .X => 7 / 100
  | .s, side => if side then 13 / 200 else 3 / 50
  | .hs, side => match b with | .Z => 3 / 100 | .X => if side then 1 / 20 else 1 / 25
  | .vs, _ => match b with | .Z => 1 / 25 | .X => 3 / 100
  | .ds, _ => 3 / 100
  | .long, _ => 0

theorem isAdmissible_standardWeight : IsAdmissible (repeatedRates b (166 / 100000) (166 / 100000)
    (166 / 100000) (166 / 100000) 0) (standardWeight b) (499 / 500) := by
  obtain ⟨a, a'⟩ := max_rates (p := 166 / 100000) (by norm_num)
  refine ⟨fun k s => ?_, fun k s => ?_, fun k s hk => ?_, by norm_num, by norm_num, fun k s => ?_,
    ?_, ?_⟩
  · cases k <;> cases s <;> cases b <;> norm_num [standardWeight]
  · cases k <;> cases s <;> cases b <;> norm_num [standardWeight]
  · cases k <;> cases s <;> cases b <;> first | exact absurd rfl hk | norm_num [standardWeight]
  · cases k <;> cases s <;> cases b <;> simp only [repeatedRates, standardWeight, a, a'] <;>
      norm_num
  · cases b <;> simp only [bulkSum, repeatedRates, standardWeight, a, a'] <;> norm_num
  · cases b <;> simp only [sideSum, repeatedRates, standardWeight, a, a'] <;> norm_num

/-- **Weighted matching for the circuit of `1009.3686`, Fig. 1.** If all operations fail with
probability `p ≤ 1.66 · 10⁻³`, the corrected logical operator is within
`2500 (T + 2) (m + 1) (499/500) ^ (m + 1)` of its noiseless value. -/
theorem tvDist_repeatedLaw_weighted_le (hp : 0 ≤ p) (hp0 : p ≤ 166 / 100000) (hm : 1 ≤ m)
    {dec : Decoder (repeatedProblem b m T ∅)} (hdec : IsWeightedMatching (standardWeight b) dec) :
    tvDist (repeatedLaw (standardRates p) ∅ dec) (pointDistOn (some 0)) ≤
      2500 * (T + 2) * (m + 1) * (499 / 500) ^ (m + 1) := by
  refine (tvDist_repeatedLaw_le_of_isAdmissible (isValid_standardRates hp (by linarith))
    (isBounded_standardRates hp hp0) hm isAdmissible_standardWeight (Or.inr rfl) hdec).trans_eq ?_
  norm_num
  ring

/-- **Weighted matching has a threshold of at least `1.66 · 10⁻³`** for the circuit of `1009.3686`,
Fig. 1. -/
theorem tendsto_tvDist_repeatedLaw_weighted (hp : 0 ≤ p) (hp0 : p ≤ 166 / 100000)
    {dec : ∀ n, Decoder (repeatedProblem b (n + 1) (n + 1) ∅)}
    (hdec : ∀ n, IsWeightedMatching (standardWeight b) (dec n)) :
    Filter.Tendsto (fun n => tvDist (repeatedLaw (standardRates p) ∅ (dec n)) (pointDistOn
        (some 0)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 499 / 500) (by norm_num) (by norm_num))
  refine (tvDist_repeatedLaw_weighted_le hp hp0 (Nat.succ_pos n) (hdec n)).trans_eq ?_
  norm_num
  ring

end FowlerCircuit
