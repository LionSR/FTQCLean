/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.WeightedSurface
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A threshold above one in a thousand for the surface code

Fowler (`1206.0800`) proves a threshold of `7.4 · 10⁻⁴` for the surface code with circuit noise. The
proof gives every line of the matching graph the largest rate and counts at most eleven ways to
continue a path. This file improves the threshold beyond `10⁻³` with the same circuits and the same
noise: every operation, idle steps included, fails with probability `p` and is then followed by one
of its Pauli errors, all equally likely (`PlanarFaults.lean`). The improvement comes from the sum
over the paths. The diagonal lines have much smaller rates than the others, and a sum that gives
every line its own weight replaces the factor eleven.

All results hold for both types of errors: they bound the probability that the logical `Z` readout
or the logical `X` readout is wrong, for a code with `m + 1` rows and `C` columns of `Z`-checks and
`T` rounds of syndrome extraction.

* For the circuit of `1009.3686`, Fig. 1, with four `CNOT` layers and one measurement step in a
  round, **minimum-weight matching has a threshold of at least `3 / 2000 = 1.5 · 10⁻³`**.
* For the circuit drawn in `1206.0800`, Fig. 2, which has in addition a preparation step and two
  steps with Hadamard gates in every round, matching with the weights `standardWeight` and
  `standardWeightX` **has a threshold of at least `1.03 · 10⁻³`**.

The proof checks one inequality between rational numbers for every circuit and type of errors. It
uses no enumeration of error chains.

## Main definitions

* `PlanarCode.standardWeight`, `PlanarCode.standardWeightX`: the numbers `y` in the weights
  `- log y` of the lines for the circuit of `1206.0800`, close to the best choice at the threshold.

## Main results

* `PlanarCode.prob_fails_or_failsX_le`: the bound for any admissible weights.
* `PlanarCode.prob_nondemolition_le`, `PlanarCode.tendsto_prob_nondemolition`: **the threshold
  `3 / 2000` of minimum-weight matching** for the circuit of `1009.3686`.
* `PlanarCode.prob_nondemolition_le_of_le_thousandth`: the bound for `p ≤ 10⁻³`, where the failure
  probability decreases by the factor `33 / 40` with every row and column.
* `PlanarCode.prob_standard_le`, `PlanarCode.tendsto_prob_standard`: **the threshold
  `1.03 · 10⁻³`** for the circuit of `1206.0800`.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ}

/-! ### The two logical readouts together -/

section Combined

variable (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)
variable {p p₀ G : ℝ} {y yX : LineKind → Bool → ℝ}

open Classical in
/-- **The probability that one of the two logical readouts is wrong**, if the errors of both types
are corrected by matchings of least weight for admissible weights. -/
theorem prob_fails_or_failsX_le (hm : 1 ≤ m) (hC : 1 ≤ C) (hW : IsAdmissible (zRate cyc) y p₀ G)
    (hWX : IsAdmissible (xRate cyc) yX p₀ G) (hp0 : 0 ≤ p) (hp : p ≤ p₀) (hp1 : p ≤ 1)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost y) dec)
    {decX : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdecX : Fowler.IsLeastWeightMatching endsX vtxX (lineCost yX) decX) :
    ∑ Φ with Fails O cyc dec Φ ∨ FailsX O cyc decX Φ, noise cyc p Φ ≤
      32 / (1 - G) * (T + 1) * ((m + 1) * G ^ (C + 1) + (C + 1) * G ^ (m + 1)) := by
  have h1 := prob_fails_weighted_le O cyc hm hW hp0 hp hdec
  have h2 := prob_failsX_weighted_le O cyc hC hWX hp0 hp hdecX
  refine (prob_fails_or_failsX_le_add O cyc hp0 hp1 dec decX).trans ((add_le_add h1 h2).trans ?_)
  exact le_of_eq (by ring)

end Combined

/-- A bound of the form of `prob_fails_or_failsX_le` tends to zero with the size of the code. -/
theorem tendsto_bound {G : ℝ} (hG0 : 0 ≤ G) (hG1 : G < 1) (K : ℝ) :
    Filter.Tendsto (fun n : ℕ => K * ((n + 1 : ℕ) + 1) * (((n + 1 : ℕ) + 1) * G ^ (n + 1 + 1) +
      ((n + 1 : ℕ) + 1) * G ^ (n + 1 + 1))) Filter.atTop (nhds 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (abs_lt.2 ⟨by linarith, hG1⟩ : |G| < 1)).comp (Filter.tendsto_add_atTop_nat 2)
  have h2 := h.const_mul (2 * K)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-! ### Minimum-weight matching for the circuit of `1009.3686` -/

/-- Equal weights are admissible for the errors detected by the `Z`-checks up to `p₀ = 3 / 2000`. -/
theorem isAdmissible_zRate_nondemolition :
    IsAdmissible (zRate .nondemolition) (fun _ _ => 9 / 200) (3 / 2000) (497 / 500) := by
  constructor
  · intro k x; norm_num
  · intro k x; norm_num
  · intro k x
    cases k <;> cases x <;> norm_num [pathCost, zRate, Cycle.nondemolition]
  · norm_num
  · norm_num [bulkSum, pathCost, zRate, Cycle.nondemolition]
  · norm_num [edgeSum, pathCost, zRate, Cycle.nondemolition]

/-- Equal weights are admissible for the errors detected by the `X`-checks up to `p₀ = 3 / 2000`. -/
theorem isAdmissible_xRate_nondemolition :
    IsAdmissible (xRate .nondemolition) (fun _ _ => 9 / 200) (3 / 2000) (497 / 500) := by
  constructor
  · intro k x; norm_num
  · intro k x; norm_num
  · intro k x
    cases k <;> cases x <;> norm_num [pathCost, xRate, Cycle.nondemolition]
  · norm_num
  · norm_num [bulkSum, pathCost, xRate, Cycle.nondemolition]
  · norm_num [edgeSum, pathCost, xRate, Cycle.nondemolition]

theorem isAdmissible_zRate_nondemolition_thousandth :
    IsAdmissible (zRate .nondemolition) (fun _ _ => 37 / 1000) (1 / 1000) (33 / 40) := by
  constructor
  · intro k x; norm_num
  · intro k x; norm_num
  · intro k x
    cases k <;> cases x <;> norm_num [pathCost, zRate, Cycle.nondemolition]
  · norm_num
  · norm_num [bulkSum, pathCost, zRate, Cycle.nondemolition]
  · norm_num [edgeSum, pathCost, zRate, Cycle.nondemolition]

theorem isAdmissible_xRate_nondemolition_thousandth :
    IsAdmissible (xRate .nondemolition) (fun _ _ => 37 / 1000) (1 / 1000) (33 / 40) := by
  constructor
  · intro k x; norm_num
  · intro k x; norm_num
  · intro k x
    cases k <;> cases x <;> norm_num [pathCost, xRate, Cycle.nondemolition]
  · norm_num
  · norm_num [bulkSum, pathCost, xRate, Cycle.nondemolition]
  · norm_num [edgeSum, pathCost, xRate, Cycle.nondemolition]

/-- Minimum-weight matching is least-weight matching for the weights `- log c`. -/
theorem isLeastWeightMatching_lineCost {D : Type*} {E : Line m C T → Vertex m C T × Vertex m C T}
    {vt : D → Vertex m C T} {dec : (D → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching E vt dec) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Fowler.IsLeastWeightMatching E vt (lineCost fun _ _ => c) dec :=
  hdec.isLeastWeightMatching (neg_nonneg.2 (Real.log_nonpos hc0 hc1))

open Classical in
/-- **Surface code with the circuit of `1009.3686` and minimum-weight matching, `p ≤ 3 / 2000`.**
Every operation of the circuit fails with probability `p`. Then the probability that the logical `Z`
readout or the logical `X` readout is wrong after the correction decreases exponentially with the
number of rows and columns of the code. -/
theorem prob_nondemolition_le
    (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T)
    (hm : 1 ≤ m) (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 2000)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching ends vtx dec)
    {decX : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdecX : Fowler.IsMinWeightMatching endsX vtxX decX) :
    ∑ Φ with Fails O .nondemolition dec Φ ∨ FailsX O .nondemolition decX Φ,
        noise .nondemolition p Φ ≤
      16000 / 3 * (T + 1) *
        ((m + 1) * (497 / 500) ^ (C + 1) + (C + 1) * (497 / 500) ^ (m + 1)) := by
  have h := prob_fails_or_failsX_le O .nondemolition hm hC isAdmissible_zRate_nondemolition
    isAdmissible_xRate_nondemolition hp0 hp (by linarith)
    (isLeastWeightMatching_lineCost hdec (by norm_num) (by norm_num))
    (isLeastWeightMatching_lineCost hdecX (by norm_num) (by norm_num))
  refine h.trans_eq ?_
  norm_num

open Classical in
/-- **Below `p = 10⁻³` the failure probability decreases by the factor `33 / 40`** with every row
and column of the code, for the circuit of `1009.3686` and minimum-weight matching. -/
theorem prob_nondemolition_le_of_le_thousandth
    (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T)
    (hm : 1 ≤ m) (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 1000)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching ends vtx dec)
    {decX : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdecX : Fowler.IsMinWeightMatching endsX vtxX decX) :
    ∑ Φ with Fails O .nondemolition dec Φ ∨ FailsX O .nondemolition decX Φ,
        noise .nondemolition p Φ ≤
      1280 / 7 * (T + 1) * ((m + 1) * (33 / 40) ^ (C + 1) + (C + 1) * (33 / 40) ^ (m + 1)) := by
  have h := prob_fails_or_failsX_le O .nondemolition hm hC
    isAdmissible_zRate_nondemolition_thousandth isAdmissible_xRate_nondemolition_thousandth hp0 hp
    (by linarith) (isLeastWeightMatching_lineCost hdec (by norm_num) (by norm_num))
    (isLeastWeightMatching_lineCost hdecX (by norm_num) (by norm_num))
  refine h.trans_eq ?_
  norm_num

open Classical in
/-- **Minimum-weight matching has a threshold of at least `3 / 2000` for the circuit of
`1009.3686`**: for `p ≤ 3 / 2000` the probability that one of the two logical readouts is wrong
tends to zero with the size of the code. The codes have `n + 2` rows of `Z`-checks and `n + 2`
columns of `X`-checks, and there are `n + 1` rounds of syndrome extraction. -/
theorem tendsto_prob_nondemolition {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 2000)
    (O : ∀ n, ParallelSched.Serialization (Data (n + 1) (n + 1)) (XCheck (n + 1) (n + 1))
      (ZCheck (n + 1) (n + 1)) (n + 1))
    (dec : ∀ n, (Fin (n + 1 + 1) × ZCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdec : ∀ n, Fowler.IsMinWeightMatching ends vtx (dec n))
    (decX : ∀ n, (Fin (n + 1 + 1) × XCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdecX : ∀ n, Fowler.IsMinWeightMatching endsX vtxX (decX n)) :
    Filter.Tendsto (fun n => ∑ Φ with Fails (O n) .nondemolition (dec n) Φ ∨
      FailsX (O n) .nondemolition (decX n) Φ, noise .nondemolition p Φ)
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun n => sum_nonneg fun Φ _ =>
      (isLocalStochastic_noise .nondemolition hp0 (by linarith)).nonneg Φ)
    (fun n => prob_nondemolition_le (O n) (Nat.succ_pos n) (Nat.succ_pos n) hp0 hp (hdec n)
      (hdecX n))
    (tendsto_bound (by norm_num) (by norm_num) _)

/-! ### Weighted matching for the circuit of `1206.0800` -/

/-- The numbers `y` in the weights `- log y` of the lines of the matching graph of the `Z`-checks,
for the circuit of `1206.0800`, Fig. 2: close to `√q` for the rate `q` of the line at the
threshold. -/
noncomputable def standardWeight : LineKind → Bool → ℝ
  | .h, _ => 7 / 100
  | .v, _ => 3 / 50
  | .s, false => 13 / 200
  | .s, true => 7 / 100
  | .hs, _ => 1 / 40
  | .vs, _ => 7 / 200
  | .ds, _ => 1 / 40

/-- The numbers `y` in the weights `- log y` of the lines of the matching graph of the `X`-checks,
for the circuit of `1206.0800`, Fig. 2. -/
noncomputable def standardWeightX : LineKind → Bool → ℝ
  | .h, _ => 3 / 50
  | .v, _ => 7 / 100
  | .s, false => 13 / 200
  | .s, true => 7 / 100
  | .hs, false => 7 / 200
  | .hs, true => 1 / 25
  | .vs, _ => 1 / 40
  | .ds, _ => 1 / 40

theorem isAdmissible_zRate_standard :
    IsAdmissible (zRate .standard) standardWeight (103 / 100000) (997 / 1000) := by
  constructor
  · intro k x
    cases k <;> cases x <;> norm_num [standardWeight]
  · intro k x
    cases k <;> cases x <;> norm_num [standardWeight]
  · intro k x
    cases k <;> cases x <;> norm_num [pathCost, zRate, Cycle.standard, standardWeight]
  · norm_num
  · norm_num [bulkSum, pathCost, zRate, Cycle.standard, standardWeight]
  · norm_num [edgeSum, pathCost, zRate, Cycle.standard, standardWeight]

theorem isAdmissible_xRate_standard :
    IsAdmissible (xRate .standard) standardWeightX (103 / 100000) (997 / 1000) := by
  constructor
  · intro k x
    cases k <;> cases x <;> norm_num [standardWeightX]
  · intro k x
    cases k <;> cases x <;> norm_num [standardWeightX]
  · intro k x
    cases k <;> cases x <;> norm_num [pathCost, xRate, Cycle.standard, standardWeightX]
  · norm_num
  · norm_num [bulkSum, pathCost, xRate, Cycle.standard, standardWeightX]
  · norm_num [edgeSum, pathCost, xRate, Cycle.standard, standardWeightX]

open Classical in
/-- **Surface code with the circuit of `1206.0800`, Fig. 2, and weighted matching,
`p ≤ 1.03 · 10⁻³`.** Every operation of the circuit fails with probability `p`, the preparation of
the ancillas and the steps with Hadamard gates included. Then the probability that the logical `Z`
readout or the logical `X` readout is wrong after the correction decreases exponentially with the
number of rows and columns of the code. -/
theorem prob_standard_le
    (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T)
    (hm : 1 ≤ m) (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 103 / 100000)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost standardWeight) dec)
    {decX : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdecX : Fowler.IsLeastWeightMatching endsX vtxX (lineCost standardWeightX) decX) :
    ∑ Φ with Fails O .standard dec Φ ∨ FailsX O .standard decX Φ, noise .standard p Φ ≤
      32000 / 3 * (T + 1) *
        ((m + 1) * (997 / 1000) ^ (C + 1) + (C + 1) * (997 / 1000) ^ (m + 1)) := by
  have h := prob_fails_or_failsX_le O .standard hm hC isAdmissible_zRate_standard
    isAdmissible_xRate_standard hp0 hp (by linarith) hdec hdecX
  refine h.trans_eq ?_
  norm_num

open Classical in
/-- **Weighted matching has a threshold of at least `1.03 · 10⁻³` for the circuit of
`1206.0800`**: for `p ≤ 1.03 · 10⁻³` the probability that one of the two logical readouts is wrong
tends to zero with the size of the code. -/
theorem tendsto_prob_standard {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 103 / 100000)
    (O : ∀ n, ParallelSched.Serialization (Data (n + 1) (n + 1)) (XCheck (n + 1) (n + 1))
      (ZCheck (n + 1) (n + 1)) (n + 1))
    (dec : ∀ n, (Fin (n + 1 + 1) × ZCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdec : ∀ n, Fowler.IsLeastWeightMatching ends vtx (lineCost standardWeight) (dec n))
    (decX : ∀ n, (Fin (n + 1 + 1) × XCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdecX : ∀ n, Fowler.IsLeastWeightMatching endsX vtxX (lineCost standardWeightX) (decX n)) :
    Filter.Tendsto (fun n => ∑ Φ with Fails (O n) .standard (dec n) Φ ∨
      FailsX (O n) .standard (decX n) Φ, noise .standard p Φ)
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun n => sum_nonneg fun Φ _ =>
      (isLocalStochastic_noise .standard hp0 (by linarith)).nonneg Φ)
    (fun n => prob_standard_le (O n) (Nat.succ_pos n) (Nat.succ_pos n) hp0 hp (hdec n) (hdecX n))
    (tendsto_bound (by norm_num) (by norm_num) _)

end PlanarCode
