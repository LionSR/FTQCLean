/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.FunctionOn
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoisePairs

/-!
# One level of the recursion for the weights of boxes with a random part

The weights of boxes (`SignedNoise.Declared.weight`) depend on a random field when the noise has a
random part (`docs/research/baths/quantum_dephasing_bath.md`, route B, "the probabilistic part"). A
box is declared if a cause of its scale is near (`HC`), or if its computed weight
`comp = ∑_{T has a non-adjacent pair} 2 ^ #T ∏_{c ∈ T} w c` exceeds `θ`; its weight is then `1`,
and `comp` otherwise. This file proves one level of the recursion for the means:

* `LocalDecoder.Sweep.parentWeight_le`: **pointwise,
  `W ≤ 1[HC] + C · ∑_{c ≠ c' not adjacent} w c w c'`** with `C = max (4 e^{4(1+Δ)} / θ) 1`, if the
  children have weights in `[0, 1]` and at most `Δ` adjacent siblings each. It uses
  `SignedNoise.Declared.sum_nonAdj_le` when the total weight of the children is at most
  `2 (1 + Δ)`, and `SignedNoise.Declared.sq_sum_le` when it is larger.
* `LocalDecoder.Sweep.integral_parentWeight_le`: **the mean of the parent weight is at most
  `P(HC) + C ∑_{c ≠ c' not adjacent} E w c · E w c'`**, if non-adjacent children depend on disjoint
  sets of independent variables.
-/

open Finset MeasureTheory SignedNoise SignedNoise.Declared

namespace LocalDecoder.Sweep

variable {β : Type*} [DecidableEq β] {adj : β → β → Prop} [DecidableRel adj]

/-- The computed weight of a box from the weights of its children. -/
noncomputable def compWeight (adj : β → β → Prop) [DecidableRel adj] (B : Finset β)
    (w : β → ℝ) : ℝ :=
  ∑ T ∈ B.powerset with NonAdjPair adj T, 2 ^ #T * ∏ c ∈ T, w c

/-- The weight of a box: `1` if it is declared by a cause or by a large computed weight. -/
noncomputable def parentWeight (adj : β → β → Prop) [DecidableRel adj] (θ : ℝ) (B : Finset β)
    (hc : Prop) [Decidable hc] (w : β → ℝ) : ℝ :=
  if hc ∨ θ < compWeight adj B w then 1 else compWeight adj B w

/-- The constant of the recursion. -/
noncomputable def stepConst (θ : ℝ) (Δ : ℕ) : ℝ := max (4 * Real.exp (4 * (1 + Δ)) / θ) 1

/-- **The weight of a box, pointwise.** -/
theorem parentWeight_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (B : Finset β) {w : β → ℝ}
    (hw0 : ∀ c ∈ B, 0 ≤ w c) (hw1 : ∀ c ∈ B, w c ≤ 1) {Δ : ℕ}
    (hΔ : ∀ c ∈ B, #(B.filter fun c' => c ≠ c' ∧ adj c c') ≤ Δ) (hc : Prop) [Decidable hc] :
    parentWeight adj θ B hc w ≤ (if hc then 1 else 0) + stepConst θ Δ * pairSum adj B w := by
  have hX0 : 0 ≤ pairSum adj B w := sum_nonneg fun c hc => sum_nonneg fun c' hc' =>
    mul_nonneg (hw0 c hc) (hw0 c' (mem_filter.1 hc').1)
  have hC1 : 1 ≤ stepConst θ Δ := le_max_right _ _
  have hcomp0 : 0 ≤ compWeight adj B w := sum_nonneg fun T hT =>
    mul_nonneg (by positivity) (prod_nonneg fun c hc' =>
      hw0 c (mem_powerset.1 (mem_filter.1 hT).1 hc'))
  -- the main estimate: `min 1 (comp / θ) ≤ C X`
  have hmain : min 1 (compWeight adj B w / θ) ≤ stepConst θ Δ * pairSum adj B w := by
    by_cases hS : ∑ c ∈ B, w c ≤ 2 * (1 + Δ)
    · have h1 := sum_nonAdj_le (adj := adj) B hw0
      have h2 : Real.exp (2 * ∑ c ∈ B, w c) ≤ Real.exp (4 * (1 + Δ)) :=
        Real.exp_le_exp.2 (by linarith)
      have h3 : compWeight adj B w ≤ 4 * Real.exp (4 * (1 + Δ)) * pairSum adj B w :=
        h1.trans (mul_le_mul_of_nonneg_right (by linarith) hX0)
      calc min 1 (compWeight adj B w / θ) ≤ compWeight adj B w / θ := min_le_right _ _
        _ ≤ 4 * Real.exp (4 * (1 + Δ)) * pairSum adj B w / θ :=
            div_le_div_of_nonneg_right h3 hθ0.le
        _ = 4 * Real.exp (4 * (1 + Δ)) / θ * pairSum adj B w := by ring
        _ ≤ stepConst θ Δ * pairSum adj B w :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
    · replace hS := lt_of_not_ge hS
      have h1 := sq_sum_le (adj := adj) B hw0 hw1 hΔ
      have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
      have h2 : 1 ≤ pairSum adj B w := by nlinarith
      calc min 1 (compWeight adj B w / θ) ≤ 1 := min_le_left _ _
        _ ≤ pairSum adj B w := h2
        _ ≤ stepConst θ Δ * pairSum adj B w := le_mul_of_one_le_left hX0 hC1
  have hCX : 0 ≤ stepConst θ Δ * pairSum adj B w := mul_nonneg (by linarith) hX0
  unfold parentWeight
  by_cases hh : hc
  · simp only [hh, true_or, ↓reduceIte]
    linarith
  · simp only [hh, false_or, ↓reduceIte, zero_add]
    by_cases hθc : θ < compWeight adj B w
    · simp only [hθc, ↓reduceIte]
      have : min 1 (compWeight adj B w / θ) = 1 := min_eq_left ((one_le_div hθ0).2 hθc.le)
      linarith
    · simp only [hθc, ↓reduceIte]
      have h4 : min 1 (compWeight adj B w / θ) = compWeight adj B w / θ :=
        min_eq_right ((div_le_one hθ0).2 (not_lt.1 hθc))
      calc compWeight adj B w ≤ compWeight adj B w / θ := le_div_self hcomp0 hθ0 hθ1
        _ ≤ _ := h4 ▸ hmain

section Mean

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- **One level of the recursion for the means.** The children `c ∈ B` have random weights
`w c x ∈ [0, 1]`, measurable, depending on the variables in `S c`; non-adjacent children depend on
disjoint sets of variables. The parent is declared on the measurable event `HC` or if its computed
weight exceeds `θ`. Then the mean of the parent weight is at most
`P(HC) + C ∑_{c ≠ c' not adjacent} E w c · E w c'`. -/
theorem integral_parentWeight_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (B : Finset β)
    {w : β → (ι → ℝ) → ℝ} (hw0 : ∀ c ∈ B, ∀ x, 0 ≤ w c x) (hw1 : ∀ c ∈ B, ∀ x, w c x ≤ 1)
    (hwm : ∀ c ∈ B, Measurable (w c)) {S : β → Set ι} (hwS : ∀ c ∈ B, FunOn (S c) (w c))
    (hS : ∀ c ∈ B, ∀ c' ∈ B, c ≠ c' → ¬ adj c c' → Disjoint (S c) (S c')) {Δ : ℕ}
    (hΔ : ∀ c ∈ B, #(B.filter fun c' => c ≠ c' ∧ adj c c') ≤ Δ) {HC : Set (ι → ℝ)}
    (hHC : MeasurableSet HC) [DecidablePred (· ∈ HC)] :
    ∫ x, parentWeight adj θ B (x ∈ HC) (fun c => w c x) ∂(Measure.pi ν) ≤
      (Measure.pi ν).real HC + stepConst θ Δ * ∑ c ∈ B, ∑ c' ∈ B with c ≠ c' ∧ ¬ adj c c',
        (∫ x, w c x ∂(Measure.pi ν)) * ∫ x, w c' x ∂(Measure.pi ν) := by
  set μ := Measure.pi ν
  have hint : ∀ c ∈ B, Integrable (w c) μ := fun c hc =>
    Integrable.of_bound (hwm c hc).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hw0 c hc x)]; exact hw1 c hc x)
  have hint2 : ∀ c ∈ B, ∀ c' ∈ B, Integrable (fun x => w c x * w c' x) μ := fun c hc c' hc' =>
    Integrable.of_bound ((hwm c hc).mul (hwm c' hc')).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hw0 c hc x) (hw0 c' hc' x))]
        nlinarith [hw0 c hc x, hw1 c hc x, hw0 c' hc' x, hw1 c' hc' x])
  have hX : Integrable (fun x => pairSum adj B fun c => w c x) μ :=
    integrable_finsetSum _ fun c hc => integrable_finsetSum _ fun c' hc' =>
      hint2 c hc c' (mem_filter.1 hc').1
  have hind : Integrable (fun x => if x ∈ HC then (1 : ℝ) else 0) μ :=
    (integrable_const (1 : ℝ)).indicator hHC |>.congr (Filter.Eventually.of_forall fun x => by
      by_cases h : x ∈ HC <;> simp [h, Set.indicator])
  have hle : ∀ x, parentWeight adj θ B (x ∈ HC) (fun c => w c x) ≤
      (if x ∈ HC then 1 else 0) + stepConst θ Δ * pairSum adj B fun c => w c x :=
    fun x => parentWeight_le hθ0 hθ1 B (fun c hc => hw0 c hc x) (fun c hc => hw1 c hc x) hΔ _
  have hnn : ∀ x, 0 ≤ parentWeight adj θ B (x ∈ HC) (fun c => w c x) := fun x => by
    unfold parentWeight
    split_ifs
    · exact zero_le_one
    · exact sum_nonneg fun T hT => mul_nonneg (by positivity) (prod_nonneg fun c hc' =>
        hw0 c (mem_powerset.1 (mem_filter.1 hT).1 hc') x)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
    (hind.add (hX.const_mul _)) (Filter.Eventually.of_forall hle)).trans (le_of_eq ?_)
  rw [integral_add' hind (hX.const_mul _)]
  rw [integral_const_mul]
  congr 1
  · have : (fun x => if x ∈ HC then (1 : ℝ) else 0) = HC.indicator 1 := by
      funext x; by_cases h : x ∈ HC <;> simp [h, Set.indicator]
    rw [this, integral_indicator_one hHC]
  · congr 1
    unfold pairSum
    rw [integral_finsetSum _ fun c hc => integrable_finsetSum _ fun c' hc' =>
      hint2 c hc c' (mem_filter.1 hc').1]
    refine sum_congr rfl fun c hc => ?_
    rw [integral_finsetSum _ fun c' hc' => hint2 c hc c' (mem_filter.1 hc').1]
    refine sum_congr rfl fun c' hc' => ?_
    obtain ⟨hc'B, hne, hadj⟩ := mem_filter.1 hc'
    exact integral_mul_of_funOn (hS c hc c' hc'B hne hadj) (hwS c hc) (hwS c' hc'B) (hwm c hc)
      (hwm c' hc'B)

end Mean

end LocalDecoder.Sweep
