/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DeclaredStep
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoiseDeclared

/-!
# The recursion for the weights of boxes with a random part, over all levels

A random field `x` (independent coordinates, law `Measure.pi ν`) declares boxes through *causes*
`HC k b`, and a box is also declared if its computed weight exceeds `θ`
(`docs/research/baths/quantum_dephasing_bath.md`, route B, "the probabilistic part"). This file
defines the weights of all levels for a fixed field and bounds their means.

* `LocalDecoder.Sweep.fieldWeight`, `fieldDeclared`: the weights and the declared boxes for the
  field `x`. `fieldWeight_eq_weight`: they are `SignedNoise.Declared.weight` for `fieldDeclared x`,
  so `SignedNoise.Declared.expands_bad` applies to them.
* `fieldWeight_mem`, `measurable_fieldWeight`, `funOn_fieldWeight`: the weights lie in `[0, 1]`,
  are measurable, and depend only on the variables of their box, when the causes do.
* `integral_fieldWeight_succ_le`: **`E w_{k+1}(b) ≤ P(HC_{k+1}(b)) + C n² a²`** if the children
  have means `≤ a`.
* `recursion_step`, `integral_fieldWeight_le`: **the recursion closes**: if
  `4 K P(HC_k(b)) ≤ exp(-c ρ^k)` for `k ≥ 1` with `K = C n²` and `ρ ≤ 2`, and the start is small,
  then `2 K E w_k(b) ≤ exp(-c ρ^k)` at every level.
-/

open Finset MeasureTheory SignedNoise SignedNoise.Declared

namespace LocalDecoder.Sweep

/-- **One step of the doubling recursion.** If `2 K a ≤ exp(-c ρ^k)`, `a' ≤ p + K a²`,
`4 K p ≤ exp(-c ρ^{k+1})` and `0 ≤ ρ ≤ 2`, then `2 K a' ≤ exp(-c ρ^{k+1})`. -/
theorem recursion_step {K a a' p c ρ : ℝ} {k : ℕ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2) (hak : 2 * K * a ≤ Real.exp (-c * ρ ^ k))
    (hrec : a' ≤ p + K * a ^ 2) (hp : 4 * K * p ≤ Real.exp (-c * ρ ^ (k + 1))) :
    2 * K * a' ≤ Real.exp (-c * ρ ^ (k + 1)) := by
  have h0 : 0 ≤ 2 * K * a := by positivity
  have hsq : (2 * K * a) ^ 2 ≤ Real.exp (-c * ρ ^ (k + 1)) := by
    calc (2 * K * a) ^ 2 ≤ Real.exp (-c * ρ ^ k) ^ 2 := pow_le_pow_left₀ h0 hak 2
      _ = Real.exp (-(2 * c * ρ ^ k)) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-c * ρ ^ (k + 1)) := by
        refine Real.exp_le_exp.2 ?_
        have : c * ρ ^ (k + 1) ≤ 2 * c * ρ ^ k := by
          rw [pow_succ]
          have := mul_le_mul_of_nonneg_left hρ (mul_nonneg hc (pow_nonneg hρ0 k))
          linarith
        linarith
  calc 2 * K * a' ≤ 2 * K * (p + K * a ^ 2) := mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = (4 * K * p) / 2 + (2 * K * a) ^ 2 / 2 := by ring
    _ ≤ Real.exp (-c * ρ ^ (k + 1)) / 2 + Real.exp (-c * ρ ^ (k + 1)) / 2 := by gcongr
    _ = Real.exp (-c * ρ ^ (k + 1)) := by ring

variable {β : Type*} [DecidableEq β] (kids : β → Finset β) (adj : ℕ → β → β → Prop)
  [∀ k, DecidableRel (adj k)] {ι : Type*} (HC : ℕ → β → Set (ι → ℝ)) (θ c₀ : ℝ)

open scoped Classical in
/-- **The weights for the field `x`**: at level `0`, `1` on a cause and `c₀` otherwise; at level
`k + 1`, `parentWeight`: `1` on a cause or if the computed weight exceeds `θ`, and the computed
weight otherwise. -/
noncomputable def fieldWeight (x : ι → ℝ) : ℕ → β → ℝ
  | 0, b => if x ∈ HC 0 b then 1 else c₀
  | k + 1, b => parentWeight (adj k) θ (kids b) (x ∈ HC (k + 1) b) (fieldWeight x k)

/-- **The declared boxes for the field `x`**: a cause, or (above level `0`) a computed weight
larger than `θ`. -/
def fieldDeclared (x : ι → ℝ) : ℕ → β → Prop
  | 0, b => x ∈ HC 0 b
  | k + 1, b => x ∈ HC (k + 1) b ∨
      θ < compWeight (adj k) (kids b) (fieldWeight kids adj HC θ c₀ x k)

variable {kids adj HC θ c₀}

/-- The weights for the field `x` are the weights `SignedNoise.Declared.weight` of the declared
boxes `fieldDeclared x`, with `c₀ = (1 + q) ^ n₀ - 1`. -/
theorem fieldWeight_eq_weight (x : ι → ℝ) (q : ℝ) (n₀ : ℕ) [∀ k b, Decidable
    (fieldDeclared kids adj HC θ ((1 + q) ^ n₀ - 1) x k b)] : ∀ k b,
    fieldWeight kids adj HC θ ((1 + q) ^ n₀ - 1) x k b =
      weight kids adj (fieldDeclared kids adj HC θ ((1 + q) ^ n₀ - 1) x) q n₀ k b
  | 0, b => by
    simp only [fieldWeight, weight, fieldDeclared]
    congr 1
  | k + 1, b => by
    have ih : fieldWeight kids adj HC θ ((1 + q) ^ n₀ - 1) x k =
        weight kids adj (fieldDeclared kids adj HC θ ((1 + q) ^ n₀ - 1) x) q n₀ k :=
      funext fun c => fieldWeight_eq_weight x q n₀ k c
    simp only [fieldWeight, weight, parentWeight]
    unfold compWeight
    rw [← ih]
    by_cases h : fieldDeclared kids adj HC θ ((1 + q) ^ n₀ - 1) x (k + 1) b
    · have h' : x ∈ HC (k + 1) b ∨ θ < ∑ T ∈ (kids b).powerset with NonAdjPair (adj k) T,
          2 ^ #T * ∏ c ∈ T, fieldWeight kids adj HC θ ((1 + q) ^ n₀ - 1) x k c := by
        simpa only [fieldDeclared, compWeight] using h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ (x ∈ HC (k + 1) b ∨ θ < ∑ T ∈ (kids b).powerset with NonAdjPair (adj k) T,
          2 ^ #T * ∏ c ∈ T, fieldWeight kids adj HC θ ((1 + q) ^ n₀ - 1) x k c) := by
        simpa only [fieldDeclared, compWeight] using h
      simp only [h, h', ↓reduceIte]

/-- The weights lie in `[0, 1]`. -/
theorem fieldWeight_mem (hθ : θ ≤ 1) (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) (x : ι → ℝ) :
    ∀ k b, fieldWeight kids adj HC θ c₀ x k b ∈ Set.Icc (0 : ℝ) 1
  | 0, b => by
    simp only [fieldWeight]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hc₀
  | k + 1, b => by
    have ih := fieldWeight_mem hθ hc₀ x k
    simp only [fieldWeight, parentWeight]
    split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨sum_nonneg fun T hT => mul_nonneg (by positivity) (prod_nonneg fun c _ =>
        (ih c).1), ?_⟩
      rw [not_or, not_lt] at h
      exact h.2.trans hθ

/-- The weights are measurable functions of the field. -/
theorem measurable_fieldWeight (hHC : ∀ k b, MeasurableSet (HC k b)) :
    ∀ k b, Measurable fun x => fieldWeight kids adj HC θ c₀ x k b
  | 0, b => by
    classical
    simp only [fieldWeight]
    exact Measurable.ite (hHC 0 b) measurable_const measurable_const
  | k + 1, b => by
    classical
    have ih := measurable_fieldWeight hHC k
    have hcomp : Measurable fun x =>
        compWeight (adj k) (kids b) (fieldWeight kids adj HC θ c₀ x k) :=
      Finset.measurable_sum _ fun T _ => (Finset.measurable_prod _ fun c _ => ih c).const_mul _
    simp only [fieldWeight, parentWeight]
    exact Measurable.ite ((hHC (k + 1) b).union (measurableSet_lt measurable_const hcomp))
      measurable_const hcomp

/-- **Locality of the weights**: if the causes of a box depend only on the variables in `S k b`,
and the sets of the children lie in the set of the parent, then the weight of a box depends only
on the variables in its set. -/
theorem funOn_fieldWeight {S : ℕ → β → Set ι}
    (hS : ∀ k b x y, (∀ i ∈ S k b, x i = y i) → (x ∈ HC k b ↔ y ∈ HC k b))
    (hSk : ∀ k b, ∀ c ∈ kids b, S k c ⊆ S (k + 1) b) :
    ∀ k b, FunOn (S k b) fun x => fieldWeight kids adj HC θ c₀ x k b
  | 0, b => fun x y hxy => by
    have e := hS 0 b x y hxy
    by_cases h : x ∈ HC 0 b
    · simp [fieldWeight, h, e.1 h]
    · simp [fieldWeight, h, mt e.2 h]
  | k + 1, b => fun x y hxy => by
    have hc : ∀ c ∈ kids b, fieldWeight kids adj HC θ c₀ x k c =
        fieldWeight kids adj HC θ c₀ y k c := fun c hc =>
      funOn_fieldWeight hS hSk k c x y fun i hi => hxy i (hSk k b c hc hi)
    have hcomp : compWeight (adj k) (kids b) (fieldWeight kids adj HC θ c₀ x k) =
        compWeight (adj k) (kids b) (fieldWeight kids adj HC θ c₀ y k) :=
      sum_congr rfl fun T hT => congrArg _ (prod_congr rfl fun c hcT =>
        hc c (mem_powerset.1 (mem_filter.1 hT).1 hcT))
    have e := hS (k + 1) b x y hxy
    simp only [fieldWeight, parentWeight]
    rw [hcomp]
    by_cases h : x ∈ HC (k + 1) b
    · simp [h, e.1 h]
    · simp [h, mt e.2 h]

section Mean

variable [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- **Level `0`**: the mean weight is at most `P(HC_0(b)) + c₀`. -/
theorem integral_fieldWeight_zero_le (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1)
    (hHC : ∀ k b, MeasurableSet (HC k b)) (b : β) :
    ∫ x, fieldWeight kids adj HC θ c₀ x 0 b ∂(Measure.pi ν) ≤
      (Measure.pi ν).real (HC 0 b) + c₀ := by
  classical
  have hle : ∀ x, fieldWeight kids adj HC θ c₀ x 0 b ≤
      (HC 0 b).indicator (fun _ => (1 : ℝ)) x + c₀ := fun x => by
    simp only [fieldWeight]
    by_cases h : x ∈ HC 0 b
    · simp [h, hc₀.1]
    · simp [h]
  have hint : Integrable (fun x => (HC 0 b).indicator (fun _ => (1 : ℝ)) x + c₀)
      (Measure.pi ν) := ((integrable_const (1 : ℝ)).indicator (hHC 0 b)).add (integrable_const _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) hint
    (Filter.Eventually.of_forall hle)).trans (le_of_eq ?_)
  · simp only [fieldWeight]
    split_ifs
    · exact zero_le_one
    · exact hc₀.1
  · rw [integral_add ((integrable_const (1 : ℝ)).indicator (hHC 0 b)) (integrable_const _),
      integral_indicator_const _ (hHC 0 b), integral_const]
    simp

/-- **One level of the recursion for the means**: if the children of `b` have mean weights at most
`a`, there are at most `n` of them, each with at most `Δ` adjacent siblings, and non-adjacent
children have disjoint sets of variables, then
`E w_{k+1}(b) ≤ P(HC_{k+1}(b)) + C n² a²` with `C = stepConst θ Δ`. -/
theorem integral_fieldWeight_succ_le (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1)
    (hHC : ∀ k b, MeasurableSet (HC k b)) {S : ℕ → β → Set ι}
    (hS : ∀ k b x y, (∀ i ∈ S k b, x i = y i) → (x ∈ HC k b ↔ y ∈ HC k b))
    (hSk : ∀ k b, ∀ c ∈ kids b, S k c ⊆ S (k + 1) b)
    (hdisj : ∀ k b, ∀ c ∈ kids b, ∀ c' ∈ kids b, c ≠ c' → ¬ adj k c c' →
      Disjoint (S k c) (S k c'))
    {Δ n : ℕ} (hΔ : ∀ k b, ∀ c ∈ kids b, #((kids b).filter fun c' => c ≠ c' ∧ adj k c c') ≤ Δ)
    (hn : ∀ b, #(kids b) ≤ n) (k : ℕ) (b : β) {a : ℝ} (ha : 0 ≤ a)
    (hkids : ∀ c ∈ kids b, ∫ x, fieldWeight kids adj HC θ c₀ x k c ∂(Measure.pi ν) ≤ a) :
    ∫ x, fieldWeight kids adj HC θ c₀ x (k + 1) b ∂(Measure.pi ν) ≤
      (Measure.pi ν).real (HC (k + 1) b) + stepConst θ Δ * (n ^ 2 * a ^ 2) := by
  classical
  have hmem := fieldWeight_mem (kids := kids) (adj := adj) (HC := HC) hθ1 hc₀
  have h := integral_parentWeight_le (adj := adj k) (ν := ν) hθ0 hθ1 (kids b)
    (w := fun c x => fieldWeight kids adj HC θ c₀ x k c) (fun c _ x => (hmem x k c).1)
    (fun c _ x => (hmem x k c).2) (fun c _ => measurable_fieldWeight hHC k c)
    (fun c _ => funOn_fieldWeight hS hSk k c) (hdisj k b) (hΔ k b) (hHC (k + 1) b)
  have hpar : ∀ x, fieldWeight kids adj HC θ c₀ x (k + 1) b =
      parentWeight (adj k) θ (kids b) (x ∈ HC (k + 1) b)
        (fun c => fieldWeight kids adj HC θ c₀ x k c) := fun x => by
    simp only [fieldWeight, parentWeight]
  simp_rw [hpar]
  refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (le_max_right _ _) : (0 : ℝ) ≤ stepConst θ Δ)) _)
  have hE0 : ∀ c, 0 ≤ ∫ x, fieldWeight kids adj HC θ c₀ x k c ∂(Measure.pi ν) := fun c =>
    integral_nonneg fun x => (hmem x k c).1
  calc ∑ c ∈ kids b, ∑ c' ∈ kids b with c ≠ c' ∧ ¬ adj k c c',
        (∫ x, fieldWeight kids adj HC θ c₀ x k c ∂(Measure.pi ν)) *
          ∫ x, fieldWeight kids adj HC θ c₀ x k c' ∂(Measure.pi ν)
      ≤ ∑ c ∈ kids b, ∑ _c' ∈ kids b, a * a := by
        refine sum_le_sum fun c hc => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => mul_nonneg (hE0 _) (hE0 _)).trans (sum_le_sum fun c' hc' => ?_)
        exact mul_le_mul (hkids c hc) (hkids c' hc') (hE0 _) ha
    _ = (#(kids b) : ℝ) ^ 2 * a ^ 2 := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (n : ℝ) ^ 2 * a ^ 2 := by gcongr; exact_mod_cast hn b

/-- **The recursion closes.** With `K = stepConst θ Δ · n²`, `0 ≤ ρ ≤ 2` and `0 ≤ c`: if
`2 K (P(HC_0(b)) + c₀) ≤ exp(-c)` and `4 K P(HC_k(b)) ≤ exp(-c ρ^k)` for every `k ≥ 1` and box
`b`, then `2 K E w_k(b) ≤ exp(-c ρ^k)` for every level `k` and box `b`. -/
theorem integral_fieldWeight_le (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1)
    (hHC : ∀ k b, MeasurableSet (HC k b)) {S : ℕ → β → Set ι}
    (hS : ∀ k b x y, (∀ i ∈ S k b, x i = y i) → (x ∈ HC k b ↔ y ∈ HC k b))
    (hSk : ∀ k b, ∀ c ∈ kids b, S k c ⊆ S (k + 1) b)
    (hdisj : ∀ k b, ∀ c ∈ kids b, ∀ c' ∈ kids b, c ≠ c' → ¬ adj k c c' →
      Disjoint (S k c) (S k c'))
    {Δ n : ℕ} (hΔ : ∀ k b, ∀ c ∈ kids b, #((kids b).filter fun c' => c ≠ c' ∧ adj k c c') ≤ Δ)
    (hn : ∀ b, #(kids b) ≤ n) {c ρ : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2)
    (h0 : ∀ b, 2 * (stepConst θ Δ * n ^ 2) * ((Measure.pi ν).real (HC 0 b) + c₀) ≤
      Real.exp (-c))
    (hp : ∀ k b, 4 * (stepConst θ Δ * n ^ 2) * (Measure.pi ν).real (HC (k + 1) b) ≤
      Real.exp (-c * ρ ^ (k + 1))) :
    ∀ k b, 2 * (stepConst θ Δ * n ^ 2) *
      ∫ x, fieldWeight kids adj HC θ c₀ x k b ∂(Measure.pi ν) ≤ Real.exp (-c * ρ ^ k) := by
  have hK : 0 ≤ stepConst θ Δ * n ^ 2 :=
    mul_nonneg (zero_le_one.trans (le_max_right _ _)) (by positivity)
  have hmem := fieldWeight_mem (kids := kids) (adj := adj) (HC := HC) hθ1 hc₀
  have hE0 : ∀ k c, 0 ≤ ∫ x, fieldWeight kids adj HC θ c₀ x k c ∂(Measure.pi ν) := fun k c =>
    integral_nonneg fun x => (hmem x k c).1
  intro k
  induction k with
  | zero =>
    intro b
    simpa using (mul_le_mul_of_nonneg_left (integral_fieldWeight_zero_le hc₀ hHC b)
      (by positivity : (0 : ℝ) ≤ 2 * (stepConst θ Δ * n ^ 2))).trans (h0 b)
  | succ k ih =>
    intro b
    set K := stepConst θ Δ * n ^ 2
    rcases hK.eq_or_lt with hK0 | hKpos
    · rw [← hK0]; simp only [mul_zero, zero_mul]; exact (Real.exp_pos _).le
    -- `a`: the bound on the means of level `k` given by the induction hypothesis
    set a := Real.exp (-c * ρ ^ k) / (2 * K)
    have ha : 0 ≤ a := by positivity
    have hkids : ∀ c' ∈ kids b, ∫ x, fieldWeight kids adj HC θ c₀ x k c' ∂(Measure.pi ν) ≤ a :=
      fun c' _ => by rw [le_div_iff₀ (by positivity), mul_comm]; exact ih c'
    exact recursion_step hK ha hc hρ0 hρ (by rw [mul_div_cancel₀ _ (by positivity)])
      (integral_fieldWeight_succ_le hθ0 hθ1 hc₀ hHC hS hSk hdisj hΔ hn k b ha hkids |>.trans
        (le_of_eq (by ring))) (hp k b)

end Mean

end LocalDecoder.Sweep
