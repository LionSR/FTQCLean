/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.ScaleEvents
import Mathlib.Probability.Independence.Integration

/-!
# Functions of disjoint sets of independent variables

`LocalDecoder.Sweep.measure_inter_of_dependsOn`: events that depend on disjoint sets of
independent variables are independent. Here the same for real functions: the mean of a product
of two such functions is the product of the means. It is used for the weights of boxes that are
not adjacent (`docs/research/baths/quantum_dephasing_bath.md`, route B).

## Main statements

* `LocalDecoder.Sweep.FunOn`: a function that depends on the variables in `S` only.
* `LocalDecoder.Sweep.integral_mul_of_funOn`: **the mean of a product of two measurable functions
  of disjoint sets of variables is the product of the means.**
-/

open MeasureTheory ProbabilityTheory

namespace LocalDecoder.Sweep

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- A function that depends on the variables in `S` only. -/
def FunOn (S : Set ι) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y : ι → ℝ, (∀ i ∈ S, x i = y i) → f x = f y

omit [Fintype ι] in
theorem FunOn.mono {S S' : Set ι} {f : (ι → ℝ) → ℝ} (h : FunOn S f) (hS : S ⊆ S') : FunOn S' f :=
  fun x y hxy => h x y fun i hi => hxy i (hS hi)

/-- **Functions of disjoint sets of independent variables**: the mean of the product is the product
of the means. -/
theorem integral_mul_of_funOn {S S' : Set ι} (hS : Disjoint S S') {f g : (ι → ℝ) → ℝ}
    (hf : FunOn S f) (hg : FunOn S' g) (hfm : Measurable f) (hgm : Measurable g) :
    ∫ x, f x * g x ∂(Measure.pi ν) = (∫ x, f x ∂(Measure.pi ν)) * ∫ x, g x ∂(Measure.pi ν) := by
  classical
  have key : ∀ {S : Set ι} {f : (ι → ℝ) → ℝ}, FunOn S f → Measurable f →
      ∃ F : (S.toFinset → ℝ) → ℝ, Measurable F ∧
        f = F ∘ fun (x : ι → ℝ) (i : S.toFinset) => x i := by
    intro S f hf hm
    let ext : (S.toFinset → ℝ) → ι → ℝ := fun y i => if h : i ∈ S.toFinset then y ⟨i, h⟩ else 0
    have hext : Measurable ext := Measurable.of_eval fun i => by
      by_cases h : i ∈ S.toFinset
      · simp only [ext, h, dite_true]; exact measurable_pi_apply _
      · simp only [ext, h, dite_false]; exact measurable_const
    refine ⟨f ∘ ext, hm.comp hext, funext fun x => hf _ _ fun i hi => ?_⟩
    simp [ext, hi]
  obtain ⟨F, hF, rfl⟩ := key hf hfm
  obtain ⟨G, hG, rfl⟩ := key hg hgm
  have hind : iIndepFun (fun i (x : ι → ℝ) => x i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h : IndepFun (F ∘ fun (x : ι → ℝ) (i : S.toFinset) => x i)
      (G ∘ fun (x : ι → ℝ) (i : S'.toFinset) => x i) (Measure.pi ν) :=
    (hind.indepFun_finset S.toFinset S'.toFinset
      (Set.disjoint_toFinset.2 hS) fun i => measurable_pi_apply i).comp hF hG
  exact IndepFun.integral_fun_mul_eq_mul_integral h
    (hF.comp (Measurable.of_eval fun i => measurable_pi_apply _)).aestronglyMeasurable
    (hG.comp (Measurable.of_eval fun i => measurable_pi_apply _)).aestronglyMeasurable

end LocalDecoder.Sweep
