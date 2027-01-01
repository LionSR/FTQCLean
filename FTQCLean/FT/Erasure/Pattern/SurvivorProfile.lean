/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Hazard.Overlapping
import FTQCLean.Quantum.Channel.Erasure.Overlap

/-!
# Sitewise comparison for independent layers of erasures

A common-survivor bound with arbitrary nonnegative site prices
multiplies pointwise when independent losses are superimposed.
The proof stays in the dual, using the two crossed pairings of
a rectangle. In particular, the union of two layers admitting
disjoint pairings has a useful bound even when the combined law
admits no disjoint pairing.
-/

open Finset

namespace PatternLoss

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype Ξ]

/-- A dual common-survivor bound valid for every system of site prices. -/
structure SurvivorProfile (X : Ω → Finset ι) (w : Ω → ℝ) (q : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ q i
  bound : ∀ (u : ι → ℝ), (∀ i, 0 ≤ u i) → ∀ f : Finset ι → ℝ,
    (∀ E F, f E + f F ≤ 2 * ∑ i, if i ∈ E ∪ F then 0 else u i) →
      ∑ a, w a * f (X a) ≤ ∑ i, q i * u i

namespace SurvivorProfile

variable {X : Ω → Finset ι} {Y : Ξ → Finset ι} {w : Ω → ℝ} {v : Ξ → ℝ} {q r : ι → ℝ}

/-- Equal prices recover the scalar bound. -/
theorem commonBound (h : SurvivorProfile X w q) : CommonBound X w (∑ i, q i) := by
  intro f L hL hf
  rw [sum_mul]
  refine h.bound (fun _ => L) (fun _ => hL) f fun E F => (hf E F).trans_eq ?_
  have he (i : ι) : (if i ∈ E ∪ F then 0 else L) = if i ∉ E ∪ F then L else 0 := by
    split_ifs <;> tauto
  simp_rw [he]
  rw [← sum_filter, show univ.filter (fun i => i ∉ E ∪ F) = (E ∪ F)ᶜ by ext; simp,
    sum_const, nsmul_eq_mul, mul_assoc]

/-- A disjoint pairing has sitewise cost one minus twice the loss probability. -/
theorem of_pairing (Q : ErasurePairing X w) (hm : ∑ a, w a = 1) :
    SurvivorProfile X w (fun i => 1 - 2 * siteRate X w i) := by
  refine ⟨fun i => by linarith only [Q.siteRate_le_half hm i], ?_⟩
  intro u _ f hf
  let g (E : Finset ι) := ∑ i, (u i - 2 * (if i ∈ E then u i else 0))
  have hg (H E : Finset ι) (hE : E ⊆ H) : g E + g (H \ E) =
      2 * ∑ i, if i ∈ E ∪ H \ E then 0 else u i := by
    unfold g
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ E
    · simp [hi, hE hi]; ring
    by_cases hj : i ∈ H <;> simp [hi, hj] <;> ring
  have he := Q.sum_le hm (L := 0) (fun E => f E - g E) (by
    intro H E hE
    linarith only [hg H E hE, hf E (H \ E)])
  simp only [mul_sub, sum_sub_distrib, mul_zero, sub_nonpos] at he
  refine he.trans_eq ?_
  unfold g
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h (a : Ω) : w a * (u i - 2 * (if i ∈ X a then u i else 0)) =
      w a * u i - 2 * ((if i ∈ X a then w a else 0) * u i) := by split <;> ring
  simp_rw [h, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_filter, hm]
  unfold siteRate
  ring

/-- Site costs multiply for two independent contributions to the loss. -/
theorem union (h : SurvivorProfile X w q) (h' : SurvivorProfile Y v r) :
    SurvivorProfile (fun z : Ω × Ξ => X z.1 ∪ Y z.2) (fun z => w z.1 * v z.2)
      (fun i => q i * r i) := by
  refine ⟨fun i => mul_nonneg (h.nonneg _) (h'.nonneg _), ?_⟩
  intro u hu f hf
  let g (E : Finset ι) := ∑ y, v y * f (E ∪ Y y)
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum]
  refine h.bound (fun i => r i * u i) (fun i => mul_nonneg (h'.nonneg _) (hu _)) g ?_
  intro E F
  let c (i) := if i ∈ E ∪ F then 0 else u i
  have hc (i) : 0 ≤ c i := by unfold c; split <;> simp [hu]
  have he (A B : Finset ι) :
      (f (E ∪ A) + f (F ∪ A)) / 2 + (f (E ∪ B) + f (F ∪ B)) / 2 ≤
      2 * ∑ i, if i ∈ A ∪ B then 0 else c i := by
    have h₁ := hf (E ∪ A) (F ∪ B)
    have h₂ := hf (E ∪ B) (F ∪ A)
    rw [show E ∪ A ∪ (F ∪ B) = E ∪ F ∪ (A ∪ B) by ac_rfl] at h₁
    rw [show E ∪ B ∪ (F ∪ A) = E ∪ F ∪ (A ∪ B) by ac_rfl] at h₂
    have hu' : ∑ i, (if i ∈ A ∪ B then 0 else c i) =
        ∑ i, if i ∈ E ∪ F ∪ (A ∪ B) then 0 else u i := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ A ∪ B <;>
        simp only [c, mem_union (s := E ∪ F), h, or_true, or_false, ↓reduceIte]
    rw [hu']
    linarith only [h₁, h₂]
  have ht := h'.bound c hc (fun A => (f (E ∪ A) + f (F ∪ A)) / 2) he
  simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib] at ht
  simp only [c, mul_ite, mul_zero] at ht
  unfold g
  linarith only [ht]

end SurvivorProfile

end PatternLoss

open PatternLoss

variable {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- Superimposing independent trigger samples multiplies their
no-trigger probabilities. -/
theorem sum_faultWeight_union (p q : β → ℝ) (f : Finset β → ℝ) :
    ∑ X, faultWeight p X * ∑ Y, faultWeight q Y * f (X ∪ Y) =
      ∑ Z, faultWeight (fun i => 1 - (1 - p i) * (1 - q i)) Z * f Z := by
  rw [← sum_faultWeight_compl (fun i => (1 - p i) * (1 - q i)) f,
    ← sum_faultWeight_inter (fun i => 1 - p i) (fun i => 1 - q i) (fun E => f Eᶜ),
    ← sum_faultWeight_compl p]
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_faultWeight_compl q]
  simp

namespace HazardLoss

/-- Independent layers with any sitewise bounds may be combined. -/
theorem profile_union (H : β → Finset ι) {p q : β → ℝ} {a b : ι → ℝ}
    (h : SurvivorProfile (lost H) (faultWeight p) a)
    (h' : SurvivorProfile (lost H) (faultWeight q) b) :
    SurvivorProfile (lost H) (faultWeight (fun i => 1 - (1 - p i) * (1 - q i)))
      (fun i => a i * b i) := by
  refine ⟨(h.union h').nonneg, fun u hu f hf => ?_⟩
  have he (X Y : Finset β) : lost H (X ∪ Y) = lost H X ∪ lost H Y := by
    simp [lost, union_biUnion]
  rw [← sum_faultWeight_union p q (fun X => f (lost H X))]
  have hb := (h.union h').bound u hu f hf
  simp only [he, mul_sum, ← mul_assoc]
  rwa [Fintype.sum_prod_type] at hb

end HazardLoss
