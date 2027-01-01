/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Cube
import FTQCLean.FT.Noise.Risk.FaultChange

/-!
# Changing the input rates of a flagged loss channel

For a fixed encoder and decoder, both success and failure are bounded
tests of the input flags. A nearby product law therefore gives lower
bounds on each, even if the output erasure patterns are correlated.
-/

open Finset Real Capacity

namespace PatternLoss

variable {β ι α k : Type} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype k] [DecidableEq k]
  {U : KrausFamily k (ι → α)} {D : KrausFamily (ι → Option α) k}

/-- A common change-of-measure bound on both fidelity and infidelity.
The rate arrays can be nonuniform. The choice of encoder and decoder
is identical in the two experiments. -/
theorem change_of_law (X : Finset β → Finset ι) {p q : β → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (h : ∀ i, q i = p i ∨ 0 < p i ∧ p i < 1)
    {T : ℝ} (hT : ∑ i, (q i - p i) ^ 2 / (p i * (1 - p i)) ≤ T)
    (hU : U.IsTP) (hD : D.IsTP) :
    let F := fidelity X (faultWeight p) U D
    let G := fidelity X (faultWeight q) U D
    G ^ 2 * exp (-T) ≤ F ∧ (1 - G) ^ 2 * exp (-T) ≤ 1 - F := by
  let f (x) := entFidelity (D.map ∘ₗ (flaggedErasure (X x)).map ∘ₗ U.map)
  have hf (x) : 0 ≤ f x := by
    have he : D.map ∘ₗ (flaggedErasure (X x)).map ∘ₗ U.map =
        (D.comp ((flaggedErasure (X x)).comp U)).map :=
      LinearMap.ext fun _ => by simp only [LinearMap.comp_apply, KrausFamily.map_comp]
    unfold f
    rw [he]
    exact entFidelity_map_nonneg _
  have hf' (x) : f x ≤ 1 := pointwise_le_one hU hD _
  have hu (g : Finset β → ℝ) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1) :
      (∑ x, faultWeight q x * g x) ^ 2 * exp (-T) ≤ ∑ x, faultWeight p x * g x :=
    le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg hT)) (sq_nonneg _))
      (sum_faultWeight_change_exp hp hp' h hg hg')
  dsimp only
  rw [fidelity_eq _ (faultWeight_nonneg hp hp'), fidelity_eq _ (faultWeight_nonneg hq hq')]
  refine ⟨hu f hf hf', ?_⟩
  have he := hu (fun x => 1 - f x) (fun x => sub_nonneg.2 (hf' x))
    (fun x => sub_le_self _ (hf x))
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_faultWeight] at he
  exact he

end PatternLoss
