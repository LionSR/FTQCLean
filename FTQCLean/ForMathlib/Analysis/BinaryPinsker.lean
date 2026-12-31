/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.BernoulliShift
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# A uniform quadratic remainder for the entropy tangent

Pinsker's inequality in the binary case, in nats. The tangent
point is interior. The observed frequency can be zero or one.
The constant two follows from `x(1-x) ≤ 1/4`.
-/

open Real Set

/-- Binary relative entropy (KL divergence in nats):
`D(α ‖ p) = α log (α / p) + (1 - α) log ((1 - α) / (1 - p))`. -/
noncomputable def binKL (α p : ℝ) : ℝ :=
  α * Real.log (α / p) + (1 - α) * Real.log ((1 - α) / (1 - p))

namespace BernoulliShift

variable {p q : ℝ}

private theorem odds_mono :
    MonotoneOn (fun x : ℝ => log x - log (1 - x) - 4 * x) (Ioo 0 1) := by
  let f (x : ℝ) := log x - log (1 - x) - 4 * x
  let g (x : ℝ) := 1 / x + 1 / (1 - x) - 4
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (g x) x := by
    have ht := (hasDerivAt_id' x).const_sub 1
    have h₁ := ht.log (sub_pos.mpr hx.2).ne'
    have h₂ := (hasDerivAt_id' x).const_mul 4
    apply HasDerivAt.congr_deriv (((hasDerivAt_log hx.1.ne').fun_sub h₁).fun_sub h₂)
    simp [g, div_eq_mul_inv]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have h := interior_subset hx
  have hx₀ := h.1
  have hx₁ := sub_pos.mpr h.2
  unfold g
  field_simp
  nlinarith [sq_nonneg (2 * x - 1)]

/-- Binary Pinsker inequality as a supporting parabola for entropy. -/
theorem entropy_tangent (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    binEntropy q + 2 * (q - p) ^ 2 ≤
      binEntropy p + (q - p) * (log (1 - p) - log p) := by
  let f (x : ℝ) := binEntropy x + 2 * (x - p) ^ 2 - (x - p) * (log (1 - p) - log p)
  have hc : Continuous f := by unfold f; fun_prop
  let g (x : ℝ) := log (1 - x) - log x + 4 * (x - p) - (log (1 - p) - log p)
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (g x) x := by
    have h := (hasDerivAt_id' x).sub_const p
    have h' := hasDerivAt_binEntropy hx.1.ne' hx.2.ne
    apply HasDerivAt.congr_deriv ((h'.fun_add ((h.fun_pow 2).const_mul 2)).fun_sub
      (h.mul_const (log (1 - p) - log p)))
    unfold g
    ring
  have hf : f q ≤ f p := by
    rcases le_total q p with h | h
    · have he : ∀ x ∈ interior (Icc (0 : ℝ) p), x ∈ Ioo (0 : ℝ) 1 ∧ x ≤ p := by
        rw [interior_Icc]
        exact fun _ hx => ⟨⟨hx.1, hx.2.trans hp'⟩, hx.2.le⟩
      have hm : MonotoneOn f (Icc 0 p) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
          (fun x hx => (hd x (he x hx).1).hasDerivWithinAt) (fun x hx => by
            have hi := odds_mono (he x hx).1 ⟨hp, hp'⟩ (he x hx).2
            unfold g
            linarith)
      exact hm ⟨hq, h⟩ ⟨hp.le, le_rfl⟩ h
    have he : ∀ x ∈ interior (Icc p 1), x ∈ Ioo (0 : ℝ) 1 ∧ p ≤ x := by
      rw [interior_Icc]
      exact fun _ hx => ⟨⟨hp.trans hx.1, hx.2⟩, hx.1.le⟩
    have hm : AntitoneOn f (Icc p 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (fun x hx => (hd x (he x hx).1).hasDerivWithinAt) (fun x hx => by
          have hi := odds_mono ⟨hp, hp'⟩ (he x hx).1 (he x hx).2
          unfold g
          linarith)
    exact hm ⟨le_rfl, hp'.le⟩ ⟨h, hq'⟩ h
  unfold f at hf
  linarith

/-- Pinsker's inequality for Bernoulli laws, including observations
at either endpoint. -/
theorem pinsker (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    2 * (q - p) ^ 2 ≤ divergence p q := by
  have h := entropy_tangent hp hp' hq hq'
  simp only [binEntropy, log_inv] at h
  unfold divergence
  linarith

end BernoulliShift
