import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCSS
import FTQCLean.FT.AharonovBenOr.Foundation.RecursionDepth
import FTQCLean.FT.AharonovBenOr.Foundation.Majority
import Mathlib.Tactic.Ring

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.Labels

-- Three choices in each of the root and two selected children.
example : Fintype.card (Certificate 3 1 2) = 27 := by
  rw [Certificate.card_succ, Certificate.card_succ, Certificate.card_zero]
  decide

example (p : ℝ) : bound 3 1 p 2 = 27 * p ^ 4 := by
  rw [bound_succ, bound_succ, bound_zero]
  norm_num [Nat.choose]
  ring

example : weight (witness 1 (constant (m := 3) true 3)) = 8 := by decide

example : ¬ ∀ (q k spread : Nat), 2 * (k * spread) ≤ q →
    (q / 2) * spread + spread ≤ q := by
  intro h
  have hh := h 4 1 2 (by decide)
  omega
