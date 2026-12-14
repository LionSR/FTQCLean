/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Location.SignedExpansion
import QICLean.Channel.POVM.Helstrom
/-!
# Signed good-path readout and total variation

In Section 8.3 of the published Aharonov–Ben-Or proof, physical
fault subsets of a sparse marked set remain sparse. If the physical
good paths have the correct entire output distribution, linearity
places the signed good part on the same one-dimensional line.
The signed bad part is charged by its full output ℓ¹ norm.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.SignedExpansion

variable {Out : Type} [Fintype Out]

/-- A signed remainder need not be positive. With normalized actual and
ideal totals, any normalization deficit of the ideal component is
already paid for by the absolute mass of the signed remainder. -/
theorem statDist_le_sum_abs_remainder {actual ideal remainder : Out → ℝ} {a : ℝ}
    (htotal : ∑ o, actual o = 1) (hideal : IsProbDist ideal)
    (hsplit : actual = a • ideal + remainder) :
    totalVariationDistance actual ideal ≤ ∑ o, |remainder o| := by
  have ha : a - 1 = -(∑ o, remainder o) := by
    rw [hsplit] at htotal
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hideal.sum_eq_one, mul_one] at htotal
    linarith
  have hmass : |a - 1| ≤ ∑ o, |remainder o| := by
    rw [ha, abs_neg]
    exact abs_sum_le_sum_abs _ _
  have hpoint (i : Out) :
      |actual i - ideal i| ≤ |a - 1| * ideal i + |remainder i| := by
    have he : actual i - ideal i = (a - 1) * ideal i + remainder i := by
      rw [hsplit]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    simpa only [abs_mul, abs_of_nonneg (hideal.nonneg i)] using
      abs_add_le ((a - 1) * ideal i) (remainder i)
  have hsum : ∑ i, |actual i - ideal i| ≤ |a - 1| + ∑ i, |remainder i| := by
    calc
      _ ≤ ∑ i, (|a - 1| * ideal i + |remainder i|) := sum_le_sum (fun i _ => hpoint i)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hideal.sum_eq_one, mul_one]
  unfold totalVariationDistance
  linarith

variable {Loc : Type} [Fintype Loc] [DecidableEq Loc]
  {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module ℝ (Slot l)]
  {W : Type} [AddCommGroup W] [Module ℝ W]

/-- Conditional linear-readout form of the general-noise threshold
argument. The concrete program still must supply physical good-path
correctness and a bound on the signed bad operator sum. -/
theorem statDist_le_observed_bad_sum
    (eval : MultilinearMap (RingHom.id ℝ) Slot W) (observe : W →ₗ[ℝ] (Out → ℝ))
    (scale : Loc → ℝ) (ideal actual : ∀ l, Slot l)
    (good : Finset (Finset Loc)) (p : Out → ℝ)
    (hp : IsProbDist p) (htotal : ∑ o, observe (eval actual) o = 1)
    (hdown : ∀ F ∈ good, ∀ S ⊆ F, S ∈ good)
    (hgood : ∀ S ∈ good, observe (eval (S.piecewise actual ideal)) = p) :
    totalVariationDistance (observe (eval actual)) p ≤
      ∑ o, |observe (∑ F ∈ goodᶜ, eval (markedInput scale ideal actual F)) o| :=
  statDist_le_sum_abs_remainder htotal hp
    (observe_eq_good_add_bad eval observe scale ideal actual good p hdown hgood)

end FTQCLean.SignedExpansion
