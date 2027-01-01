/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import FTQCLean.ForMathlib.Probability.BooleanMoebius
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Real

/-!
# Locally bounded weights with values in a normed group

For coherent and non-Markovian noise the weight of a fault path is not a probability but an
operator: the evolution of system and environment is a sum `∑ Φ, W Φ` over fault paths, where
`W Φ` acts ideally outside `Φ`. The condition replacing local stochasticity bounds the norms of
the superset sums: `‖∑ Φ ⊇ S, W Φ‖ ≤ ∏ l ∈ S, p l`.

A local stochastic weight is locally bounded, so the two notions share the combinatorics of
fault paths. They do not share the union bound: sums of operators are not monotone in the set
summed over. Its replacement is inclusion-exclusion, which bounds the sum of `W` over the fault
paths with a prescribed trace on a subcircuit at the price of a factor `∏ (1 + p l)`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.2
(Lemma 15.6, eqs. (15.41)-(15.42), Claim 15.8).

## Main definitions

* `IsLocallyBounded W p`: the superset sums of `W` are bounded in norm by products of rates.

## Main statements

* `IsLocalStochastic.isLocallyBounded`: probabilities are a special case.
* `IsLocallyBounded.norm_sum_inter_eq_le`: the bound for a prescribed trace on a subcircuit.
-/

open Finset

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {E : Type*} [SeminormedAddCommGroup E]

/-- A weight `W` on fault paths with values in a seminormed group is *locally bounded* with
rates `p`: for every set `S` of locations, the sum of `W` over the fault paths containing `S`
has norm at most `∏ l ∈ S, p l` (Gottesman, eqs. (15.41)-(15.42), p. 309). -/
def IsLocallyBounded (W : Finset Loc → E) (p : Loc → ℝ) : Prop :=
  ∀ S : Finset Loc, ‖∑ Φ with S ⊆ Φ, W Φ‖ ≤ ∏ l ∈ S, p l

/-- A local stochastic weight is locally bounded with the same rates. -/
theorem IsLocalStochastic.isLocallyBounded {w : Finset Loc → ℝ} {p : Loc → ℝ}
    (h : IsLocalStochastic w p) : IsLocallyBounded w p := by
  intro S
  rw [Real.norm_of_nonneg (sum_nonneg fun Φ _ => h.nonneg Φ)]
  exact h.sum_superset_le S

/-- For a locally bounded weight, the sum over the fault paths whose intersection with a
subcircuit `C` is exactly `Ξ` has norm at most `∑ Υ, ∏ l ∈ Υ, p l` over the sets `Υ` between `Ξ`
and `C` (Gottesman, Claim 15.8, p. 314, with eq. (15.42)). -/
theorem IsLocallyBounded.norm_sum_inter_eq_le {W : Finset Loc → E} {p : Loc → ℝ}
    (h : IsLocallyBounded W p) (C Ξ : Finset Loc) :
    ‖∑ Ω with Ω ∩ C = Ξ, W Ω‖ ≤ ∑ Υ ∈ Icc Ξ C, ∏ l ∈ Υ, p l := by
  rw [sum_inter_eq_eq_sum_Icc]
  refine (norm_sum_le _ _).trans (sum_le_sum fun Υ _ => ?_)
  rcases neg_one_pow_eq_or ℤ (#Υ - #Ξ) with h1 | h1 <;> simpa [h1] using h Υ
