/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.Kind
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# The basic model of noise

In the basic model the faults are independent and the error rate of a location depends only on
its kind: preparation, gate, wait or measurement. The model is thus given by four rates, here a
function `LocKind → ℝ`. What a fault does is not part of the model: statements about it hold for
every choice of the faulty operations.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.3.

## Main definitions

* `basicFaultWeight kind rate`: the probability of a fault path in the basic model.

## Main statements

* `isLocalStochastic_basicFaultWeight`: the basic model is local stochastic.
-/

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- The probability of a fault path in the basic model: independent faults whose rate at a
location is the rate of its kind (Gottesman, Definition 10.3, p. 162). -/
def basicFaultWeight (kind : Loc → LocKind) (rate : LocKind → ℝ) : Finset Loc → ℝ :=
  faultWeight fun l => rate (kind l)

/-- The basic model with rates in `[0, 1]` is local stochastic. -/
theorem isLocalStochastic_basicFaultWeight (kind : Loc → LocKind) {rate : LocKind → ℝ}
    (h0 : ∀ k, 0 ≤ rate k) (h1 : ∀ k, rate k ≤ 1) :
    IsLocalStochastic (basicFaultWeight kind rate) fun l => rate (kind l) :=
  isLocalStochastic_faultWeight (fun l => h0 (kind l)) fun l => h1 (kind l)
