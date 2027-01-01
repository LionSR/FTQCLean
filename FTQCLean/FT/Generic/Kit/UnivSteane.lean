/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Steane.Threshold
import FTQCLean.FT.Generic.Kit.UnivDistill
/-!
# Theorem 14.7 for the Steane kit with injection, given distillation programs

The Steane kit with the injection of a magic state is fault tolerant with the injection
fragile, and its gadgets use the injection only in the injection gadget, once. With `C` the
number of pairs among the `1010` locations of an exRec and injection gadgets of at most `106`
locations, its tower tolerates every rate `p < 1 / C` for which distillation programs exist at
the injection rate `p (1 + 107 / (1 - C p))`.

## Main statements

* `SteaneKit.steane_fragLocal`: the injection occurs only in the injection gadget, once.
* `SteaneKit.steane_fragThreshold`, `SteaneKit.steane_injRate`: the threshold `1 / 509545`
  and the injection rate.
* `SteaneKit.steane_threshold_of_distills`: **Theorem 14.7 for the Steane kit with injection,
  given distillation programs**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorems 10.4 and 14.7, eq. (14.61), Sections 13.3, 13.5.
-/

open Finset

namespace HilbertMB

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit

variable {u : Prop}

/-- **The gadgets of the Steane kit use the injection only in the injection gadget, once.** -/
theorem steane_fragLocal : (steaneKit u).FragLocal (isInj (u := u)) (isInj (u := u)) :=
  ⟨isInj_ec, isInj_gsh, card_isInj_gsh⟩

/-- The number of pairs of locations of an exRec of the Steane kit. -/
theorem steane_exC : (steaneKit u).exC 1 = 509545 := by
  rw [exC, steane_exRec_bound]
  norm_num [Nat.choose_two_right]

/-- The gadgets of the Steane kit have at most `106` locations. -/
theorem steane_glen : (steaneKit u).glen = 106 := by
  norm_num [steaneKit]

/-- **The threshold of the Steane kit** for pairs of locations of an exRec. -/
theorem steane_fragThreshold : (steaneKit u).fragThreshold 1 = 1 / 509545 := by
  rw [fragThreshold_eq _ le_rfl (by rw [steane_exC]; norm_num), steane_exC, thresholdRate]
  norm_num [Real.rpow_neg_one]

/-- **The injection rate of the Steane kit along its tower.** -/
theorem steane_injRate (p : ℝ) :
    (steaneKit u).injRate 1 p = p * (1 + 107 / (1 - 509545 * p)) := by
  rw [injRate_eq _ le_rfl, steane_exC, steane_glen]
  norm_num

/-- **Theorem 14.7 for the Steane kit with injection, given distillation programs**
(Gottesman, Theorems 10.4 and 14.7 with Sections 13.3 and 13.5): for `p < 1 / 509545` and
distillation programs for `τ` over the qubit alphabet at the injection rate
`p (1 + 107 / (1 - 509545 p))`, for every `ε > 0` there are a number `r` of rounds and a level
`l₀` such that every level `l ≥ l₀` of the tower of Steane compilations of the program with
`r` rounds, under block-local CP noise of rate at most `p`, has an outcome distribution within
`ε` of `τ`. -/
theorem steane_threshold_of_distills {Out : Type} [Fintype Out] [DecidableEq Out]
    {τ : Out → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 509545)
    (D : Distills (alphabet u) (isInj (u := u)) τ (p * (1 + 107 / (1 - 509545 * p))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise ((steaneKit u).towerF (D.spec r) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ ε :=
  (steaneKit u).threshold_of_distills steane_isFTF steane_fragLocal le_rfl hp0
    (by rw [steane_fragThreshold]; exact hp) (D.mono (steane_injRate p).le) hε

end SteaneKit

end HilbertMB
