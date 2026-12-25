/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.PlessMoments
import Mathlib.Basic.Complex.Basic

/-!
# The MacWilliams identity for binary linear codes

For a binary linear code `C` of length `n` and any `x y : ℂ`
(`LinearCode.binaryMacWilliams`):

`|C| ∑_{v ∈ C^⊥} x^{n - wt v} y^{wt v} = ∑_{u ∈ C} (x + y)^{n - wt u} (x - y)^{wt u}`.

This is the case `p = 2` of the identity over `𝔽_p`
(`LinearCode.Qary.macWilliams`), with `ζ = -1`.

## References

* F. J. MacWilliams, *A theorem on the distribution of weights in a systematic code*, Bell
  System Tech. J. 42 (1963).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 5, §2.
-/

open Finset

namespace LinearCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign `(-1)^a` of `a ∈ 𝔽₂`. -/
def sgn (a : ZMod 2) : ℂ := (-1) ^ a.val

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] theorem sgn_one : sgn 1 = -1 := by
  rw [sgn, show (1 : ZMod 2).val = 1 from rfl, pow_one]

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

theorem isPrimitiveRoot_neg_one : IsPrimitiveRoot (-1 : ℂ) 2 :=
  IsPrimitiveRoot.neg_one 0 (by decide)

omit [Fintype ι] [DecidableEq ι] in
theorem sgn_sum (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) :=
  Qary.ψ_sum isPrimitiveRoot_neg_one s f

open scoped Classical in
/-- **Character sums over a code.** `∑_{u ∈ C} (-1)^{u · v}` is `|C|` if `v ∈ C^⊥` and `0`
otherwise. -/
theorem sum_sgn_dotProduct (C : LinearCode (ZMod 2) ι) (v : ι → ZMod 2) :
    ∑ u ∈ words C, sgn (u ⬝ᵥ v) = if v ∈ C.dual then (#(words C) : ℂ) else 0 :=
  Qary.sum_ψ_dotProduct isPrimitiveRoot_neg_one C v

/-- **The MacWilliams identity for binary codes.**
`|C| ∑_{v ∈ C^⊥} x^{n - wt v} y^{wt v} = ∑_{u ∈ C} (x + y)^{n - wt u} (x - y)^{wt u}`. -/
theorem binaryMacWilliams (C : LinearCode (ZMod 2) ι) (x y : ℂ) :
    (#(words C) : ℂ) * ∑ v ∈ words C.dual,
        x ^ (Fintype.card ι - hammingNorm v) * y ^ hammingNorm v =
      ∑ u ∈ words C, (x + y) ^ (Fintype.card ι - hammingNorm u) * (x - y) ^ hammingNorm u := by
  have h := Qary.macWilliams (p := 2) C x y
  rw [show ((2 : ℕ) : ℂ) - 1 = 1 by norm_num, one_mul] at h
  exact h

end LinearCode
