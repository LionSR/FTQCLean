/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BinaryMacWilliams
import FTQCLean.Classical.QaryLloyd

/-!
# Lloyd's theorem

**Theorem** (`Lloyd.lloyd`). If a perfect `e`-error-correcting binary code of length `n` exists
(linear or not), with `e ≤ n`, then the Lloyd polynomial
`L_e(w) = ∑_{j ≤ e} K_j(w)` has `e` distinct zeros among `1, …, n`.

This is the case `p = 2` of Lloyd's theorem over `𝔽_p` (`LinearCode.QaryLloyd.lloyd`).

**Corollary** (`Lloyd.isSquare_of_perfect_two`). Since
`2 L_2(w) = (n - 2w + 1)² - (n - 1)`, a perfect `2`-error-correcting binary code of length `n ≥ 2`
forces `n - 1` to be a perfect square. This rules out `n = 90` again.

## References

* S. P. Lloyd, *Binary block coding*, Bell System Tech. J. 36 (1957).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 6, §10,
  Theorem 25.
-/

open Finset Module GolayDesign

namespace LinearCode.Lloyd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Characters of `𝔽₂ⁿ`.** `∑_x (-1)^{x · v}` is `2^n` if `v = 0` and `0` otherwise. -/
theorem sum_sgn_univ (v : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, sgn (x ⬝ᵥ v) = if v = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  have h := QaryLloyd.sum_ψ_univ (p := 2) isPrimitiveRoot_neg_one v
  push_cast at h
  exact h

variable {C : Finset (ι → ZMod 2)} {e : ℕ}

/-- The Lloyd polynomial `L_e(w) = ∑_{j ≤ e} K_j(w)`. -/
def lloydPoly (n e w : ℕ) : ℤ := ∑ j ∈ range (e + 1), krawtchouk 1 n j w

omit [DecidableEq ι] in
/-- **Lloyd's theorem.** A perfect `e`-error-correcting binary code of length `n ≥ e` forces the
Lloyd polynomial `L_e` to have `e` distinct zeros in `{1, …, n}`. -/
theorem lloyd (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) (hn : e ≤ Fintype.card ι) :
    ∃ W : Finset ℕ, #W = e ∧ ∀ w ∈ W, 1 ≤ w ∧ w ≤ Fintype.card ι ∧
      lloydPoly (Fintype.card ι) e w = 0 :=
  QaryLloyd.lloyd (p := 2) hd hcov hn

/-! ### Perfect `2`-error-correcting codes -/

/-- `2 L_2(w) = (n - 2w + 1)² - (n - 1)`. -/
theorem two_mul_lloydPoly_two {n w : ℕ} (hw : w ≤ n) :
    2 * lloydPoly n 2 w = ((n : ℤ) - 2 * w + 1) ^ 2 - (n - 1) := by
  simp only [lloydPoly, krawtchouk, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one, one_pow, mul_one, one_mul, zero_add,
    Nat.sub_zero, Nat.sub_self]
  have h1 := QaryLloyd.two_mul_choose_two (n - w)
  have h2 := QaryLloyd.two_mul_choose_two w
  have h3 : (((n - w).choose 1 : ℕ) : ℤ) = n - w := by
    rw [Nat.choose_one_right, Nat.cast_sub hw]
  push_cast [Nat.cast_sub hw] at h1 h2 ⊢
  linear_combination h1 + h2 - 2 * (w : ℤ) * h3

omit [DecidableEq ι] in
/-- **A perfect `2`-error-correcting binary code of length `n ≥ 2` has `n - 1` a perfect
square.** -/
theorem isSquare_of_perfect_two (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 2) (hn : 2 ≤ Fintype.card ι) :
    IsSquare ((Fintype.card ι : ℤ) - 1) := by
  classical
  obtain ⟨W, hW, hWr⟩ := lloyd (e := 2) hd hcov hn
  obtain ⟨w, hw⟩ : W.Nonempty := by
    rw [← card_pos, hW]
    omega
  obtain ⟨-, hwn, hL⟩ := hWr w hw
  have := two_mul_lloydPoly_two hwn
  rw [hL, mul_zero] at this
  exact ⟨(Fintype.card ι : ℤ) - 2 * w + 1, by linear_combination this⟩

/-- Lloyd's theorem rules out a perfect `2`-error-correcting binary code of length `90`. -/
theorem not_perfect_two_ninety (C : Finset (Fin 90 → ZMod 2))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 2) : False := by
  obtain ⟨r, hr⟩ := isSquare_of_perfect_two hd hcov (by simp)
  simp only [Fintype.card_fin] at hr
  push_cast at hr
  have hr' : r * r = 89 := by linarith
  have hb1 : r < 10 := by nlinarith
  have hb2 : -10 < r := by nlinarith
  interval_cases r <;> omega

end LinearCode.Lloyd
