/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SolovayKitaev.ApproxCommutator
import FTQCLean.FT.SolovayKitaev.RunningTime

/-!
# The Solovay–Kitaev theorem for `SU(D)` with an exponent independent of `D`

Gottesman's Theorem 15.1 (2026 draft, Section 15.1.2) asserts that every inverse-closed gate set
generating a dense subgroup of `SU(D)` approximates every `U ∈ SU(D)` within `δ` by a word of
length `O(polylog (1/δ))`, found in classical time `O(polylog (1/δ))`. The library proves it
with products of `D - 1` exact balanced commutators (`solovayKitaev_specialUnitary`,
`solovayKitaev_specialUnitary_runningTime`), at the price of the exponent
`log (4D - 3) / log (3/2)`, which grows with `D`. Here the single approximate balanced
commutator of `hasApproxCommProducts_specialUnitary` (Dawson–Nielsen, *The Solovay–Kitaev
algorithm*, Section 4) runs the recursion with one commutator per level in every dimension, so
the word length is `O(log^κ (1/δ))` with `κ = log 5 / log (3/2) ≈ 3.97` and the operation count
is `O(log^{κ'} (1/δ))` with `κ' = log 3 / log (3/2) ≈ 2.71`, the exponents of the `SU(2)` case,
for every `D` (including the trivial cases `D ≤ 1`). The constants depend on `D`.

## Main statements

* `SolovayKitaev.solovayKitaev_specialUnitary_skExponent`: Theorem 15.1 for `SU(D)`, word length
  `≤ K log^κ (1/ε)`, `κ = skExponent`.
* `SolovayKitaev.solovayKitaev_specialUnitary_runningTime_skExponent`: the same with the
  operation count `≤ K log^{κ'} (1/ε)` of the instrumented algorithm `skRun`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

section Uniform

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The constants of `hasApproxCommProducts_specialUnitary` satisfy the hypotheses of the
recursion: `ε₀ = min r (1 / (2 c²))` is positive, at most `r`, and `c² ε₀ < 1`, where `r` is the
radius and `c = skConstAM 1 C K` the recursion constant for `SU(n)`. -/
theorem exists_initialAccuracy_specialUnitary :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / (2 * ((Fintype.card n : ℝ) + 1) ^ 2) ∧
      skConstAM 1 (2 * ((Fintype.card n : ℝ) + 1)) (32 * ((Fintype.card n : ℝ) + 1) ^ 3) ^ 2 *
        ε₀ < 1 := by
  set c := skConstAM 1 (2 * ((Fintype.card n : ℝ) + 1)) (32 * ((Fintype.card n : ℝ) + 1) ^ 3)
  have hc1 : 1 ≤ c := one_le_skConstAM _ _ _
  have hc : 0 < c ^ 2 := by positivity
  refine ⟨min (1 / (2 * ((Fintype.card n : ℝ) + 1) ^ 2)) (1 / (2 * c ^ 2)),
    lt_min (by positivity) (by positivity), min_le_left _ _, ?_⟩
  calc c ^ 2 * min (1 / (2 * ((Fintype.card n : ℝ) + 1) ^ 2)) (1 / (2 * c ^ 2))
      ≤ c ^ 2 * (1 / (2 * c ^ 2)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
    _ = 1 / 2 := by rw [mul_one_div, mul_comm 2, ← div_div, div_self hc.ne']
    _ < 1 := by norm_num

/-- **Theorem 15.1 (Solovay–Kitaev) for `SU(D)`, every `D`, with the `SU(2)` exponent.** Let
`S ⊆ SU(n)` be closed under inverses with words dense in `SU(n)`. Then there is a constant `K`
(depending on `S` and `D = card n`) such that every `U ∈ SU(n)` is approximated within
`ε ∈ (0, 1/2]` in the operator norm by a word over `S` of length at most `K log^κ (1/ε)`,
`κ = log 5 / log (3/2)`, independently of `D`. -/
theorem solovayKitaev_specialUnitary_skExponent {S : Set SU[n]} (hS : IsInvClosed S)
    (hdense : Dense (Subgroup.closure S : Set SU[n])) :
    ∃ K : ℝ, ∀ (U : SU[n]) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ l : List SU[n], IsWord S l ∧ ‖((l.prod : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
        (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ skExponent := by
  obtain ⟨ε₀, hε₀, hε₀r, hsmall⟩ := exists_initialAccuracy_specialUnitary (n := n)
  obtain ⟨L₀, hnet⟩ := exists_isNet_of_dense hS hdense hε₀
  have h := hnet.solovayKitaevAM_polylog hS (by positivity) (by positivity)
    hasApproxCommProducts_specialUnitary hε₀ hε₀r hsmall
  simpa only [Nat.cast_one, skExponentM_one] using h

-- SKEL unit=g15.sk_approx size=M route=the proof of solovayKitaev_specialUnitary_runningTime
--   (FTQCLean/FT/SolovayKitaev/RunningTime.lean) with m = 1 (hm : 1 ≤ 1, no hypothesis on
--   card n), c = skConstAM 1 C K and ε₀ from exists_initialAccuracy_specialUnitary, decomp from
--   hasApproxCommProducts_specialUnitary.exists_decomp, accuracy from
--   norm_prod_skApproxM_sub_le_approx; skExponentM 1 = skExponent (skExponentM_one)
/-- **Theorem 15.1 for `SU(D)` with its running time, with the `SU(2)` exponents.** Let
`S ⊆ SU(n)` be inverse-closed with words dense in `SU(n)`. There are fixed oracles `base` (an
initial net) and `decomp` (one approximate balanced commutator) such that for all oracle costs
`cb, cd` there is a constant `K` with: for every `ε ∈ (0, 1/2]` there is a depth `k` such that
for every `U ∈ SU(n)` the run `skRun base decomp cb cd k U` outputs a word over `S` whose cached
product is `ε`-close to `U`, of length at most `K log^κ (1/ε)`, `κ = log 5 / log (3/2)`,
computed with at most `K log^{κ'} (1/ε)` charged operations, `κ' = log 3 / log (3/2)`. The
exponents do not depend on `D = card n`. -/
theorem solovayKitaev_specialUnitary_runningTime_skExponent {S : Set SU[n]}
    (hS : IsInvClosed S) (hdense : Dense (Subgroup.closure S : Set SU[n])) :
    ∃ (base : SU[n] → List SU[n]) (decomp : SU[n] → Fin 1 → SU[n] × SU[n]),
      ∀ cb cd : ℕ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k : ℕ, ∀ U : SU[n],
        IsWord S (skRun base decomp cb cd k U).word ∧
        (skRun base decomp cb cd k U).mat = (skRun base decomp cb cd k U).word.prod ∧
        ‖(((skRun base decomp cb cd k U).mat : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
        ((skRun base decomp cb cd k U).word.length : ℝ) ≤
          K * Real.log (1 / ε) ^ skExponent ∧
        ((skRun base decomp cb cd k U).ops : ℝ) ≤ K * Real.log (1 / ε) ^ skOpsExponent 1 := by
  sorry

end Uniform

end SolovayKitaev
