/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.SolovayKitaev.ApproxCommutator
import FTQCLean.FT.Synthesis.SolovayKitaev.RunningTime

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
  set C : ℝ := 2 * ((Fintype.card n : ℝ) + 1)
  set K₀ : ℝ := 32 * ((Fintype.card n : ℝ) + 1) ^ 3
  set c := skConstAM 1 C K₀
  have hc1 : 1 ≤ c := one_le_skConstAM _ _ _
  obtain ⟨ε₀, hε₀, hε₀r, hsmall⟩ := exists_initialAccuracy_specialUnitary (n := n)
  obtain ⟨L₀, hnet⟩ := exists_isNet_of_dense hS hdense hε₀
  choose base hbaseS hbaseL hbaseε using hnet
  obtain ⟨decomp, hdecomp⟩ := (hasApproxCommProducts_specialUnitary (n := n)).exists_decomp
  refine ⟨base, decomp, fun cb cd => ?_⟩
  set a := Real.log (1 / (c ^ 2 * ε₀))
  have hx₀ : 0 < c ^ 2 * ε₀ := by positivity
  have ha : 0 < a := Real.log_pos (by rw [lt_one_div (by norm_num) hx₀]; simpa using hsmall)
  set A : ℝ := ((cb + L₀ + (cd + 6 * 1 + 3) : ℕ) : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  set K₁ : ℝ := L₀ * (1 / Real.log 2 ^ skExponent + 5 / a ^ skExponent)
  set K₂ : ℝ := A * (1 / Real.log 2 ^ skOpsExponent 1 + 3 / a ^ skOpsExponent 1)
  refine ⟨max K₁ K₂, fun ε hε hε2 => ?_⟩
  obtain ⟨k, hkε, hkb⟩ := exists_skDepth hc1 hε₀ hsmall hε (by linarith)
  refine ⟨k, fun U => ?_⟩
  have hℓ2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_one_div (by norm_num) hε]; linarith)
  have hℓ : 0 ≤ Real.log (1 / ε) := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hℓ2
  have hword := skRun_word base decomp cb cd k U
  refine ⟨?_, skRun_mat base decomp cb cd k U, ?_, ?_, ?_⟩
  · rw [hword]; exact isWord_skApproxM hS hbaseS decomp k U
  · rw [skRun_mat, hword]
    exact (norm_prod_skApproxM_sub_le_approx hbaseε (by positivity) (by positivity) hdecomp
      hε₀.le hε₀r hsmall.le k U).trans_lt hkε
  · rw [hword]
    have hlen : ((skApproxM base decomp k U).length : ℝ) ≤ (5 : ℝ) ^ k * L₀ := by
      exact_mod_cast length_skApproxM_le hbaseL decomp k U
    have h1 := hkb 5 (by norm_num)
    have h2 := one_add_mul_div_rpow_le (b := 5) ha (by norm_num) skExponent_pos.le hℓ2
    have hK : K₁ ≤ max K₁ K₂ := le_max_left _ _
    have hpow : 0 ≤ Real.log (1 / ε) ^ skExponent := Real.rpow_nonneg hℓ _
    calc ((skApproxM base decomp k U).length : ℝ) ≤ (5 : ℝ) ^ k * L₀ := hlen
      _ ≤ (1 + 5 * (Real.log (1 / ε) / a) ^ skExponent) * L₀ :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ ((1 / Real.log 2 ^ skExponent + 5 / a ^ skExponent) *
            Real.log (1 / ε) ^ skExponent) * L₀ :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = K₁ * Real.log (1 / ε) ^ skExponent := by simp only [K₁]; ring
      _ ≤ max K₁ K₂ * Real.log (1 / ε) ^ skExponent := mul_le_mul_of_nonneg_right hK hpow
  · have hops : ((skRun base decomp cb cd k U).ops : ℝ) ≤ A * (3 : ℝ) ^ k := by
      have := skRun_ops_le le_rfl hbaseL decomp cb cd k U
      simp only [A]
      exact_mod_cast this
    have h1 := hkb 3 (by norm_num)
    have h2 := one_add_mul_div_rpow_le (b := 3) ha (by norm_num) (skOpsExponent_nonneg 1) hℓ2
    have hK : K₂ ≤ max K₁ K₂ := le_max_right _ _
    have hpow : 0 ≤ Real.log (1 / ε) ^ skOpsExponent 1 := Real.rpow_nonneg hℓ _
    have he : Real.log 3 / Real.log (3 / 2) = skOpsExponent 1 := by
      simp only [skOpsExponent]; norm_num
    rw [he] at h1
    calc ((skRun base decomp cb cd k U).ops : ℝ) ≤ A * (3 : ℝ) ^ k := hops
      _ ≤ A * (1 + 3 * (Real.log (1 / ε) / a) ^ skOpsExponent 1) :=
          mul_le_mul_of_nonneg_left h1 hA
      _ ≤ A * ((1 / Real.log 2 ^ skOpsExponent 1 + 3 / a ^ skOpsExponent 1) *
            Real.log (1 / ε) ^ skOpsExponent 1) := mul_le_mul_of_nonneg_left h2 hA
      _ = K₂ * Real.log (1 / ε) ^ skOpsExponent 1 := by simp only [K₂]; ring
      _ ≤ max K₁ K₂ * Real.log (1 / ε) ^ skOpsExponent 1 := mul_le_mul_of_nonneg_right hK hpow

end Uniform

end SolovayKitaev
