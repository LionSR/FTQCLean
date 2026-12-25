/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuditQR

/-!
# Binary quadratic residue codes

Let `p` be an odd prime such that `2` is a square modulo `p` (that is, `p ≡ ±1 mod 8`), and let
`α` be a primitive `p`-th root of unity in a field `L ⊇ 𝔽₂`. The binary quadratic residue code
is the case `ℓ = 2` of `FTQCLean.Classical.Cyclic.QuditQR`, which proves its dimension
`(p + 1) / 2` and the square root bound: a codeword `c` of odd weight has `wt(c)² ≥ p`, and
`wt(c)² - wt(c) + 1 ≥ p` if `-1` is a non-square (`QuditQR.sq_le_hammingNorm`,
`QuditQR.add_le_sq`).

**Quantum QR codes** (`QR.exists_quantumQR`). For `p ≡ 7 mod 8`, `-1` is a non-square and `2` is a
square, so the qubit CSS code built from the dual of the quadratic residue code is a `[[p, 1, d]]`
code with `d² ≥ p`. Its nontrivial logical operators are the codewords of odd weight
(`QR.le_distance`). For `p = 23` it is the quantum Golay code `[[23, 1, 7]]`
(`QuantumGolay.exists_quantumGolay`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 16.
* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, *Quantum error correction via
  codes over GF(4)*, IEEE Trans. Inf. Theory 44 (1998), §V.
-/

open Polynomial Finset Module

namespace CyclicCode.QR

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] {α : L} [Algebra F2 L] {g : F2[X]}

/-- `∏_{r ∈ Q} (X - α^r)` has coefficients in `𝔽₂`. -/
theorem exists_lift [CharP L 2] (hα : α ^ p = 1) (hp2 : p ≠ 2) (h2 : IsSquare (2 : ZMod p)) :
    ∃ g : F2[X], g.map (algebraMap F2 L) = qrPoly p α :=
  QuditQR.exists_lift hα hp2.symm (by exact_mod_cast h2)

/-- The coordinate sum of a binary word is the parity of its weight. -/
theorem sum_eq_natCast_hammingNorm {ι : Type*} [Fintype ι] (c : ι → F2) :
    ∑ i, c i = (hammingNorm c : F2) := by
  rw [← sum_filter_ne_zero, sum_congr rfl fun i hi => F2.eq_one_of_ne_zero (mem_filter.1 hi).2,
    sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- A binary word with nonzero coordinate sum has odd weight. -/
theorem odd_of_sum_ne_zero {ι : Type*} [Fintype ι] {c : ι → F2} (h : ∑ i, c i ≠ 0) :
    Odd (hammingNorm c) :=
  ZMod.natCast_eq_one_iff_odd.1 (F2.eq_one_of_ne_zero (sum_eq_natCast_hammingNorm c ▸ h))

open QuditStabCode

/-- **Distance of quantum QR codes.** Every nontrivial logical operator is an odd-weight word
`c` of the quadratic residue code, so `wt(c)² - wt(c) + 1 ≥ p`. Hence the distance is at least
any `d` such that no odd `w < d` satisfies this. -/
theorem le_distance (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α)
    (hp8 : p % 8 = 7) {d : ℕ} (hd : ∀ w < d, Odd w → w ^ 2 + 1 < p + w) :
    (d : ℕ∞) ≤
      (ofCSS (QuditQR.dual_le_dual_dual hα hg (by omega : p % 4 = 3))).distance := by
  have hneg : ¬IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  refine QuditQR.le_distance_of_le_hammingNorm hα (by omega) hg (by omega) fun c hc hs => ?_
  by_contra hw
  exact (hd _ (not_le.1 hw) (odd_of_sum_ne_zero hs)).not_ge
    (QuditQR.add_le_sq hα (by omega) hneg hg hc hs)

/-- **Quantum quadratic residue codes.** For `p ≡ 7 mod 8`, the qubit CSS code with both check
codes the dual of the quadratic residue code has one logical qubit and distance `d` with
`d² ≥ p`. -/
theorem exists_quantum (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α)
    (hp8 : p % 8 = 7) :
    ∃ S : QuditStabCode 2 (ZMod p), S.numLogical = 1 ∧ (p : ℕ∞) ≤ S.distance ^ 2 := by
  refine ⟨_, QuditQR.numLogical_eq hα hg (by omega), ?_⟩
  have hd : ∀ D : ℕ, D ^ 2 < p →
      ((D + 1 : ℕ) : ℕ∞) ≤
        (ofCSS (QuditQR.dual_le_dual_dual hα hg (by omega : p % 4 = 3))).distance := by
    intro D hD
    refine le_distance hα hg hp8 fun w hw hodd => ?_
    have h1 : w ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 1 ≤ w := hodd.pos
    omega
  generalize (ofCSS (QuditQR.dual_le_dual_dual hα hg (by omega : p % 4 = 3))).distance = D at hd
  induction D using ENat.recTopCoe with
  | top => simp
  | coe D =>
    by_contra hlt
    have hD : D ^ 2 < p := by
      by_contra h'
      exact hlt (by exact_mod_cast not_lt.1 h')
    have := hd D hD
    have : D + 1 ≤ D := by exact_mod_cast this
    omega

/-- **Quantum quadratic residue codes** `[[p, 1, d]]` with `d² ≥ p` exist for every prime
`p ≡ 7 mod 8` (`p = 7, 23, 31, 47, 71, …`). -/
theorem exists_quantumQR (hp8 : p % 8 = 7) :
    ∃ S : QuditStabCode 2 (ZMod p), S.numLogical = 1 ∧ (p : ℕ∞) ≤ S.distance ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨α, hα⟩ := QuditQR.exists_primitive_root hp2.symm
  have h2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inr hp8)
  obtain ⟨g, hg⟩ := exists_lift hα.pow_eq_one hp2 h2
  exact exists_quantum hα hg hp8

end CyclicCode.QR
