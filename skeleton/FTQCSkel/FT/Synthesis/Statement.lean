/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Synthesis.NormEquation
import FTQCLean.FT.ExactSynthesis.ZRotation

/-!
# Theorem 15.2: the length clause and the number-theoretic statement it is equivalent to

Gottesman's Theorem 15.2 (Section 15.1.2) states, for the gate set of one-qubit Clifford gates
and `R_{π/8}`: (i) every `U ∈ SU(2)` is within `δ` of a circuit of size `O(log 1/δ)`; (ii) the
circuit can be found classically in time `O(polylog (1/δ))`. The book gives no proof.

* `CliffordTLogApprox` is clause (i), in the form of `SolovayKitaev.solovayKitaev_cliffordT`
  with the exponent `1`: words over `{H', H'†, R_{π/8}, R_{π/8}†}` (a one-qubit Clifford gate
  is a word of bounded length in these letters), accuracy `0 < ε ≤ 1/2` (the bound
  `K log (1/ε)` is an asymptotic statement as `ε → 0`).
* `cliffordTLogApprox_iff`: clause (i) is **equivalent** to the solvability statement
  `∃ A B, NormEquationHyp A B` on the norm equation `|t|² = 2^k - |u|²` over `ℤ[ω]`.
* `PrimeCandidateHyp A B` is the form of that statement used by the Ross–Selinger algorithm
  (`arXiv:1403.2975`): for every angle and accuracy some candidate `u` at an exponent
  `k ≤ A log (1/ε) + B` has `ξ = 2^k - |u|²` of prime norm `p ≡ 1 (mod 8)`. It implies
  `NormEquationHyp A B` by `ZOmega.exists_normSq_eq_of_norm_prime`, hence clause (i)
  (`cliffordTLogApprox_of_primeCandidateHyp`).

**Status of the hypothesis.** `PrimeCandidateHyp` is a statement on the distribution of primes
of `ℤ[√2]` in the regions of the grid problem; it is a hypothesis of the theorems of this
file, not a theorem. Clause (i) itself is equivalent to `∃ A B, NormEquationHyp A B`; no proof
of either statement is formalized.
-/

open Matrix Universality SolovayKitaev
open scoped Matrix.Norms.L2Operator

namespace CliffordTExact

open ZOmega GridProblem

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- **Clause (i) of Theorem 15.2**: there is a constant `K` such that every `U ∈ SU(2)` is
within `ε` of the product of a word over `{H', H'†, R_{π/8}, R_{π/8}†}` of length at most
`K log (1/ε)`, for every `0 < ε ≤ 1/2`. -/
def CliffordTLogApprox : Prop :=
  ∃ K : ℝ, ∀ (U : SU[F2]) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∃ l : List SU[F2], IsWord cliffordTGateSet l ∧
      ‖((l.prod : SU[F2]) : Matrix F2 F2 ℂ) - U‖ < ε ∧
      (l.length : ℝ) ≤ K * Real.log (1 / ε)

/-- Clause (i) of Theorem 15.2 from the norm-equation hypothesis. -/
theorem cliffordTLogApprox_of_normEquationHyp {A B : ℝ} (h : NormEquationHyp A B) :
    CliffordTLogApprox := by
  set c₁ : ℝ := 648 * A
  set c₂ : ℝ := 648 * A * Real.log 2 + 216 * (3 * (A * Real.log 3 + B) + 2) + 353
  refine ⟨|c₁| + |c₂| / Real.log 2, fun U ε hε hε2 => ?_⟩
  obtain ⟨L, hL, hnet⟩ := isNet_log_of_normEquationHyp h (half_pos hε) (by linarith)
  obtain ⟨l, hl, hlen, hdist⟩ := hnet U
  refine ⟨l, hl, by linarith, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hsplit : Real.log (1 / (ε / 2)) = Real.log 2 + Real.log (1 / ε) := by
    rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp, Real.log_mul (by norm_num) (by positivity)]
  rw [hsplit] at hL
  set x := Real.log (1 / ε)
  have h1 : c₁ * x ≤ |c₁| * x := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h2 : c₂ ≤ |c₂| / Real.log 2 * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    calc c₂ * Real.log 2 ≤ |c₂| * Real.log 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hlog2.le
      _ ≤ |c₂| * x := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hlen' : (l.length : ℝ) ≤ L := by exact_mod_cast hlen
  have hc : (216 * (3 * A * (Real.log 2 + x) + (3 * (A * Real.log 3 + B) + 2)) + 353 : ℝ) =
      c₁ * x + c₂ := by ring
  rw [add_mul]
  linarith

-- SKEL unit=g15.sy_statement size=M route=induction on the word, tracking the phase
/-- The product of a word over `{H', H'†, R_{π/8}, R_{π/8}†}` in which the letters `R_{π/8}`
and `R_{π/8}†` occur an even number of times in total has all entries in `(1/√2^k) ℤ[ω]`,
`k` the length of the word. -/
theorem hasDenom_prod_of_even {l : List SU[F2]} (hl : IsWord cliffordTGateSet l)
    (he : Even (l.count su2TSU + l.count su2TSU⁻¹)) :
    HasDenom (ofF2 ((l.prod : SU[F2]) : Matrix F2 F2 ℂ)) l.length := by
  sorry

-- SKEL unit=g15.sy_statement size=M route=parity argument, exists_normEquationHyp_iff
/-- Clause (i) of Theorem 15.2 implies the norm-equation hypothesis for some constants. -/
theorem exists_normEquationHyp_of_cliffordTLogApprox (h : CliffordTLogApprox) :
    ∃ A B : ℝ, NormEquationHyp A B := by
  sorry

/-- **Clause (i) of Theorem 15.2 is equivalent to the solvability of the norm equation** for
candidates at exponents `O(log 1/ε)`. -/
theorem cliffordTLogApprox_iff : CliffordTLogApprox ↔ ∃ A B : ℝ, NormEquationHyp A B :=
  ⟨exists_normEquationHyp_of_cliffordTLogApprox,
    fun ⟨_, _, h⟩ => cliffordTLogApprox_of_normEquationHyp h⟩

/-- **The prime-candidate hypothesis** (the hypothesis under which the Ross–Selinger algorithm
succeeds): for every rotation angle `θ` and `0 < ε ≤ 1/2` there are an exponent
`k ≤ A log (1/ε) + B` and a candidate `u` for `R_z(θ)` within `ε` such that
`2^k - |u|² = a + b√2` has norm `a² - 2b²` a rational prime `p ≡ 1 (mod 8)`. -/
def PrimeCandidateHyp (A B : ℝ) : Prop :=
  ∀ θ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k : ℕ, (k : ℝ) ≤ A * Real.log (1 / ε) + B ∧
    ∃ (u : ZOmega) (a b : ℤ) (p : ℕ), IsRzCandidate (rzPhase θ) ε k u ∧
      2 ^ k - normSq u = ofRI a b 0 0 ∧ a ^ 2 - 2 * b ^ 2 = p ∧ p.Prime ∧ p % 8 = 1

/-- If `|v| ≤ √2^k`, the real part of `2^k - |v|²` is nonnegative. -/
theorem re_toC_two_pow_sub_normSq_nonneg {k : ℕ} {v : ZOmega}
    (hv : ‖toC v‖ ≤ Real.sqrt 2 ^ k) : 0 ≤ (toC (2 ^ k - normSq v)).re := by
  have h2 : toC ((2 : ZOmega) ^ k) = ((2 ^ k : ℝ) : ℂ) := by
    rw [toC_pow, show toC 2 = 2 from toC_natCast 2]
    push_cast
    rfl
  rw [toC_sub, h2, toC_normSq_eq, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, ← sqrt_two_pow_sq k]
  exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hv 2)

/-- For a candidate `u`, the element `2^k - |u|² = a + b√2` is doubly nonnegative; if its
norm `a² - 2b²` is positive then `a > 0`. -/
theorem pos_of_isRzCandidate {c : ℂ} {ε : ℝ} {k : ℕ} {u : ZOmega} {a b : ℤ}
    (hu : IsRzCandidate c ε k u) (h : 2 ^ k - normSq u = ofRI a b 0 0)
    (hN : 0 < a ^ 2 - 2 * b ^ 2) : 0 < a := by
  have h1 := re_toC_two_pow_sub_normSq_nonneg hu.1
  have h2 := re_toC_two_pow_sub_normSq_nonneg hu.2.1
  rw [h, toC_ofRI] at h1
  rw [← bul_normSq, ← bul_two_pow, ← bul_sub, h, toC_bul_ofRI] at h2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at h1 h2
  have ha : (0 : ℝ) ≤ a := by linarith
  rcases (show 0 ≤ a by exact_mod_cast ha).lt_or_eq with ha | ha
  · exact ha
  · rw [← ha] at hN
    nlinarith [sq_nonneg b]

/-- The prime-candidate hypothesis implies the norm-equation hypothesis with the same
constants. -/
theorem normEquationHyp_of_primeCandidateHyp {A B : ℝ} (h : PrimeCandidateHyp A B) :
    NormEquationHyp A B := by
  intro θ ε hε hε2
  obtain ⟨k, hk, u, a, b, p, hu, hξ, hN, hp, h8⟩ := h θ ε hε hε2
  have ha : 0 < a := pos_of_isRzCandidate hu hξ (by rw [hN]; exact_mod_cast hp.pos)
  obtain ⟨t, ht⟩ := exists_normSq_eq_of_norm_prime hp h8 hN ha
  exact ⟨k, hk, u, t, hu, by rw [ht, ← hξ]; ring⟩

/-- **Theorem 15.2, clause (i), under the prime-candidate hypothesis**: every `U ∈ SU(2)` is
within `ε` of a word over `{H', H'†, R_{π/8}, R_{π/8}†}` of length `O(log 1/ε)`. -/
theorem cliffordTLogApprox_of_primeCandidateHyp {A B : ℝ} (h : PrimeCandidateHyp A B) :
    CliffordTLogApprox :=
  cliffordTLogApprox_of_normEquationHyp (normEquationHyp_of_primeCandidateHyp h)

end CliffordTExact
