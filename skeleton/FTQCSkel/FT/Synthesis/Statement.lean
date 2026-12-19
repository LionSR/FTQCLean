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

/-! ### Words with an even number of letters `R_{π/8}^{±1}` are exact -/

/-- Multiplying by an element of `ℤ[ω]` preserves the denominator exponent. -/
theorem HasDenom.smul_toC {U : Matrix (Fin 2) (Fin 2) ℂ} {k : ℕ} (z : ZOmega)
    (hU : HasDenom U k) : HasDenom (toC z • U) k := by
  obtain ⟨M, hM⟩ := hU
  exact ⟨fun i j => z * M i j, fun i j => by
    rw [Matrix.smul_apply, hM, smul_eq_mul, toC_mul, mul_div_assoc]⟩

/-- The conjugate transpose preserves the denominator exponent. -/
theorem HasDenom.conjTranspose {U : Matrix (Fin 2) (Fin 2) ℂ} {k : ℕ} (hU : HasDenom U k) :
    HasDenom Uᴴ k := by
  obtain ⟨M, hM⟩ := hU
  refine ⟨fun i j => ZOmega.conj (M j i), fun i j => ?_⟩
  rw [Matrix.conjTranspose_apply, hM, toC_conj, star_div₀, star_pow, Complex.star_def,
    star_sqrt2]

/-- `(e^{iπ/8})² = ω`. -/
theorem eighth_sq : eighth ^ 2 = zeta := by
  rw [eighth, sq, ← Complex.exp_add, zeta_eq_exp]
  congr 1
  push_cast
  ring

/-- `e^{iπ/8} ≠ 0`. -/
theorem eighth_ne_zero : eighth ≠ 0 := Complex.exp_ne_zero _

/-- The complex conjugate of `e^{iπ/8}` is its inverse. -/
theorem conj_eighth : (starRingEnd ℂ) eighth = eighth⁻¹ := by
  rw [eighth, ← Complex.exp_conj, ← Complex.exp_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg]

/-- `H' = -i H` has all entries in `(1/√2) ℤ[ω]`. -/
theorem hasDenom_su2H : HasDenom (ofF2 su2H) 1 := by
  have e : su2H = toC (-omega8 ^ 2) • toF2 (Gate.mat .H) := by
    rw [Gate.mat_H_eq_su2H, smul_smul, toC_neg, toC_omega8_pow, zeta_sq, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]
  rw [e]
  exact (by simpa using Gate.hasDenom .H : HasDenom (Gate.mat .H) 1).smul_toC _

/-- `e^{iπ/8} R_{π/8} = diag(1, ω)` has all entries in `ℤ[ω]`. -/
theorem hasDenom_eighth_smul_su2T : HasDenom (ofF2 (eighth • su2T)) 0 := by
  have e : ofF2 (eighth • su2T) = Gate.mat .T := Gate.mat_T_eq.symm
  rw [e]
  simpa using Gate.hasDenom .T

/-- `e^{iπ/8} R_{π/8}† = diag(ω, 1)` has all entries in `ℤ[ω]`. -/
theorem hasDenom_eighth_smul_star_su2T : HasDenom (ofF2 (eighth • star su2T)) 0 := by
  have e : eighth • star su2T = toC omega8 • star (eighth • su2T) := by
    rw [star_smul, smul_smul, toC_omega8, ← eighth_sq, Complex.star_def, conj_eighth, sq,
      mul_assoc, mul_inv_cancel₀ eighth_ne_zero, mul_one]
  rw [e]
  exact hasDenom_eighth_smul_su2T.conjTranspose.smul_toC omega8

/-- `H' ≠ R_{π/8}`: their `x`-coordinates `1/√2` and `0` differ. -/
theorem su2HSU_ne_su2TSU : su2HSU ≠ su2TSU := by
  intro h
  have h' : su2H = su2T := congrArg Subtype.val h
  rw [su2H_eq_su2OfAxis, su2T, rot_eq_rotAxis_ez, rotAxis] at h'
  have := (su2OfAxis_injective h').2.1
  simp [ez] at this

/-- `H' ≠ R_{π/8}†`: their `x`-coordinates `1/√2` and `0` differ. -/
theorem su2HSU_ne_inv_su2TSU : su2HSU ≠ su2TSU⁻¹ := by
  intro h
  have h' : su2H = star su2T := congrArg Subtype.val h
  rw [su2H_eq_su2OfAxis, su2T, rot_eq_rotAxis_ez, rotAxis, star_eq_conjTranspose,
    su2OfAxis_conjTranspose] at h'
  have := (su2OfAxis_injective h').2.1
  simp [ez] at this

/-- `R_{π/8} ≠ R_{π/8}†`: their `z`-coordinates `± sin (π/8)` differ. -/
theorem su2TSU_ne_inv : su2TSU ≠ su2TSU⁻¹ := by
  intro h
  have h' : su2T = star su2T := congrArg Subtype.val h
  rw [su2T, rot_eq_rotAxis_ez, rotAxis, star_eq_conjTranspose, su2OfAxis_conjTranspose] at h'
  have := (su2OfAxis_injective h').2.2.2
  have hs : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [show ez 2 = 1 by simp [ez], mul_one] at this
  linarith

/-- The product of a word over `{H', H'†, R_{π/8}, R_{π/8}†}` with `n` letters `R_{π/8}^{±1}`,
multiplied by `e^{iπn/8}`, has all entries in `(1/√2^k) ℤ[ω]`, `k` the length of the word. -/
theorem hasDenom_eighth_pow_smul_prod {l : List SU[F2]} (hl : IsWord cliffordTGateSet l) :
    HasDenom (ofF2 (eighth ^ (l.count su2TSU + l.count su2TSU⁻¹) •
      ((l.prod : SU[F2]) : Matrix F2 F2 ℂ))) l.length := by
  induction l with
  | nil =>
    simp only [List.count_nil, add_zero, pow_zero, one_smul, List.prod_nil,
      OneMemClass.coe_one, List.length_nil]
    exact hasDenom_one
  | cons g l ih =>
    have hg : g ∈ cliffordTGateSet := hl g List.mem_cons_self
    have hl' : IsWord cliffordTGateSet l := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have key : ∃ d e : ℕ, d ≤ 1 ∧
        (g :: l).count su2TSU + (g :: l).count su2TSU⁻¹ =
          e + (l.count su2TSU + l.count su2TSU⁻¹) ∧
        HasDenom (ofF2 (eighth ^ e • (g : Matrix F2 F2 ℂ))) d := by
      have h1 := su2HSU_ne_su2TSU
      have h2 := su2HSU_ne_inv_su2TSU
      have h3 := su2TSU_ne_inv
      simp only [cliffordTGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · refine ⟨1, 0, le_rfl, by simp [h1, h2], ?_⟩
        rw [pow_zero, one_smul]
        exact hasDenom_su2H
      · refine ⟨1, 0, le_rfl, by simp [h1, h2, inv_eq_iff_eq_inv], ?_⟩
        rw [pow_zero, one_smul]
        exact hasDenom_su2H.conjTranspose
      · refine ⟨0, 1, zero_le_one, by simp [h3]; ring, ?_⟩
        rw [pow_one]
        exact hasDenom_eighth_smul_su2T
      · refine ⟨0, 1, zero_le_one, by simp [Ne.symm h3]; ring, ?_⟩
        rw [pow_one]
        exact hasDenom_eighth_smul_star_su2T
    obtain ⟨d, e, hd, he, hD⟩ := key
    rw [he, pow_add, List.prod_cons, MulMemClass.coe_mul, ← smul_mul_smul_comm, ofF2_mul]
    exact (hD.mul (ih hl')).mono (by simp only [List.length_cons]; omega)

-- SKEL unit=g15.sy_statement size=M route=induction on the word, tracking the phase
/-- The product of a word over `{H', H'†, R_{π/8}, R_{π/8}†}` in which the letters `R_{π/8}`
and `R_{π/8}†` occur an even number of times in total has all entries in `(1/√2^k) ℤ[ω]`,
`k` the length of the word. -/
theorem hasDenom_prod_of_even {l : List SU[F2]} (hl : IsWord cliffordTGateSet l)
    (he : Even (l.count su2TSU + l.count su2TSU⁻¹)) :
    HasDenom (ofF2 ((l.prod : SU[F2]) : Matrix F2 F2 ℂ)) l.length := by
  obtain ⟨m, hm⟩ := he
  have h := (hasDenom_eighth_pow_smul_prod hl).smul_toC (omega8 ^ (7 * m))
  have hc : toC (omega8 ^ (7 * m)) * eighth ^ (m + m) = 1 := by
    rw [toC_omega8_pow, ← two_mul, pow_mul eighth, eighth_sq, ← pow_add,
      show 7 * m + m = 8 * m by ring, pow_mul, zeta_pow_eight, one_pow]
  rw [hm] at h
  change HasDenom (toC (omega8 ^ (7 * m)) • eighth ^ (m + m) •
    ((l.prod : SU[F2]) : Matrix F2 F2 ℂ)) l.length at h
  rwa [smul_smul, hc, one_smul] at h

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
