/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExactSynthesis
import FTQCLean.FT.SolovayKitaev.LowerBound

/-!
# Exact synthesis and the approximation problem of Theorem 15.2

This file connects exact synthesis (`FTQCLean.FT.ExactSynthesis`) with the gate set and the
nets of `FTQCLean.FT.SolovayKitaev`, and states what exact synthesis contributes to Gottesman's
Theorem 15.2 (Clifford + `R_{π/8}` approximates every `U ∈ SU(2)` within `δ` by `O(log 1/δ)`
gates).

1. **The book's gates.** `ω = e^{iπ/4}` (`zeta_eq_exp`); the letter `H` is `Qubit.hadamard`
   (`Gate.mat_H_eq_hadamard`) and the letter `T = diag(1, ω)` is `e^{iπ/8} R_{π/8}`
   (`Gate.mat_T_eq`). Hence every Clifford + T word is a global phase times a word over the
   gate set `{H', H'^†, R_{π/8}, R_{π/8}^†} ⊆ SU(2)` of the Solovay–Kitaev file, `H' = -i H`, nine
   times as long (`wordMat_eq_phase_smul`).

2. **Exact points of `SU(2)`.** A matrix of `SU(2)` with entries in `(1/√2^k) ℤ[ω]` is the product
   of a word over that gate set of length at most `216 k + 353`
   (`exists_su2Word_of_hasDenom`): exact synthesis gives a Clifford + T word, its phase `c`
   satisfies `c² = 1` by taking determinants, and `-1 = H'²`.

3. **Nets of exact points.** `IsExactNet k ε` says that the points of `SU(2)` with entries in
   `(1/√2^k) ℤ[ω]` form an `ε`-net of `SU(2)`. Such a net gives a net of Clifford + T words of
   length `216 k + 353` (`IsExactNet.isNet`). Two consequences:
   * **Counting** (`IsExactNet.log_le`): by the packing bound of
     `FTQCLean.FT.SolovayKitaev.LowerBound`, an exact `ε`-net needs denominator exponent
     `k ≥ (3 log (1/(16 ε)) / log 5 - 353) / 216`: the exact points of exponent `≤ k` have spacing
     at least `c · 5^{-72 k}`.
   * **Reduction of Theorem 15.2** (`isNet_log_of_exactNet`): if exact `ε`-nets exist with
     `k ≤ A log (1/ε) + B`, then every `U ∈ SU(2)` is within `ε` of a Clifford + T word of
     length `O(log 1/ε)`, which is the length statement of Theorem 15.2. The hypothesis is the
     number-theoretic input of the published proofs (Ross–Selinger approximate `z`-rotations by
     matrices `[[u, -v̄], [v, ū]]` with `u, v ∈ (1/√2^k) ℤ[ω]`, solving a norm equation in
     `ℤ[√2]`, and a general `U` is a product of three `z`-rotations and two Hadamards; see also
     Parzanchevski–Sarnak); it is not formalized here and is an explicit hypothesis.

The number-theoretic existence of exact nets with `k = O(log 1/ε)` and the classical running
time are the parts of Theorem 15.2 that remain unformalized; exact synthesis with its length
bounds and the transfer to words over the Solovay–Kitaev gate set are proved.

Sources: N. J. Ross, P. Selinger, *Optimal ancilla-free Clifford+T approximation of
z-rotations*, Quantum Inf. Comput. 16 (2016) 901–953 (`arXiv:1403.2975`); O. Parzanchevski,
P. Sarnak, *Super-Golden-Gates for PU(2)*, Adv. Math. 327 (2018) 869–901; V. Kliuchnikov,
D. Maslov, M. Mosca (`arXiv:1206.5236`); D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (2026 draft), Section 15.1.2, Theorem 15.2.

## Main definitions

* `CliffordTExact.Gate.phase`, `CliffordTExact.Gate.su2Word`, `CliffordTExact.su2Word`: the
  translation of Clifford + T words into words over `SolovayKitaev.cliffordTGateSet`.
* `CliffordTExact.IsExactNet k ε`: the exact points of denominator exponent `≤ k` form an
  `ε`-net of `SU(2)`.

## Main statements

* `CliffordTExact.zeta_eq_exp`, `CliffordTExact.Gate.mat_H_eq_hadamard`,
  `CliffordTExact.Gate.mat_T_eq`: the letters are the book's gates.
* `CliffordTExact.wordMat_eq_phase_smul`: Clifford + T words are phases times `SU(2)` words.
* `CliffordTExact.exists_su2Word_of_hasDenom`: exact synthesis in `SU(2)`.
* `CliffordTExact.IsExactNet.isNet`, `CliffordTExact.IsExactNet.log_le`,
  `CliffordTExact.isNet_log_of_exactNet`.
-/

open Matrix Universality SolovayKitaev
open scoped Matrix.Norms.L2Operator

namespace CliffordTExact

open ZOmega

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-! ### The book's gates -/

/-- `ω = e^{iπ/4}`. -/
theorem zeta_eq_exp : zeta = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  have hsq : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hpos]
    exact Real.sq_sqrt (by norm_num)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four, hsq, zeta, sqrt2]
  push_cast
  ring

/-- A matrix indexed by `Fin 2` as a matrix indexed by `F2 = ZMod 2`, the index type of
`FTQCLean.FT.Universality` (the two types are the same, but their instances differ). -/
def toF2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix F2 F2 ℂ := M

theorem sum_F2_two (f : F2 → ℂ) : ∑ x : F2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem toF2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : toF2 (A * B) = toF2 A * toF2 B := by
  ext i j
  change ∑ l : Fin 2, A i l * B l j = ∑ l : F2, A i l * B l j
  rw [Fin.sum_univ_two, sum_F2_two]
  rfl

theorem toF2_one : toF2 1 = 1 := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rfl

/-- A matrix indexed by `F2` as a matrix indexed by `Fin 2`. -/
def ofF2 (M : Matrix F2 F2 ℂ) : Matrix (Fin 2) (Fin 2) ℂ := M

theorem toF2_star (A : Matrix (Fin 2) (Fin 2) ℂ) : toF2 (star A) = star (toF2 A) := rfl

theorem ofF2_mem_unitaryGroup {M : Matrix F2 F2 ℂ} (hM : M ∈ unitaryGroup F2 ℂ) :
    ofF2 M ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  have h : toF2 (star (ofF2 M) * ofF2 M) = toF2 1 := by
    rw [toF2_mul, toF2_star, toF2_one]
    exact mem_unitaryGroup_iff'.1 hM
  exact h

theorem toF2_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : toF2 (c • A) = c • toF2 A := rfl

/-- The letter `H` is the book's Hadamard gate. -/
theorem Gate.mat_H_eq_hadamard : toF2 (Gate.mat .H) = Qubit.hadamard := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, mul_zero, mul_one,
      pow_zero, pow_one]
  · rfl
  · rfl
  · rfl
  · change -sqrt2⁻¹ = _
    rw [sqrt2, mul_neg_one]

/-- The letter `T = diag(1, ω)` is `e^{iπ/8} R_{π/8}`, the book's `π/8` gate up to a global
phase. -/
theorem Gate.mat_T_eq :
    toF2 (Gate.mat .T) = Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) • su2T := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [su2T, Qubit.rot, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      show (0 : F2).val = 0 from rfl]
    change (1 : ℂ) = _
    rw [← Complex.exp_add]
    norm_num
  · change (0 : ℂ) = _
    simp [su2T, Qubit.rot]
  · change (0 : ℂ) = _
    simp [su2T, Qubit.rot]
  · simp only [su2T, Qubit.rot, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      show (1 : F2).val = 1 from rfl]
    change zeta = _
    rw [← Complex.exp_add, zeta_eq_exp]
    congr 1
    push_cast
    ring

theorem Gate.mat_H_eq_su2H : toF2 (Gate.mat .H) = Complex.I • su2H := by
  rw [Gate.mat_H_eq_hadamard, su2H, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-! ### Clifford + T words as `SU(2)` words -/

/-- The phase `e^{iπ/8}`. -/
noncomputable def eighth : ℂ := Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)

/-- The global phase of a letter relative to its `SU(2)` word `Gate.su2Word`. -/
noncomputable def Gate.phase : Gate → ℂ
  | .H => Complex.I
  | .S => eighth ^ 2
  | .T => eighth
  | .W => (eighth ^ 2 * Complex.I) ^ 3

/-- A word over `{H', R_{π/8}} ⊆ SU(2)` for each letter: `S = T²` and `W = (S H)³`. -/
noncomputable def Gate.su2Word : Gate → List SU[F2]
  | .H => [su2HSU]
  | .S => [su2TSU, su2TSU]
  | .T => [su2TSU]
  | .W => [su2TSU, su2TSU, su2HSU, su2TSU, su2TSU, su2HSU, su2TSU, su2TSU, su2HSU]

theorem coe_su2HSU : ((su2HSU : SU[F2]) : Matrix F2 F2 ℂ) = su2H := rfl
theorem coe_su2TSU : ((su2TSU : SU[F2]) : Matrix F2 F2 ℂ) = su2T := rfl

theorem Gate.mat_eq_phase_smul (g : Gate) :
    toF2 g.mat = g.phase • (((g.su2Word.prod : SU[F2]) : Matrix F2 F2 ℂ)) := by
  have hT := Gate.mat_T_eq
  have hH := Gate.mat_H_eq_su2H
  have hS : toF2 (Gate.mat .S) = toF2 (Gate.mat .T) * toF2 (Gate.mat .T) := by
    rw [← toF2_mul, Gate.mat, Gate.mat, diagPhase_mul, ← sq, zeta_sq]
  cases g
  · simp only [Gate.su2Word, Gate.phase, List.prod_cons, List.prod_nil, mul_one, coe_su2HSU]
    exact hH
  · simp only [Gate.su2Word, Gate.phase, List.prod_cons, List.prod_nil, mul_one,
      MulMemClass.coe_mul, coe_su2TSU]
    rw [hS, hT, eighth, smul_mul_smul_comm, sq]
  · simp only [Gate.su2Word, Gate.phase, List.prod_cons, List.prod_nil, mul_one, coe_su2TSU]
    exact hT
  · have hW : toF2 (Gate.mat .W) = toF2 (Gate.mat .S) * toF2 (Gate.mat .H) *
        (toF2 (Gate.mat .S) * toF2 (Gate.mat .H) * (toF2 (Gate.mat .S) * toF2 (Gate.mat .H))) := by
      have := wordMat_SH_cube
      simp only [wordMat_cons, wordMat_nil, mul_one] at this
      rw [← this]
      simp only [toF2_mul, Matrix.mul_assoc]
    simp only [Gate.su2Word, Gate.phase, List.prod_cons, List.prod_nil, mul_one,
      MulMemClass.coe_mul, coe_su2TSU, coe_su2HSU]
    rw [hW, hS, hT, hH, ← eighth]
    simp only [smul_mul_smul_comm, Matrix.mul_assoc]
    congr 1
    ring

/-- The `SU(2)` word of a Clifford + T word. -/
noncomputable def su2Word (w : List Gate) : List SU[F2] :=
  w.flatMap Gate.su2Word

/-- The global phase of a Clifford + T word relative to its `SU(2)` word. -/
noncomputable def wordPhase (w : List Gate) : ℂ :=
  (w.map Gate.phase).prod

/-- **Clifford + T words are global phases times `SU(2)` words** over the Solovay–Kitaev gate
set. -/
theorem wordMat_eq_phase_smul (w : List Gate) :
    toF2 (wordMat w) = wordPhase w • (((su2Word w).prod : SU[F2]) : Matrix F2 F2 ℂ) := by
  induction w with
  | nil => simp [wordPhase, su2Word, toF2_one]
  | cons g w ih =>
    have h1 : su2Word (g :: w) = g.su2Word ++ su2Word w := by simp [su2Word]
    rw [h1, List.prod_append, MulMemClass.coe_mul, wordMat_cons, toF2_mul, ih,
      g.mat_eq_phase_smul, smul_mul_smul_comm]
    simp [wordPhase]

theorem isWord_su2Word (w : List Gate) : IsWord cliffordTGateSet (su2Word w) := by
  have key : ∀ g : Gate, ∀ x ∈ g.su2Word, x = su2HSU ∨ x = su2TSU := by
    intro g x hx
    cases g <;> simp [Gate.su2Word] at hx <;> tauto
  intro x hx
  simp only [su2Word, List.mem_flatMap] at hx
  obtain ⟨g, -, hg⟩ := hx
  rcases key g x hg with rfl | rfl <;> simp [cliffordTGateSet]

theorem length_su2Word_le (w : List Gate) : (su2Word w).length ≤ 9 * w.length := by
  induction w with
  | nil => simp [su2Word]
  | cons g w ih =>
    have h1 : su2Word (g :: w) = g.su2Word ++ su2Word w := by simp [su2Word]
    rw [h1, List.length_append, List.length_cons]
    cases g <;> simp [Gate.su2Word] <;> omega

/-- `-1 = H'²` in `SU(2)`. -/
theorem su2HSU_mul_self : ((su2HSU * su2HSU : SU[F2]) : Matrix F2 F2 ℂ) = -1 := by
  have hHH : toF2 (Gate.mat .H * Gate.mat .H) = 1 := by
    have := Gate.wordMat_inv_mul .H
    simp only [Gate.inv, wordMat_cons, wordMat_nil, mul_one] at this
    rw [this, toF2_one]
  rw [MulMemClass.coe_mul, coe_su2HSU, su2H, ← Gate.mat_H_eq_hadamard, smul_mul_smul_comm,
    ← toF2_mul, hHH, neg_mul_neg, Complex.I_mul_I, neg_one_smul]

/-- **Exact synthesis in `SU(2)`.** An element of `SU(2)` with all entries in
`(1/√2^k) ℤ[ω]` is the product of a word over `{H', H'^†, R_{π/8}, R_{π/8}^†}` of length at most
`216 k + 353`. -/
theorem exists_su2Word_of_hasDenom {U : SU[F2]} {k : ℕ}
    (hk : HasDenom (ofF2 (U : Matrix F2 F2 ℂ)) k) :
    ∃ l : List SU[F2], IsWord cliffordTGateSet l ∧ l.length ≤ 216 * k + 353 ∧ l.prod = U := by
  obtain ⟨w, hw, -, hlen⟩ := exists_word_of_hasDenom (ofF2_mem_unitaryGroup U.property.1) hk
  have heq := wordMat_eq_phase_smul w
  rw [hw] at heq
  change (U : Matrix F2 F2 ℂ) = _ at heq
  set P := (su2Word w).prod
  set c := wordPhase w
  -- the phase squares to one
  have hc : c ^ 2 = 1 := by
    have h1 := congrArg Matrix.det heq
    rw [Matrix.det_smul, (Matrix.mem_specialUnitaryGroup_iff.1 U.property).2,
      (Matrix.mem_specialUnitaryGroup_iff.1 P.property).2, ZMod.card, mul_one] at h1
    exact h1.symm
  have hlen' := length_su2Word_le w
  rcases sq_eq_one_iff.1 hc with h | h
  · refine ⟨su2Word w, isWord_su2Word w, by omega, ?_⟩
    apply Subtype.ext
    change (P : Matrix F2 F2 ℂ) = U
    rw [heq, h, one_smul]
  · refine ⟨[su2HSU, su2HSU] ++ su2Word w, ?_, by simp; omega, ?_⟩
    · refine IsWord.append ?_ (isWord_su2Word w)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
      subst hx
      simp [cliffordTGateSet]
    · apply Subtype.ext
      rw [List.prod_append, MulMemClass.coe_mul]
      change ((([su2HSU, su2HSU] : List SU[F2]).prod : SU[F2]) : Matrix F2 F2 ℂ) * P = U
      rw [show ([su2HSU, su2HSU] : List SU[F2]).prod = su2HSU * su2HSU by simp,
        su2HSU_mul_self, heq, h, neg_one_smul, neg_one_mul]

/-! ### Nets of exact points -/

/-- The points of `SU(2)` with all entries in `(1/√2^k) ℤ[ω]` form an `ε`-net of `SU(2)`. -/
def IsExactNet (k : ℕ) (ε : ℝ) : Prop :=
  ∀ V : SU[F2], ∃ U : SU[F2], HasDenom (ofF2 (U : Matrix F2 F2 ℂ)) k ∧
    ‖(U : Matrix F2 F2 ℂ) - V‖ ≤ ε

/-- An exact `ε`-net of denominator exponent `k` gives an `ε`-net of Clifford + T words of
length `216 k + 353`. -/
theorem IsExactNet.isNet {k : ℕ} {ε : ℝ} (h : IsExactNet k ε) :
    IsNet cliffordTGateSet (216 * k + 353) ε := by
  intro V
  obtain ⟨U, hU, hUV⟩ := h V
  obtain ⟨l, hl, hlen, hprod⟩ := exists_su2Word_of_hasDenom hU
  exact ⟨l, hl, hlen, by rw [hprod]; exact hUV⟩

/-- **Counting**: an exact `ε`-net needs denominator exponent `k` with
`3 log (1/(16 ε)) ≤ (216 k + 353) log 5`. -/
theorem IsExactNet.log_le {k : ℕ} {ε : ℝ} (h : IsExactNet k ε) (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 8) : 3 * Real.log (1 / (16 * ε)) ≤ (216 * k + 353) * Real.log 5 := by
  have := cliffordT_three_log_le h.isNet hε hε8
  exact_mod_cast this

/-- **Theorem 15.2 from exact nets.** If exact `ε`-nets exist with denominator exponent
`k ≤ A log (1/ε) + B` for all `0 < ε ≤ 1/2`, then every `U ∈ SU(2)` is within `ε` of a word over
`{H', H'^†, R_{π/8}, R_{π/8}^†}` of length at most `216 (A log (1/ε) + B) + 353`. -/
theorem isNet_log_of_exactNet {A B : ℝ}
    (hnet : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k : ℕ, (k : ℝ) ≤ A * Real.log (1 / ε) + B ∧
      IsExactNet k ε)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ L : ℕ, (L : ℝ) ≤ 216 * (A * Real.log (1 / ε) + B) + 353 ∧
      IsNet cliffordTGateSet L ε := by
  obtain ⟨k, hk, h⟩ := hnet ε hε hε2
  refine ⟨216 * k + 353, ?_, h.isNet⟩
  push_cast
  linarith

end CliffordTExact
