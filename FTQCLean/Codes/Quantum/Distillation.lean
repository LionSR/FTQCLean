/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation.MagicFactories
import FTQCLean.Codes.Quantum.Distillation.MagicTwirl
import FTQCLean.Stabilizer.Hilbert.Encoder

/-!
# Magic-state distillation: exact error analysis

This file completes the analysis of magic-state distillation in Gottesman, Section 13.5: the full
(post-twirl) error analysis of 15-to-1 distillation, the Bravyi–Kitaev 5-to-1 distillation of face
magic states with the five-qubit code at the level of density matrices, and the error bookkeeping
of iterated (encoded) distillation.

1. **Exact 15-to-1 analysis** (Protocols 13.2 and 13.3). The `X`-syndrome generating function of
   `QRM15` is computed by a character sum over `𝔽₂⁴` (the MacWilliams identity for the `[15, 11]`
   Hamming code and its dual simplex code): for independent `Z` errors of rate `ε`, with
   `λ = 1 - 2ε`, the acceptance probability is `(1 + 15 λ⁸)/16`, the accepted logical error
   weight is `(1 + 15 λ⁸ - 15 λ⁷ - λ¹⁵)/32`, and the output error is
   `ε_out = (1 - 15 λ⁷ + 15 λ⁸ - λ¹⁵) / (2 (1 + 15 λ⁸))`, with `ε_out / ε³ → 35`. One round
   lowers the error exactly when `u⁶ + u⁵ + u⁴ - 14 u³ + u² + u + 1 < 0` for `u = λ²`; this holds
   for all `0 < ε ≤ 1/8` and fails for `1/4 ≤ ε < 1/2`.
2. **The twirled input is the independent `Z`-error model** (Section 13.5.2). After the `T`-type
   twirl of `FTQCLean.Codes.Quantum.Distillation.MagicTwirl`, `n` copies of any state with fidelity
   `1 - ε` form the density matrix `∑_Φ faultWeight ε Φ · Z_Φ |T⟩⟨T|^{⊗ n} Z_Φ`, the input model of
   `QRM15.acceptProb` and `QRM15.logicalZErrProb`.
3. **Pauli expectations in product states.** The matrix of `i^k X^x Z^z` is `i^k ⨂ X^x Z^z`, so the
   expectation of a Pauli operator in `⨂ ½ (1 + cⱼ (X + Y + Z))` is `±∏_{j ∈ supp} cⱼ`
   (Gottesman, eq. (13.34)).
4. **The five-qubit projector** (eqs. (13.35)–(13.37)). `Π₅ = 2⁻⁴ ∑_{M ∈ S} M` over the sixteen
   stabilizers, all with sign `+1`; `tr (ρ Π₅) = (1 + 3 e₄(c))/16` and, for the transversal
   logical operators `X̄, Ȳ, Z̄`, `tr (ρ L̄ Π₅) = (6 e₅(c) - e₃(c))/16`, where `eₖ` are elementary
   symmetric polynomials. A single wrong input is always rejected (eq. (13.42)).
5. **Protocol 13.5** (Bravyi–Kitaev 5-to-1 distillation). Twirl by `{1, R, R²}`, project five
   copies onto the five-qubit code, decode with the encoder of the logical frame
   `(XXXXX, ZZZZZ)`, apply `Y H`. For any input of fidelity `1 - ε` the unnormalized output is
   exactly `p_acc ((1 - ε_out) |R+⟩⟨R+| + ε_out |R-⟩⟨R-|)` with `p_acc = (3 + 5 λ⁴)/48` and
   `ε_out = (3 - 10 λ³ + 5 λ⁴ + 2 λ⁵)/(2 (3 + 5 λ⁴))`, equal to the Bravyi–Kitaev binomial form
   `(ε⁵ + 5 ε² (1 - ε)³) / ((1 - ε)⁵ + 5 ε² (1 - ε)³ + 5 ε³ (1 - ε)² + ε⁵)`.
6. **The 5-to-1 error polynomial.** `ε_out / ε² → 5`, and for `0 < ε < 1/2` one round lowers the
   error exactly when `ε < (7 - √21)/14 ≈ 0.173`.
7. **Iterated and encoded distillation** (Protocol 13.4, step 8). For `r` nested rounds of a CSS
   code whose undetected logical `Z` errors have weight at least `d`, an accepted bad output needs
   at least `d ^ r` bad inputs, and a weight-`d` logical operator attains this; for `QRM15` two
   rounds detect any eight bad states among `15²` and nine can fail. For independent input
   errors the post-selected output error of `r` nested 15-to-1 rounds is exactly
   `distill15Err ε r`; this is bookkeeping at the logical level, so it holds verbatim when the
   magic states are encoded in an outer code and the Clifford operations are its ideal gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.5 (Protocols 13.2–13.5, Theorem 13.6, eqs. (13.20)–(13.42), Fig. 13.8,
pp. 237–244); S. Bravyi and A. Kitaev, PRA 71, 022316 (2005), `quant-ph/0403025`.

## Main definitions

* `QRM15.chi`: the sign characters of `𝔽₂⁴`.
* `Distillation.zOn`: `Z` on a fault set.
* `FaceDistillation.faceFactor`, `FaceDistillation.numY`, `FaceDistillation.hsign`: expectation
  values of Pauli operators in face states.
* `FaceDistillation.stabElt`, `FaceDistillation.logicalOp`: the sixteen stabilizers and the
  transversal logical operators of the five-qubit code `FiveQubit513.cyclic`.
* `FaceDistillation.toQubit`, `FaceDistillation.corrYH`: the decoded qubit and the correction
  `Y H`.
* `FaceDistillation.acc5`, `FaceDistillation.err5`, `FaceDistillation.protocol135Output`: the
  acceptance probability, output error, and output of Protocol 13.5.
* `Distillation.Outcome`, `Distillation.combine`, `Distillation.treeStatus`,
  `Distillation.treeProb`: iterated distillation trees.

## Main statements

* `QRM15.sum_accepted_pow`, `QRM15.acceptProb_eq`, `QRM15.logicalZErrProb_eq`,
  `Distillation.distill15Step_eq`, `Distillation.tendsto_distill15Step_div_cube`,
  `Distillation.distill15Step_lt_iff`, `Distillation.distill15Step_lt_self`,
  `Distillation.lt_distill15Step`: exact 15-to-1 analysis.
* `Distillation.piKron_mix_eq_sum`, `Distillation.piKron_twirlT_eq_sum`,
  `Distillation.toMatrix_ofZ_indicator`: the twirled input is the independent `Z`-error model.
* `FaceDistillation.toMatrix_eq_smul_piKron`,
  `FaceDistillation.trace_piKron_faceState_mul_toMatrix`: Pauli expectations in product states.
* `FaceDistillation.projector_cyclic`, `FaceDistillation.hsign_stabElt`,
  `FaceDistillation.trace_piKron_faceState_mul_projector`,
  `FaceDistillation.trace_piKron_faceState_mul_logical`,
  `FaceDistillation.trace_perfect_mul_projector`,
  `FaceDistillation.trace_oneError_mul_projector`: the five-qubit projector.
* `FaceDistillation.trace_toMatrix_mul_decode`, `FaceDistillation.decode_faceState`: decoding.
* `FaceDistillation.protocol135Output_eq`, `FaceDistillation.trace_protocol135Output`,
  `FaceDistillation.fidelity_protocol135Output`: Protocol 13.5.
* `FaceDistillation.acc5_eq_binomial`, `FaceDistillation.err5_eq_binomial`,
  `FaceDistillation.tendsto_err5_div_sq`, `FaceDistillation.err5_lt_self_iff_lt_threshold`: the
  5-to-1 error polynomial and threshold.
* `Distillation.pow_le_card_of_treeStatus_eq_bad`, `Distillation.treeStatus_support_pow`,
  `Distillation.qrm15_tree_threshold`, `Distillation.treeProb_succ`,
  `Distillation.treeError_eq_distill15Err`: iterated (encoded) distillation.
-/

open Finset Matrix

attribute [local simp] F2.add_self ZMod.val_one

namespace QRM15

/-! ### Part 1: Exact 15-to-1 acceptance and output error (Protocols 13.2 and 13.3) -/

/-- The sign character `(-1)^(a · v)` of `𝔽₂⁴`. -/
def chi (a v : Fin 4 → ZMod 2) : ℝ := if a ⬝ᵥ v = 0 then 1 else -1

theorem chi_add (a v w : Fin 4 → ZMod 2) : chi a (v + w) = chi a v * chi a w := by
  unfold chi
  rw [dotProduct_add]
  rcases F2.eq_zero_or_eq_one (a ⬝ᵥ v) with h | h <;>
    rcases F2.eq_zero_or_eq_one (a ⬝ᵥ w) with h' | h' <;> simp [h, h']

theorem chi_zero_right (a : Fin 4 → ZMod 2) : chi a 0 = 1 := by simp [chi]

theorem chi_sum (a : Fin 4 → ZMod 2) (Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) :
    chi a (∑ q ∈ Φ, q.val) = ∏ q ∈ Φ, chi a q.val := by
  classical
  induction Φ using Finset.induction_on with
  | empty => simp [chi_zero_right]
  | insert q Φ hq ih => rw [Finset.sum_insert hq, Finset.prod_insert hq, chi_add, ih]

private theorem card_dot_ne_zero :
    ∀ v : Fin 4 → ZMod 2, v ≠ 0 →
      #{a : Fin 4 → ZMod 2 | a ⬝ᵥ v = 0} = 8 ∧ #{a : Fin 4 → ZMod 2 | ¬ a ⬝ᵥ v = 0} = 8 := by
  decide +kernel

/-- Orthogonality of the characters of `𝔽₂⁴`: `∑ₐ (-1)^(a · v) = 16 [v = 0]`. -/
theorem sum_chi (v : Fin 4 → ZMod 2) : ∑ a, chi a v = if v = 0 then 16 else 0 := by
  unfold chi
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨h1, h2⟩ := card_dot_ne_zero v hv
    rw [h1, h2]
    norm_num

private theorem card_q_dot_ne_zero :
    ∀ a : Fin 4 → ZMod 2,
      #{q : {x : Fin 4 → ZMod 2 // x ≠ 0} | ¬ a ⬝ᵥ q.val = 0} = if a = 0 then 0 else 8 := by
  decide +kernel

/-- The product `∏_q (y + (-1)^(a · q) x)` over the fifteen nonzero `q ∈ 𝔽₂⁴`: the simplex code
`C_X` has one word of weight `0` and fifteen of weight `8`. -/
theorem prod_chi (x y : ℝ) (a : Fin 4 → ZMod 2) :
    ∏ q : {x : Fin 4 → ZMod 2 // x ≠ 0}, (chi a q.val * x + y) =
      if a = 0 then (x + y) ^ 15 else (x + y) ^ 7 * (y - x) ^ 8 := by
  have h : ∀ q : {x : Fin 4 → ZMod 2 // x ≠ 0},
      chi a q.val * x + y = if ¬ a ⬝ᵥ q.val = 0 then y - x else x + y := by
    intro q
    unfold chi
    split_ifs <;> ring
  rw [Finset.prod_congr rfl fun q _ => h q, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, card_q_dot_ne_zero a]
  have hc : #{q : {x : Fin 4 → ZMod 2 // x ≠ 0} | ¬¬ a ⬝ᵥ q.val = 0} =
      15 - #{q : {x : Fin 4 → ZMod 2 // x ≠ 0} | ¬ a ⬝ᵥ q.val = 0} := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun q : {x : Fin 4 → ZMod 2 // x ≠ 0} => ¬ a ⬝ᵥ q.val = 0)
    rw [Finset.card_univ, card] at this
    omega
  rw [hc, card_q_dot_ne_zero a]
  split_ifs <;> ring

open Classical in
/-- **The `X`-syndrome generating function of `QRM15`** (MacWilliams identity for the
`[15, 11]` Hamming code and its dual simplex code): summing `x ^ |Φ| y ^ (15 - |Φ|)` over the
`Z`-fault sets `Φ` with trivial `X` syndrome gives `((x + y)^15 + 15 (x + y)^7 (y - x)^8) / 16`. -/
theorem sum_accepted_pow (x y : ℝ) :
    ∑ Φ with F2.indicator Φ ∈ QRM15.C_X.dual, x ^ #Φ * y ^ (15 - #Φ) =
      ((x + y) ^ 15 + 15 * (x + y) ^ 7 * (y - x) ^ 8) / 16 := by
  classical
  have hind : ∀ Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0},
      (if F2.indicator Φ ∈ QRM15.C_X.dual then (1 : ℝ) else 0) =
        16⁻¹ * ∑ a, ∏ q ∈ Φ, chi a q.val := by
    intro Φ
    simp_rw [← chi_sum]
    rw [sum_chi, indicator_mem_dual_C_X_iff]
    split_ifs <;> norm_num
  have hterm : ∀ Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}, ∀ a : Fin 4 → ZMod 2,
      (∏ q ∈ Φ, chi a q.val) * (x ^ #Φ * y ^ (15 - #Φ)) =
        (∏ q ∈ Φ, chi a q.val * x) * ∏ q ∈ Φᶜ, y := by
    intro Φ a
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_compl, card]
    ring
  rw [Finset.sum_filter]
  calc ∑ Φ, (if F2.indicator Φ ∈ QRM15.C_X.dual then x ^ #Φ * y ^ (15 - #Φ) else 0)
      = ∑ Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0},
          16⁻¹ * ∑ a, (∏ q ∈ Φ, chi a q.val) * (x ^ #Φ * y ^ (15 - #Φ)) := by
        refine Finset.sum_congr rfl fun Φ _ => ?_
        rw [← Finset.sum_mul, ← mul_assoc, ← hind Φ]
        split_ifs <;> ring
    _ = 16⁻¹ * ∑ a, ∏ q : {x : Fin 4 → ZMod 2 // x ≠ 0}, (chi a q.val * x + y) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine congrArg (16⁻¹ * ·) (Finset.sum_congr rfl fun a _ => ?_)
        rw [Finset.prod_add, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun Φ _ => ?_
        rw [hterm, Finset.compl_eq_univ_sdiff]
    _ = ((x + y) ^ 15 + 15 * (x + y) ^ 7 * (y - x) ^ 8) / 16 := by
        simp_rw [prod_chi]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
        have h15 : #{a : Fin 4 → ZMod 2 | ¬ a = 0} = 15 := by decide +kernel
        rw [h15]
        simp
        ring

open Classical in
/-- **Exact acceptance probability of 15-to-1 distillation** (Bravyi–Kitaev 2005; Gottesman,
Protocols 13.2–13.3): for independent `Z` errors of rate `ε` the `X`-syndrome is trivial with
probability `(1 + 15 (1 - 2ε)^8) / 16`. -/
theorem acceptProb_eq (ε : ℝ) : QRM15.acceptProb ε = (1 + 15 * (1 - 2 * ε) ^ 8) / 16 := by
  classical
  have h := sum_accepted_pow ε (1 - ε)
  rw [acceptProb]
  simp_rw [faultWeight_eq_pow,
    show Fintype.card {x : Fin 4 → ZMod 2 // x ≠ 0} = 15 by decide +kernel]
  rw [h]
  ring

/-- For an accepted fault set, the logical `Z` error is present exactly when the number of
faults is odd. -/
theorem notMem_C_Z_iff_odd {Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}}
    (hΦ : F2.indicator Φ ∈ QRM15.C_X.dual) : F2.indicator Φ ∉ QRM15.C_Z ↔ Odd #Φ := by
  constructor
  · intro h
    simpa using odd_hammingNorm_logicalZ hΦ h
  · intro hodd hmem
    have := even_hammingNorm_C_Z hmem
    rw [F2.hammingNorm_indicator] at this
    exact Nat.not_even_iff_odd.2 hodd this

open Classical in
/-- **Exact logical error weight of 15-to-1 distillation** (Bravyi–Kitaev 2005): the probability
of an accepted logical `Z` error is
`(1 + 15 (1 - 2ε)^8 - 15 (1 - 2ε)^7 - (1 - 2ε)^15) / 32`. -/
theorem logicalZErrProb_eq (ε : ℝ) :
    QRM15.logicalZErrProb ε =
      (1 + 15 * (1 - 2 * ε) ^ 8 - 15 * (1 - 2 * ε) ^ 7 - (1 - 2 * ε) ^ 15) / 32 := by
  classical
  have hacc := sum_accepted_pow ε (1 - ε)
  have hsgn := sum_accepted_pow (-ε) (1 - ε)
  have hsplit : ∀ x y : ℝ,
      ∑ Φ with F2.indicator Φ ∈ QRM15.C_X.dual, x ^ #Φ * y ^ (15 - #Φ) =
        ∑ Φ with F2.indicator Φ ∈ QRM15.C_X.dual ∧ F2.indicator Φ ∉ QRM15.C_Z,
            x ^ #Φ * y ^ (15 - #Φ) +
          ∑ Φ with F2.indicator Φ ∈ QRM15.C_X.dual ∧ ¬ F2.indicator Φ ∉ QRM15.C_Z,
            x ^ #Φ * y ^ (15 - #Φ) := by
    intro x y
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun Φ => F2.indicator Φ ∉ QRM15.C_Z),
      Finset.filter_filter, Finset.filter_filter]
  have hodd : ∑ Φ with F2.indicator Φ ∈ QRM15.C_X.dual ∧ F2.indicator Φ ∉ QRM15.C_Z,
      (-ε) ^ #Φ * (1 - ε) ^ (15 - #Φ) =
        -∑ Φ with F2.indicator Φ ∈ QRM15.C_X.dual ∧ F2.indicator Φ ∉ QRM15.C_Z,
          ε ^ #Φ * (1 - ε) ^ (15 - #Φ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Φ hΦ => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hΦ).2
    rw [(notMem_C_Z_iff_odd h1).1 h2 |>.neg_pow]
    ring
  have heven : ∑ Φ with F2.indicator Φ ∈ QRM15.C_X.dual ∧ ¬ F2.indicator Φ ∉ QRM15.C_Z,
      (-ε) ^ #Φ * (1 - ε) ^ (15 - #Φ) =
        ∑ Φ with F2.indicator Φ ∈ QRM15.C_X.dual ∧ ¬ F2.indicator Φ ∉ QRM15.C_Z,
          ε ^ #Φ * (1 - ε) ^ (15 - #Φ) := by
    refine Finset.sum_congr rfl fun Φ hΦ => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hΦ).2
    have he : Even #Φ := Nat.not_odd_iff_even.1 fun h => h2 ((notMem_C_Z_iff_odd h1).2 h)
    rw [he.neg_pow]
  rw [hsplit, hodd, heven] at hsgn
  rw [hsplit] at hacc
  rw [logicalZErrProb]
  simp_rw [faultWeight_eq_pow,
    show Fintype.card {x : Fin 4 → ZMod 2 // x ≠ 0} = 15 by decide +kernel]
  linear_combination (hacc - hsgn) / 2

end QRM15

namespace Distillation

/-- `√(2 ^ n) = √2 ^ n`. -/
theorem sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The denominator `1 + 15 (1 - 2ε)^8` of the 15-to-1 output error. -/
theorem qrm15_den_pos (ε : ℝ) : 0 < 1 + 15 * (1 - 2 * ε) ^ 8 := by positivity

/-- **Exact output error of 15-to-1 distillation** (Bravyi–Kitaev 2005, eq. (24); Gottesman,
Section 13.5.1): after twirling, an input infidelity `ε` becomes
`ε_out = (1 - 15 (1 - 2ε)^7 + 15 (1 - 2ε)^8 - (1 - 2ε)^15) / (2 (1 + 15 (1 - 2ε)^8))`. -/
theorem distill15Step_eq (ε : ℝ) :
    distill15Step ε =
      (1 + 15 * (1 - 2 * ε) ^ 8 - 15 * (1 - 2 * ε) ^ 7 - (1 - 2 * ε) ^ 15) /
        (2 * (1 + 15 * (1 - 2 * ε) ^ 8)) := by
  rw [distill15Step, QRM15.logicalZErrProb_eq, QRM15.acceptProb_eq]
  have := qrm15_den_pos ε
  field_simp
  ring

/-- The numerator of the 15-to-1 output error vanishes to third order:
`1 + 15 λ^8 - 15 λ^7 - λ^15 = ε^3 q(ε)` with `λ = 1 - 2ε` and `q(0) = 1120`. -/
theorem qrm15_num_eq (ε : ℝ) :
    1 + 15 * (1 - 2 * ε) ^ 8 - 15 * (1 - 2 * ε) ^ 7 - (1 - 2 * ε) ^ 15 =
      ε ^ 3 * (32768 * ε ^ 12 - 245760 * ε ^ 11 + 860160 * ε ^ 10 - 1863680 * ε ^ 9 +
        2795520 * ε ^ 8 - 3075072 * ε ^ 7 + 2562560 * ε ^ 6 - 1643520 * ε ^ 5 +
        810240 * ε ^ 4 - 300160 * ε ^ 3 + 79296 * ε ^ 2 - 13440 * ε + 1120) := by
  ring

/-- **The `35 ε³` law of 15-to-1 distillation** (Bravyi–Kitaev 2005; Gottesman, Section
13.5.1): `ε_out / ε³ → 35` as `ε → 0`; the leading coefficient `35` is the number of weight-3
logical operators of `QRM15` (`QRM15.card_logicalZ_weight_three`). -/
theorem tendsto_distill15Step_div_cube :
    Filter.Tendsto (fun ε => distill15Step ε / ε ^ 3) (nhdsWithin 0 {0}ᶜ) (nhds 35) := by
  set q : ℝ → ℝ := fun ε => (32768 * ε ^ 12 - 245760 * ε ^ 11 + 860160 * ε ^ 10 -
    1863680 * ε ^ 9 + 2795520 * ε ^ 8 - 3075072 * ε ^ 7 + 2562560 * ε ^ 6 - 1643520 * ε ^ 5 +
    810240 * ε ^ 4 - 300160 * ε ^ 3 + 79296 * ε ^ 2 - 13440 * ε + 1120) /
      (2 * (1 + 15 * (1 - 2 * ε) ^ 8)) with hq
  have hcont : ContinuousAt q 0 := by
    have hn : Continuous fun ε : ℝ => 32768 * ε ^ 12 - 245760 * ε ^ 11 + 860160 * ε ^ 10 -
        1863680 * ε ^ 9 + 2795520 * ε ^ 8 - 3075072 * ε ^ 7 + 2562560 * ε ^ 6 -
        1643520 * ε ^ 5 + 810240 * ε ^ 4 - 300160 * ε ^ 3 + 79296 * ε ^ 2 - 13440 * ε + 1120 := by
      fun_prop
    have hd : Continuous fun ε : ℝ => 2 * (1 + 15 * (1 - 2 * ε) ^ 8) := by fun_prop
    exact hn.continuousAt.div hd.continuousAt (by norm_num)
  have hq0 : q 0 = 35 := by rw [hq]; norm_num
  have hlim : Filter.Tendsto q (nhdsWithin 0 {0}ᶜ) (nhds 35) :=
    hq0 ▸ tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  rw [distill15Step_eq, qrm15_num_eq, hq]
  have := qrm15_den_pos ε
  field_simp

/-- **Exact improvement criterion for 15-to-1 distillation**: for `0 < ε < 1/2` and
`u = (1 - 2ε)^2`, one round strictly lowers the error, `ε_out < ε`, exactly when
`u^6 + u^5 + u^4 - 14 u^3 + u^2 + u + 1 < 0` (equivalently `t^3 + t^2 - 2t - 16 < 0` for
`t = u + 1/u`, which locates the Bravyi–Kitaev threshold `ε* ≈ 0.1415`). -/
theorem distill15Step_lt_iff {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    distill15Step ε < ε ↔
      ((1 - 2 * ε) ^ 2) ^ 6 + ((1 - 2 * ε) ^ 2) ^ 5 + ((1 - 2 * ε) ^ 2) ^ 4 -
        14 * ((1 - 2 * ε) ^ 2) ^ 3 + ((1 - 2 * ε) ^ 2) ^ 2 + (1 - 2 * ε) ^ 2 + 1 < 0 := by
  have hD := qrm15_den_pos ε
  set l := 1 - 2 * ε with hl
  have hl0 : 0 < l := by rw [hl]; linarith only [hε]
  have hl1 : l < 1 := by rw [hl]; linarith only [hε0]
  have hu1 : 0 < 1 - l ^ 2 := sub_pos.2 (pow_lt_one₀ hl0.le hl1 two_ne_zero)
  have hkey : (1 + 15 * l ^ 8 - 15 * l ^ 7 - l ^ 15) - 2 * ε * (2 * (1 + 15 * l ^ 8)) / 2 =
      l * (1 - l ^ 2) * ((l ^ 2) ^ 6 + (l ^ 2) ^ 5 + (l ^ 2) ^ 4 - 14 * (l ^ 2) ^ 3 +
        (l ^ 2) ^ 2 + l ^ 2 + 1) := by
    have : 2 * ε = 1 - l := by rw [hl]; ring
    rw [show 2 * ε * (2 * (1 + 15 * l ^ 8)) / 2 = (2 * ε) * (1 + 15 * l ^ 8) by ring, this]
    ring
  have e : 2 * ε * (2 * (1 + 15 * l ^ 8)) / 2 = ε * (2 * (1 + 15 * l ^ 8)) := by ring
  rw [distill15Step_eq, div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    have hneg : l * (1 - l ^ 2) * ((l ^ 2) ^ 6 + (l ^ 2) ^ 5 + (l ^ 2) ^ 4 - 14 * (l ^ 2) ^ 3 +
        (l ^ 2) ^ 2 + l ^ 2 + 1) < 0 := by rw [← hkey, e, sub_neg]; exact h
    by_contra hc
    push Not at hc
    exact absurd hneg (not_lt.2 (mul_nonneg (mul_nonneg hl0.le hu1.le) hc))
  · intro h
    have : l * (1 - l ^ 2) * ((l ^ 2) ^ 6 + (l ^ 2) ^ 5 + (l ^ 2) ^ 4 - 14 * (l ^ 2) ^ 3 +
        (l ^ 2) ^ 2 + l ^ 2 + 1) < 0 := mul_neg_of_pos_of_neg (mul_pos hl0 hu1) h
    rw [← hkey, e, sub_neg] at this
    exact this

/-- **15-to-1 distillation improves every input error `0 < ε ≤ 1/8`** (far beyond the
`ε ≤ 1/100` of `QRM15.distillation_improves`). -/
theorem distill15Step_lt_self {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 8) : distill15Step ε < ε := by
  rw [distill15Step_lt_iff hε0 (by linarith only [hε])]
  set u := (1 - 2 * ε) ^ 2 with hu
  have hu0 : 9 / 16 ≤ u := by
    have := pow_le_pow_left₀ (by norm_num) (show (3 : ℝ) / 4 ≤ 1 - 2 * ε by linarith only [hε]) 2
    rw [hu]; linarith only [this]
  have hu1 : u < 1 := by
    rw [hu]
    exact pow_lt_one₀ (by linarith only [hε]) (by linarith only [hε0]) two_ne_zero
  have hu' : (0 : ℝ) < u := by linarith only [hu0]
  nlinarith only [hu0, hu1, hu', mul_nonneg (sub_nonneg.2 hu0) (sub_nonneg.2 hu1.le),
    pow_pos hu' 3, pow_pos hu' 4,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hu0) (sub_nonneg.2 hu1.le)) hu'.le]

/-- The gain of one round of 15-to-1 distillation in closed form: with `λ = 1 - 2ε` and
`u = λ²`, `ε_out - ε = λ (1 - u) g(u) / (2 (1 + 15 λ^8))` for
`g(u) = u^6 + u^5 + u^4 - 14 u^3 + u^2 + u + 1`. -/
theorem distill15Step_sub_self (ε : ℝ) :
    distill15Step ε - ε =
      (1 - 2 * ε) * (1 - (1 - 2 * ε) ^ 2) *
        (((1 - 2 * ε) ^ 2) ^ 6 + ((1 - 2 * ε) ^ 2) ^ 5 + ((1 - 2 * ε) ^ 2) ^ 4 -
          14 * ((1 - 2 * ε) ^ 2) ^ 3 + ((1 - 2 * ε) ^ 2) ^ 2 + (1 - 2 * ε) ^ 2 + 1) /
        (2 * (1 + 15 * (1 - 2 * ε) ^ 8)) := by
  rw [distill15Step_eq]
  have := qrm15_den_pos ε
  field_simp
  ring

/-- Above `ε = 1/4` one round of 15-to-1 distillation makes the error worse: the threshold lies
in `(1/8, 1/4)`. -/
theorem lt_distill15Step {ε : ℝ} (hε0 : 1 / 4 ≤ ε) (hε : ε < 1 / 2) : ε < distill15Step ε := by
  have hpos : 0 < distill15Step ε - ε := by
    rw [distill15Step_sub_self]
    set u := (1 - 2 * ε) ^ 2 with hu
    have hl0 : 0 < 1 - 2 * ε := by linarith only [hε]
    have hu0 : 0 < u := by rw [hu]; positivity
    have hu1 : u ≤ 1 / 4 := by
      have := pow_le_pow_left₀ hl0.le (show 1 - 2 * ε ≤ 1 / 2 by linarith only [hε0]) 2
      rw [hu]; linarith only [this]
    have hg : 0 < u ^ 6 + u ^ 5 + u ^ 4 - 14 * u ^ 3 + u ^ 2 + u + 1 := by
      linarith only [hu0, pow_pos hu0 2, pow_pos hu0 4, pow_pos hu0 5, pow_pos hu0 6,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 2) hu0.le]
    have := qrm15_den_pos ε
    apply div_pos _ (by positivity)
    exact mul_pos (mul_pos hl0 (by linarith only [hu1])) hg
  linarith only [hpos]


/-! ### Part 2: The twirled 15-to-1 input is the independent `Z`-error model -/

section ZErrorModel

open MagicTwirl GateTeleportation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operator `Z` applied on every qubit of the fault set `Φ`. -/
noncomputable def zOn (Φ : Finset ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  piKron fun q => if q ∈ Φ then sigmaZ else 1

/-- Expanding a product of two-outcome mixtures over the fault sets: for
`σ = (1 - p) A + p B` on every site,
`σ^{⊗ ι} = ∑_Φ p^|Φ| (1 - p)^(|ι| - |Φ|) ⨂_q (B if q ∈ Φ else A)`. -/
theorem piKron_mix_eq_sum (A B : Matrix F2 F2 ℂ) (p : ℝ) :
    piKron (fun _ : ι => ((1 - p : ℝ) : ℂ) • A + (p : ℂ) • B) =
      ∑ Φ : Finset ι, (faultWeight (fun _ => p) Φ : ℂ) •
        piKron (fun q => if q ∈ Φ then B else A) := by
  ext x y
  simp only [piKron_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [Finset.prod_congr rfl fun i _ => add_comm _ _, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  have hite : ∀ i, (if i ∈ Φ then B else A) (x i) (y i) =
      if i ∈ Φ then B (x i) (y i) else A (x i) (y i) := fun i => by split_ifs <;> rfl
  rw [← Finset.compl_eq_univ_sdiff, faultWeight, Finset.prod_congr rfl fun i _ => hite i,
    Finset.prod_ite]
  have h1 : Finset.univ.filter (fun q => q ∈ Φ) = Φ := by ext; simp
  have h2 : Finset.univ.filter (fun q => q ∉ Φ) = Φᶜ := by ext; simp
  rw [h1, h2, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  push_cast
  ring

/-- `⨂_q (Z A Z if q ∈ Φ else A) = Z_Φ A^{⊗ ι} Z_Φ`. -/
theorem piKron_ite_conj (A : Matrix F2 F2 ℂ) (Φ : Finset ι) :
    piKron (fun q => if q ∈ Φ then sigmaZ * A * sigmaZ else A) =
      zOn Φ * piKron (fun _ => A) * zOn Φ := by
  rw [zOn, piKron_mul, piKron_mul]
  congr 1
  funext q
  split_ifs <;> simp

/-- **Twirled magic states are the independent `Z`-error model** (Gottesman, Section 13.5.2):
if every input of a distillation circuit is a copy of a single-qubit state `ρ` (trace `1`) with
fidelity `⟨T|ρ|T⟩ = 1 - ε`, then after the `T`-type twirl the joint input is the mixture
`∑_Φ faultWeight ε Φ · Z_Φ |T⟩⟨T|^{⊗ ι} Z_Φ` of `Z` errors on independent sets of qubits, each
qubit faulty with probability `ε`. -/
theorem piKron_twirlT_eq_sum {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    piKron (fun _ : ι => twirlT ρ) =
      ∑ Φ : Finset ι, (faultWeight (fun _ => ε) Φ : ℂ) •
        (zOn Φ * piKron (fun _ => pureProj magicStateT) * zOn Φ) := by
  have h : twirlT ρ = ((1 - ε : ℝ) : ℂ) • pureProj magicStateT +
      (ε : ℂ) • (sigmaZ * pureProj magicStateT * sigmaZ) := by
    rw [twirlT_eq_zError hρ, hε]
    push_cast
    ring_nf
  rw [show (fun _ : ι => twirlT ρ) = fun _ : ι => ((1 - ε : ℝ) : ℂ) • pureProj magicStateT +
      (ε : ℂ) • (sigmaZ * pureProj magicStateT * sigmaZ) from funext fun _ => h,
    piKron_mix_eq_sum]
  simp_rw [piKron_ite_conj]

end ZErrorModel

end Distillation

/-! ### Part 3: Pauli expectations in product states -/

namespace FaceDistillation

open MagicTwirl Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sign `(-1)^a` of a bit, as the additive character `i^(2a)` of `F2`. -/
noncomputable def signChar : AddChar F2 ℂ := phaseChar.compAddMonoidHom F2.toPhase

theorem signChar_apply (a : F2) : signChar a = (-1) ^ a.val := phaseChar_toPhase a

omit [Fintype ι] [DecidableEq ι] in
theorem signChar_sum (s : Finset ι) (f : ι → F2) :
    signChar (∑ j ∈ s, f j) = ∏ j ∈ s, signChar (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

/-- The matrix of a qubit Pauli operator `i^k X^x Z^z` is `i^k` times the product operator
`⨂ j, X^(x j) Z^(z j)`. -/
theorem toMatrix_eq_smul_piKron (P : Pauli ι) :
    toMatrix P = phaseChar P.phase • piKron fun j => xzMat (P.x j) (P.z j) := by
  ext t s
  rw [GenPauli.toMatrix_apply, Matrix.smul_apply, piKron_apply, smul_eq_mul]
  by_cases h : t = s + P.x
  · simp only [h, ↓reduceIte]
    congr 1
    have hdot : (P.z ⬝ᵥ s) = ∑ j, P.z j * s j := rfl
    rw [show phaseChar (F2.toPhase (P.z ⬝ᵥ s)) = signChar (P.z ⬝ᵥ s) from rfl, hdot,
      signChar_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [xzMat_apply, Pi.add_apply, ↓reduceIte, signChar_apply]
  · simp only [h, ↓reduceIte]
    have : ∃ j, t j ≠ s j + P.x j := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [xzMat_apply, hj, ↓reduceIte]),
      mul_zero]

/-- The expectation value of a Pauli operator in a product operator factorizes:
`tr ((⨂ ρ j) P) = i^k ∏ j, tr (ρ j X^(x j) Z^(z j))`. -/
theorem trace_piKron_mul_toMatrix (ρ : ι → Matrix F2 F2 ℂ) (P : Pauli ι) :
    (piKron ρ * toMatrix P).trace =
      phaseChar P.phase * ∏ j, (ρ j * xzMat (P.x j) (P.z j)).trace := by
  rw [toMatrix_eq_smul_piKron, Matrix.mul_smul, piKron_mul, Matrix.trace_smul, trace_piKron,
    smul_eq_mul]

/-- The single-qubit expectation values of the face state `½ (1 + c (X + Y + Z))`:
`⟨1⟩ = 1`, `⟨X⟩ = ⟨Z⟩ = c`, `⟨XZ⟩ = -i ⟨Y⟩ = -i c`. -/
noncomputable def faceFactor (c : ℂ) (x z : F2) : ℂ :=
  if x = 0 then (if z = 0 then 1 else c) else (if z = 0 then c else -Complex.I * c)

theorem trace_faceState_mul_xzMat (c : ℂ) (x z : F2) :
    (faceState c * xzMat x z).trace = faceFactor c x z := by
  simp only [faceState, sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, F2.sum_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, xzMat_apply,
    smul_eq_mul, faceFactor]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    simp <;> ring

/-- The number of `Y` factors of a Pauli operator. -/
def numY (P : Pauli ι) : ℕ := #{j | P.x j = 1 ∧ P.z j = 1}

/-- The sign of a Hermitian Pauli operator written as `± ⨂ σ_j` with `σ_j ∈ {1, X, Y, Z}`,
as a phase in `ZMod 4`: `i^k X^x Z^z = i^(k + 3 · #Y) ⨂ σ_j`. -/
def hsign (P : Pauli ι) : ZMod 4 := P.phase + 3 * (numY P : ZMod 4)

omit [DecidableEq ι] in
theorem prod_faceFactor (c : ι → ℂ) (P : Pauli ι) :
    ∏ j, faceFactor (c j) (P.x j) (P.z j) =
      (-Complex.I) ^ numY P * ∏ j ∈ GenPauli.support P, c j := by
  classical
  have h : ∀ j, faceFactor (c j) (P.x j) (P.z j) =
      (if P.x j = 1 ∧ P.z j = 1 then -Complex.I else 1) *
        (if j ∈ GenPauli.support P then c j else 1) := by
    intro j
    rcases F2.eq_zero_or_eq_one (P.x j) with h1 | h1 <;>
      rcases F2.eq_zero_or_eq_one (P.z j) with h2 | h2 <;>
      simp [faceFactor, GenPauli.mem_support, h1, h2]
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, Finset.prod_const_one, mul_one,
    mul_one, numY, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Expectation of a Pauli operator in a product of face states**: for `ρ = ⨂ j,
½ (1 + c j (X + Y + Z))`, `tr (ρ P) = i^(hsign P) ∏_{j ∈ supp P} c j` (Gottesman, eq. (13.34)). -/
theorem trace_piKron_faceState_mul_toMatrix (c : ι → ℂ) (P : Pauli ι) :
    (piKron (fun j => faceState (c j)) * toMatrix P).trace =
      phaseChar (hsign P) * ∏ j ∈ GenPauli.support P, c j := by
  rw [trace_piKron_mul_toMatrix]
  simp_rw [trace_faceState_mul_xzMat]
  rw [prod_faceFactor, hsign, AddChar.map_add_eq_mul, ← mul_assoc]
  congr 2
  rw [show (3 : ZMod 4) * (numY P : ZMod 4) = numY P • (3 : ZMod 4) by
      rw [nsmul_eq_mul, mul_comm], AddChar.map_nsmul_eq_pow, phaseChar_three]


/-! ### Part 4: The five-qubit code projector and its expectation values -/

open FiveQubit513

/-- `g ^ b` for a bit `b`. -/
def gpow (b : F2) (P : Pauli (Fin 5)) : Pauli (Fin 5) := if b = 1 then P else 1

/-- The element `∏ᵢ gᵢ ^ (b i)` of the stabilizer of the five-qubit code, for the cyclic
generators `XZZXI, IXZZX, XIXZZ, ZXIXZ`. -/
def stabElt (b : Fin 4 → F2) : Pauli (Fin 5) :=
  gpow (b 0) (cyclicGenerators 0) * gpow (b 1) (cyclicGenerators 1) *
    gpow (b 2) (cyclicGenerators 2) * gpow (b 3) (cyclicGenerators 3)

theorem gpow_mem (b : F2) (i : Fin 4) : gpow b (cyclicGenerators i) ∈ cyclic := by
  unfold gpow
  split_ifs
  · exact cyclic_isBasis.isGeneratedBy.mem i
  · exact one_mem _

theorem stabElt_mem (b : Fin 4 → F2) : stabElt b ∈ cyclic :=
  mul_mem (mul_mem (mul_mem (gpow_mem _ 0) (gpow_mem _ 1)) (gpow_mem _ 2)) (gpow_mem _ 3)

theorem stabElt_injective : Function.Injective stabElt := by
  have h : Function.LeftInverse (fun P : Pauli (Fin 5) => ![P.z 1, P.x 4, P.x 2, P.z 0])
      stabElt := by
    intro b; revert b; decide +kernel
  exact h.injective

theorem stabElt_mul (b b' : Fin 4 → F2) : stabElt b * stabElt b' = stabElt (b + b') := by
  have hsq : ∀ i, cyclicGenerators i * cyclicGenerators i = 1 := fun i =>
    GenPauli.isHermitian_iff_mul_self.1 (cyclicGenerators_isHermitian i)
  have hadd : ∀ (a a' : F2) i, gpow (a + a') (cyclicGenerators i) =
      gpow a (cyclicGenerators i) * gpow a' (cyclicGenerators i) := by
    intro a a' i
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one a' with rfl | rfl <;> simp [gpow, hsq]
  -- the factors `gᵢ ^ bᵢ` commute, so they generate a commutative subgroup
  let S : Set (Pauli (Fin 5)) := Set.range fun p : F2 × Fin 4 => gpow p.1 (cyclicGenerators p.2)
  have hS : S.Pairwise Commute := by
    rintro _ ⟨⟨a, i⟩, rfl⟩ _ ⟨⟨a', j⟩, rfl⟩ -
    simp only [gpow]
    split_ifs
    · exact cyclicGenerators_commute i j
    all_goals simp
  have := Subgroup.isMulCommutative_closure hS
  let e : F2 → Fin 4 → Subgroup.closure S := fun a i =>
    ⟨gpow a (cyclicGenerators i), Subgroup.subset_closure ⟨⟨a, i⟩, rfl⟩⟩
  simp only [stabElt, Pi.add_apply, hadd]
  exact congrArg Subtype.val (show e (b 0) 0 * e (b 1) 1 * e (b 2) 2 * e (b 3) 3 *
      (e (b' 0) 0 * e (b' 1) 1 * e (b' 2) 2 * e (b' 3) 3) =
      e (b 0) 0 * e (b' 0) 0 * (e (b 1) 1 * e (b' 1) 1) * (e (b 2) 2 * e (b' 2) 2) *
      (e (b 3) 3 * e (b' 3) 3) by ac_rfl)

theorem stabElt_inv (b : Fin 4 → F2) : (stabElt b)⁻¹ = stabElt b :=
  inv_eq_of_mul_eq_one_right (by rw [stabElt_mul, F2.vec_add_self]; decide +kernel)

theorem stabElt_zero : stabElt 0 = 1 := by decide +kernel

theorem stabElt_single (i : Fin 4) : stabElt (Pi.single i 1) = cyclicGenerators i := by
  revert i
  decide +kernel

/-- The sixteen elements `stabElt b` are exactly the stabilizer of the five-qubit code. -/
theorem mem_cyclic_iff (P : Pauli (Fin 5)) : P ∈ cyclic ↔ ∃ b, stabElt b = P := by
  constructor
  · intro hP
    have hP' : P ∈ Subgroup.closure (Set.range cyclicGenerators) := by
      rw [cyclic_isBasis.isGeneratedBy]
      exact hP
    clear hP
    induction hP' using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨Pi.single i 1, stabElt_single i⟩
    | one => exact ⟨0, stabElt_zero⟩
    | mul x y _ _ hx hy =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨b', rfl⟩ := hy
      exact ⟨b + b', (stabElt_mul b b').symm⟩
    | inv x _ hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨b, (stabElt_inv b).symm⟩
  · rintro ⟨b, rfl⟩
    exact stabElt_mem b

/-- **The code projector of the five-qubit code as a sum of its sixteen stabilizers**
(Gottesman, eq. (13.35)): `Π₅ = 2⁻⁴ ∑_{M ∈ S} M`. -/
theorem projector_cyclic : cyclic.projector = (16 : ℂ)⁻¹ • ∑ b, toMatrix (stabElt b) := by
  classical
  have hcard : (Nat.card cyclic : ℂ) = 16 := by
    rw [StabCode.card_eq, rank_cyclic]
    norm_num
  rw [StabCode.projector, hcard]
  congr 1
  convert Finset.sum_image (f := fun P => toMatrix P) (s := Finset.univ)
    (fun b _ b' _ h => stabElt_injective h) using 2
  ext P
  simp [mem_cyclic_iff]

/-- Every stabilizer element of the five-qubit code carries the sign `+1` as a tensor product
of `1, X, Y, Z` (Gottesman, p. 243: "all elements of the stabilizer appear with overall phase
`+1`"). -/
theorem hsign_stabElt : ∀ b, hsign (stabElt b) = 0 := by decide +kernel

/-- The supports of the sixteen stabilizers: the identity, and three elements of weight `4`
supported on each of the five four-element subsets (the weight enumerator `1 + 15 x⁴`). -/
theorem card_stabElt_support : ∀ T : Finset (Fin 5),
    #{b | GenPauli.support (stabElt b) = T} = if T = ∅ then 1 else if #T = 4 then 3 else 0 := by
  decide +kernel

/-- The transversal logical operators `X̄ = XXXXX`, `Ȳ = i X̄ Z̄ = YYYYY`, `Z̄ = ZZZZZ`. -/
def logicalOp : Fin 3 → Pauli (Fin 5)
  | 0 => cyclicTransversalX
  | 1 => GenPauli.scalar 1 * cyclicTransversalX * cyclicTransversalZ
  | 2 => cyclicTransversalZ

/-- The signs of the logical cosets `L̄ S`: weight-5 elements have sign `+1` and weight-3
elements have sign `-1`. -/
theorem hsign_logicalOp_mul_stabElt : ∀ k b,
    hsign (logicalOp k * stabElt b) =
      if #(GenPauli.support (logicalOp k * stabElt b)) = 5 then 0 else 2 := by
  decide +kernel

/-- The supports of the logical cosets `L̄ S`: six elements of weight `5`, and one element on each
of the ten three-element subsets. -/
theorem card_logicalOp_mul_stabElt_support : ∀ k (T : Finset (Fin 5)),
    #{b | GenPauli.support (logicalOp k * stabElt b) = T} =
      if #T = 5 then 6 else if #T = 3 then 1 else 0 := by
  decide +kernel

/-- Grouping a sum over the sixteen stabilizers by support. -/
theorem sum_fiber {f : (Fin 4 → F2) → Finset (Fin 5)} {cnt : Finset (Fin 5) → ℕ}
    (h : ∀ T, #{b | f b = T} = cnt T) (F : Finset (Fin 5) → ℂ) :
    ∑ b, F (f b) = ∑ T, (cnt T : ℂ) * F T := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun b => F (f b))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2], Finset.sum_const,
    h T, nsmul_eq_mul]

/-- **Acceptance probability of the five-qubit code projection on a product of face states**
(Gottesman, eqs. (13.34)-(13.37)): for `ρ = ⨂ⱼ ½ (1 + cⱼ (X + Y + Z))`,
`tr (ρ Π₅) = (1 + 3 e₄(c)) / 16`, where `e₄` is the fourth elementary symmetric polynomial. -/
theorem trace_piKron_faceState_mul_projector (c : Fin 5 → ℂ) :
    (piKron (fun j => faceState (c j)) * cyclic.projector).trace =
      (1 + 3 * ∑ T ∈ Finset.powersetCard 4 Finset.univ, ∏ j ∈ T, c j) / 16 := by
  rw [projector_cyclic, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [trace_piKron_faceState_mul_toMatrix, hsign_stabElt, AddChar.map_zero_eq_one, one_mul]
  rw [sum_fiber card_stabElt_support (fun T => ∏ j ∈ T, c j)]
  have h : ∀ T : Finset (Fin 5), ((if T = ∅ then 1 else if #T = 4 then 3 else 0 : ℕ) : ℂ) *
      ∏ j ∈ T, c j = (if T = ∅ then 1 else 0) + 3 * (if #T = 4 then ∏ j ∈ T, c j else 0) := by
    intro T
    by_cases h0 : T = ∅
    · subst h0
      simp
    · by_cases h4 : #T = 4 <;> simp [h0, h4]
  rw [Finset.sum_congr rfl fun T _ => h T, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', ← Finset.sum_filter, Finset.powersetCard_eq_filter, Finset.powerset_univ]
  simp only [Finset.mem_univ, ↓reduceIte, smul_eq_mul]
  ring

/-- **Logical expectation values on the five-qubit code** for a product of face states:
for each transversal logical Pauli `L̄ ∈ {X̄, Ȳ, Z̄}`,
`tr (ρ L̄ Π₅) = (6 e₅(c) - e₃(c)) / 16`. -/
theorem trace_piKron_faceState_mul_logical (c : Fin 5 → ℂ) (k : Fin 3) :
    (piKron (fun j => faceState (c j)) * (toMatrix (logicalOp k) * cyclic.projector)).trace =
      (6 * ∏ j, c j - ∑ T ∈ Finset.powersetCard 3 Finset.univ, ∏ j ∈ T, c j) / 16 := by
  rw [projector_cyclic, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_sum,
    Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [← map_mul, trace_piKron_faceState_mul_toMatrix, hsign_logicalOp_mul_stabElt]
  rw [sum_fiber (card_logicalOp_mul_stabElt_support k)
    (fun T => phaseChar (if #T = 5 then 0 else 2) * ∏ j ∈ T, c j)]
  have h : ∀ T : Finset (Fin 5), ((if #T = 5 then 6 else if #T = 3 then 1 else 0 : ℕ) : ℂ) *
      (phaseChar (if #T = 5 then 0 else 2) * ∏ j ∈ T, c j) =
        6 * (if T = Finset.univ then ∏ j ∈ T, c j else 0) -
          (if #T = 3 then ∏ j ∈ T, c j else 0) := by
    intro T
    have h5 : #T = 5 ↔ T = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
    by_cases hT : T = Finset.univ
    · subst hT
      simp
    · have hT5 : ¬ #T = 5 := fun h => hT (h5.1 h)
      by_cases h3 : #T = 3 <;> simp [hT, hT5, h3]
  rw [Finset.sum_congr rfl fun T _ => h T, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', ← Finset.sum_filter, Finset.powersetCard_eq_filter, Finset.powerset_univ]
  simp only [Finset.mem_univ, ↓reduceIte, smul_eq_mul]
  ring


/-! ### Part 5: Decoding the five-qubit code and the output of Protocol 13.5 -/

section Decode

variable {κ lam : Type} [Fintype κ] [DecidableEq κ] [Fintype lam] [DecidableEq lam]
  {S : StabCode κ} (L : S.LogicalFrame lam) (z : L.ZeroState)

theorem encoderMatrix_mul_conjTranspose :
    L.encoderMatrix z * (L.encoderMatrix z)ᴴ = S.projector := by
  rw [S.projector_eq_projMatrix, (L.encoder z).projMatrix_eq]
  rfl

theorem conjTranspose_encoderMatrix_mul_projector :
    (L.encoderMatrix z)ᴴ * S.projector = (L.encoderMatrix z)ᴴ := by
  rw [← encoderMatrix_mul_conjTranspose L z, ← Matrix.mul_assoc,
    L.conjTranspose_encoderMatrix_mul_self, Matrix.one_mul]

theorem projector_mul_encoderMatrix :
    S.projector * L.encoderMatrix z = L.encoderMatrix z := by
  rw [← encoderMatrix_mul_conjTranspose L z, Matrix.mul_assoc,
    L.conjTranspose_encoderMatrix_mul_self, Matrix.mul_one]

/-- Projecting onto the code space and then decoding equals decoding:
`D† (Π ρ Π) D = D† ρ D`. -/
theorem decode_projector (ρ : Matrix (κ → F2) (κ → F2) ℂ) :
    (L.encoderMatrix z)ᴴ * (S.projector * ρ * S.projector) * L.encoderMatrix z =
      (L.encoderMatrix z)ᴴ * ρ * L.encoderMatrix z := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_encoderMatrix_mul_projector,
    Matrix.mul_assoc _ S.projector, projector_mul_encoderMatrix]

/-- **Logical expectation values of the decoded state**: for a logical Pauli operator `P`,
`tr (P D† ρ D) = tr (ρ L̄ Π)` with `L̄ = toHom P` its representative and `Π` the code projector
(Gottesman, Section 3.4.2). -/
theorem trace_toMatrix_mul_decode (ρ : Matrix (κ → F2) (κ → F2) ℂ) (P : Pauli lam) :
    (toMatrix P * ((L.encoderMatrix z)ᴴ * ρ * L.encoderMatrix z)).trace =
      (ρ * (toMatrix (L.toHom P) * S.projector)).trace := by
  set D := L.encoderMatrix z
  rw [show toMatrix P * (Dᴴ * ρ * D) = (toMatrix P * Dᴴ * ρ) * D by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← L.toMatrix_toHom_mul_encoderMatrix z P, Matrix.mul_assoc _ D,
    encoderMatrix_mul_conjTranspose, Matrix.trace_mul_comm]

end Decode

/-- A logical operator as a single-qubit matrix. -/
def toQubit (M : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) : Matrix F2 F2 ℂ :=
  M.submatrix (Equiv.funUnique (Fin 1) F2).symm (Equiv.funUnique (Fin 1) F2).symm

theorem trace_toQubit (M : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    (toQubit M).trace = M.trace := by
  simp only [toQubit, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (Equiv.funUnique (Fin 1) F2).symm (fun x => M x x)

theorem toQubit_mul (M N : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    toQubit (M * N) = toQubit M * toQubit N := by
  rw [toQubit, toQubit, toQubit, Matrix.submatrix_mul_equiv]

private theorem logicalEquiv_symm_add_single (a b : F2) :
    (Equiv.funUnique (Fin 1) F2).symm a = (Equiv.funUnique (Fin 1) F2).symm b + Pi.single 0 1 ↔ a =
      b + 1 := by
  constructor
  · intro h
    have := congrFun h 0
    simpa using this
  · intro h
    funext i
    fin_cases i
    simp [h]

theorem toQubit_X : toQubit (toMatrix (Pauli.X (0 : Fin 1))) = sigmaX := by
  ext a b
  simp only [toQubit, Matrix.submatrix_apply, toMatrix_X_apply, logicalEquiv_symm_add_single,
    sigmaX, xzMat_apply]
  simp

theorem toQubit_Z : toQubit (toMatrix (Pauli.Z (0 : Fin 1))) = sigmaZ := by
  ext a b
  simp only [toQubit, Matrix.submatrix_apply, toMatrix_Z_apply, sigmaZ, xzMat_apply, add_zero,
    (Equiv.funUnique (Fin 1) F2).symm.injective.eq_iff]
  simp

theorem toQubit_Y : toQubit (toMatrix (Pauli.Y (0 : Fin 1))) = sigmaY := by
  ext a b
  simp only [toQubit, Matrix.submatrix_apply, toMatrix_Y_apply, logicalEquiv_symm_add_single,
    sigmaY, xzMat_apply, Matrix.smul_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp

/-- A single-qubit operator is determined by its Pauli expectation values:
`M = ½ (tr M · 1 + tr (X M) X + tr (Y M) Y + tr (Z M) Z)`. -/
theorem eq_pauli_expansion (M : Matrix F2 F2 ℂ) :
    M = (2 : ℂ)⁻¹ • (M.trace • (1 : Matrix F2 F2 ℂ) + (sigmaX * M).trace • sigmaX +
      (sigmaY * M).trace • sigmaY + (sigmaZ * M).trace • sigmaZ) := by
  ext a b
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, F2.sum_eq, sigmaX, sigmaY, sigmaZ,
    xzMat_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

/-- The correction `Y H` of Protocol 13.5, step 5. -/
noncomputable def corrYH : Matrix F2 F2 ℂ := sigmaY * Qubit.hadamard

private theorem hadamard_eq :
    Qubit.hadamard = invSqrt2 • Matrix.of fun a b : F2 => (-1 : ℂ) ^ (a.val * b.val) := rfl

/-- `Y H` is unitary. -/
theorem corrYH_mul_conjTranspose : corrYH * corrYHᴴ = 1 := by
  rw [corrYH, hadamard_eq]
  ext a b
  simp only [Matrix.mul_apply, F2.sum_eq, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.of_apply, sigmaY, xzMat_apply, smul_eq_mul, Matrix.one_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [star_invSqrt2] <;> ring_nf <;> simp [invSqrt2_sq, Complex.I_sq]

/-- `Y H` reverses the face axis: `(Y H)(X + Y + Z)(Y H)† = -(X + Y + Z)`, so it exchanges
`|R+⟩` and `|R-⟩`. -/
theorem corrYH_conj_sigmaSum : corrYH * sigmaSum * corrYHᴴ = -sigmaSum := by
  rw [corrYH, hadamard_eq]
  ext a b
  simp only [Matrix.mul_apply, F2.sum_eq, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.of_apply, sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.add_apply, xzMat_apply,
    smul_eq_mul, Matrix.neg_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [star_invSqrt2] <;> ring_nf <;> simp [invSqrt2_sq, Complex.I_sq]
  ring

theorem corrYH_conj (a b : ℂ) :
    corrYH * (a • (1 : Matrix F2 F2 ℂ) + b • sigmaSum) * corrYHᴴ =
      a • (1 : Matrix F2 F2 ℂ) + (-b) • sigmaSum := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one, corrYH_mul_conjTranspose, corrYH_conj_sigmaSum, neg_smul,
    smul_neg]

/-- `Y H` maps `|R-⟩⟨R-|` to `|R+⟩⟨R+|`. -/
theorem corrYH_conj_projRMinus : corrYH * projRMinus * corrYHᴴ = projRPlus := by
  have h : projRMinus = (2 : ℂ)⁻¹ • ((1 : ℂ) • (1 : Matrix F2 F2 ℂ) + (-invSqrt3) • sigmaSum) := by
    simp [projRMinus, faceState]
  rw [h, Matrix.mul_smul, Matrix.smul_mul, corrYH_conj, projRPlus, faceState]
  simp

theorem toHom_logicalOp (k : Fin 3) :
    cyclicTransversalFrame.toHom
        (match k with
          | 0 => Pauli.X (0 : Fin 1)
          | 1 => Pauli.Y 0
          | 2 => Pauli.Z 0) = logicalOp k := by
  fin_cases k
  · exact cyclicTransversalFrame.toHom_X 0
  · change cyclicTransversalFrame.toHom (Pauli.Y 0) = _
    rw [Pauli.Y_eq, map_mul, map_mul, StabCode.LogicalFrame.toHom_scalar_one,
      StabCode.LogicalFrame.toHom_X, StabCode.LogicalFrame.toHom_Z]
    rfl
  · exact cyclicTransversalFrame.toHom_Z 0


/-- The acceptance probability of Protocol 13.5 at input infidelity `ε`:
`p_acc = (3 + 5 (1 - 2ε)^4) / 48` (equal to `1/6` at `ε = 0`). -/
noncomputable def acc5 (ε : ℝ) : ℝ := (3 + 5 * (1 - 2 * ε) ^ 4) / 48

/-- The output infidelity of Protocol 13.5 at input infidelity `ε`:
`ε_out = (3 - 10 λ³ + 5 λ⁴ + 2 λ⁵) / (2 (3 + 5 λ⁴))` with `λ = 1 - 2ε`. -/
noncomputable def err5 (ε : ℝ) : ℝ :=
  (3 - 10 * (1 - 2 * ε) ^ 3 + 5 * (1 - 2 * ε) ^ 4 + 2 * (1 - 2 * ε) ^ 5) /
    (2 * (3 + 5 * (1 - 2 * ε) ^ 4))

theorem acc5_pos (ε : ℝ) : 0 < acc5 ε := by unfold acc5; positivity

/-- The accepted, decoded and corrected output of Protocol 13.5 (unnormalized: its trace is the
acceptance probability). The input `ρ` is twirled by `{1, R, R²}`, five copies are projected
onto the five-qubit code, the code is decoded with the encoder of the transversal logical frame
`(XXXXX, ZZZZZ)`, and `Y H` is applied (Gottesman, Protocol 13.5). -/
noncomputable def protocol135Output (z : cyclicTransversalFrame.ZeroState)
    (ρ : Matrix F2 F2 ℂ) : Matrix F2 F2 ℂ :=
  corrYH * toQubit ((cyclicTransversalFrame.encoderMatrix z)ᴴ *
    (cyclic.projector * piKron (fun _ : Fin 5 => twirlR ρ) * cyclic.projector) *
      cyclicTransversalFrame.encoderMatrix z) * corrYHᴴ

theorem sum_powersetCard_prod_const (k : ℕ) (c : ℂ) :
    ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin 5)), ∏ _j ∈ T, c =
      ((Nat.choose 5 k : ℕ) : ℂ) * c ^ k := by
  rw [Finset.sum_congr rfl fun T hT => by rw [Finset.prod_const, (Finset.mem_powersetCard.1 hT).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The decoded state of five identical face states** (Gottesman, Section 13.5.3): projecting
`(½ (1 + c (X + Y + Z)))^{⊗5}` onto the five-qubit code and decoding gives
`½ (A + B (X + Y + Z))` with `A = (1 + 15 c⁴)/16` (the acceptance probability) and
`B = (6 c⁵ - 10 c³)/16`. -/
theorem decode_faceState (z : cyclicTransversalFrame.ZeroState) (c : ℂ) :
    toQubit ((cyclicTransversalFrame.encoderMatrix z)ᴴ *
      (cyclic.projector * piKron (fun _ : Fin 5 => faceState c) * cyclic.projector) *
        cyclicTransversalFrame.encoderMatrix z) =
      (2 : ℂ)⁻¹ • (((1 + 15 * c ^ 4) / 16) • (1 : Matrix F2 F2 ℂ) +
        ((6 * c ^ 5 - 10 * c ^ 3) / 16) • sigmaSum) := by
  rw [decode_projector]
  set σ := toQubit ((cyclicTransversalFrame.encoderMatrix z)ᴴ *
    piKron (fun _ : Fin 5 => faceState c) * cyclicTransversalFrame.encoderMatrix z) with hσ
  have hlog : ∀ k : Fin 3, (toQubit (toMatrix (match k with
      | 0 => Pauli.X (0 : Fin 1)
      | 1 => Pauli.Y 0
      | 2 => Pauli.Z 0)) * σ).trace = (6 * c ^ 5 - 10 * c ^ 3) / 16 := by
    intro k
    rw [hσ, ← toQubit_mul, trace_toQubit, trace_toMatrix_mul_decode, toHom_logicalOp,
      trace_piKron_faceState_mul_logical, sum_powersetCard_prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, show Nat.choose 5 3 = 10 from rfl]
    norm_num
  have htr : σ.trace = (1 + 15 * c ^ 4) / 16 := by
    have h1 := trace_toMatrix_mul_decode cyclicTransversalFrame z
      (piKron (fun _ : Fin 5 => faceState c)) 1
    simp only [map_one, Matrix.one_mul] at h1
    rw [hσ, trace_toQubit, h1, trace_piKron_faceState_mul_projector, sum_powersetCard_prod_const,
      show Nat.choose 5 4 = 5 from rfl]
    push_cast
    ring
  have hX := hlog 0
  have hY := hlog 1
  have hZ := hlog 2
  simp only [toQubit_X, toQubit_Y, toQubit_Z] at hX hY hZ
  rw [eq_pauli_expansion σ, htr, hX, hY, hZ, sigmaSum]
  module

/-- **Gottesman, Protocol 13.5 (5-to-1 distillation of face magic states with the five-qubit
code), full density-matrix analysis.** Let `ρ` be any single-qubit state (trace `1`) with
fidelity `⟨R+|ρ|R+⟩ = 1 - ε`. Twirl it by `{1, R, R²}`, take five copies, project onto the
five-qubit code (accept), decode, and apply `Y H`. The (unnormalized) output is exactly
`p_acc · ((1 - ε_out) |R+⟩⟨R+| + ε_out |R-⟩⟨R-|)` with acceptance probability
`p_acc = (3 + 5 λ⁴)/48` and output infidelity `ε_out = (3 - 10 λ³ + 5 λ⁴ + 2 λ⁵)/(2 (3 + 5 λ⁴))`,
`λ = 1 - 2ε` (Bravyi–Kitaev 2005). -/
theorem protocol135Output_eq (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) :
    protocol135Output z ρ =
      (acc5 ε : ℂ) • ((1 - (err5 ε : ℂ)) • projRPlus + (err5 ε : ℂ) • projRMinus) := by
  have htw : twirlR ρ = faceState (((1 - 2 * ε : ℝ) : ℂ) * invSqrt3) := by
    rw [twirlR_eq_faceState hρ, hε]
    push_cast
    ring_nf
  set l : ℝ := 1 - 2 * ε with hl
  have hden : (3 + 5 * l ^ 4 : ℝ) ≠ 0 := by positivity
  have hA : (1 + 15 * ((l : ℂ) * invSqrt3) ^ 4) / 16 = (acc5 ε : ℂ) := by
    rw [acc5, ← hl, mul_pow, show invSqrt3 ^ 4 = (invSqrt3 ^ 2) ^ 2 by ring, invSqrt3_sq]
    push_cast
    ring
  have hreal : acc5 ε * (1 - 2 * err5 ε) = (10 * l ^ 3 - 2 * l ^ 5) / 48 := by
    rw [acc5, err5, ← hl]
    field_simp
    ring
  have hB : -((6 * ((l : ℂ) * invSqrt3) ^ 5 - 10 * ((l : ℂ) * invSqrt3) ^ 3) / 16) =
      (acc5 ε : ℂ) * ((1 - 2 * (err5 ε : ℂ)) * invSqrt3) := by
    have hc : ((acc5 ε * (1 - 2 * err5 ε) : ℝ) : ℂ) = ((10 * l ^ 3 - 2 * l ^ 5) / 48 : ℝ) := by
      rw [hreal]
    push_cast at hc
    rw [← mul_assoc, hc, mul_pow, mul_pow,
      show invSqrt3 ^ 5 = (invSqrt3 ^ 2) ^ 2 * invSqrt3 by ring,
      show invSqrt3 ^ 3 = invSqrt3 ^ 2 * invSqrt3 by ring, invSqrt3_sq]
    ring
  rw [protocol135Output, htw, decode_faceState, Matrix.mul_smul, Matrix.smul_mul, corrYH_conj,
    ← faceState_eq_mix, faceState, hA, hB]
  module

/-- The acceptance probability of Protocol 13.5 is `p_acc = (3 + 5 (1 - 2ε)^4)/48`: the trace of
the accepted output. -/
theorem trace_protocol135Output (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) :
    (protocol135Output z ρ).trace = acc5 ε := by
  rw [protocol135Output_eq z hρ hε, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, trace_projRPlus, trace_projRMinus]
  simp

/-- The normalized output of Protocol 13.5 has fidelity `1 - ε_out` with `|R+⟩`. -/
theorem fidelity_protocol135Output (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) :
    (projRPlus * protocol135Output z ρ).trace = (acc5 ε : ℂ) * (1 - err5 ε) := by
  rw [protocol135Output_eq z hρ hε, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, projRPlus_mul_self, projRPlus_mul_projRMinus, smul_zero, add_zero,
    Matrix.trace_smul, Matrix.trace_smul, trace_projRPlus]
  simp


/-! ### Part 6: The 5-to-1 error polynomial, its leading term and its threshold -/

/-- The acceptance probability in the Bravyi–Kitaev binomial form: an input with `e` face
errors is accepted with probability `1/6, 0, 1/12, 1/12, 0, 1/6` for `e = 0, …, 5`. -/
theorem acc5_eq_binomial (ε : ℝ) :
    acc5 ε = ((1 - ε) ^ 5 + 5 * ε ^ 2 * (1 - ε) ^ 3 + 5 * ε ^ 3 * (1 - ε) ^ 2 + ε ^ 5) / 6 := by
  rw [acc5]
  ring

/-- With perfect inputs the five-qubit projection accepts with probability `1/6`
(Gottesman, p. 243: `A(1/√3)/16 = 1/6`). -/
theorem acc5_zero : acc5 0 = 1 / 6 := by norm_num [acc5]

/-- **The output error of Protocol 13.5 in the Bravyi–Kitaev binomial form**: the accepted
wrong outputs come from two input errors (weight `1/12` each, `10` patterns) and five input
errors (weight `1/6`):
`ε_out = (ε⁵ + 5 ε² (1 - ε)³) / ((1 - ε)⁵ + 5 ε² (1 - ε)³ + 5 ε³ (1 - ε)² + ε⁵)`. -/
theorem err5_eq_binomial (ε : ℝ) :
    err5 ε = (ε ^ 5 + 5 * ε ^ 2 * (1 - ε) ^ 3) /
      ((1 - ε) ^ 5 + 5 * ε ^ 2 * (1 - ε) ^ 3 + 5 * ε ^ 3 * (1 - ε) ^ 2 + ε ^ 5) := by
  have h1 : (0 : ℝ) < 3 + 5 * (1 - 2 * ε) ^ 4 := by positivity
  have h2 : (0 : ℝ) < (1 - ε) ^ 5 + 5 * ε ^ 2 * (1 - ε) ^ 3 + 5 * ε ^ 3 * (1 - ε) ^ 2 + ε ^ 5 := by
    have := acc5_pos ε
    rw [acc5_eq_binomial] at this
    linarith
  rw [err5, div_eq_div_iff (by positivity) h2.ne']
  ring

/-- Perfect inputs give perfect outputs. -/
theorem err5_zero : err5 0 = 0 := by norm_num [err5]

/-- The output error vanishes to second order: `ε_out = 8 ε² (5 - 15 ε + 15 ε² - 4 ε³) /
(3 + 5 (1 - 2ε)^4)`. -/
theorem err5_eq_sq_mul (ε : ℝ) :
    err5 ε = ε ^ 2 * (8 * (5 - 15 * ε + 15 * ε ^ 2 - 4 * ε ^ 3) / (3 + 5 * (1 - 2 * ε) ^ 4)) := by
  have h1 : (0 : ℝ) < 3 + 5 * (1 - 2 * ε) ^ 4 := by positivity
  rw [err5]
  field_simp
  ring

/-- **The `5 ε²` law of Protocol 13.5** (Gottesman, p. 244: "the error rate after the protocol
will be `O(p²)`"; Bravyi–Kitaev 2005): `ε_out / ε² → 5` as `ε → 0`. A single input error is
always rejected, so the leading term counts the `10` two-error patterns with weight
`(1/12)/(1/6) = 1/2`. -/
theorem tendsto_err5_div_sq :
    Filter.Tendsto (fun ε => err5 ε / ε ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 5) := by
  set q : ℝ → ℝ := fun ε => 8 * (5 - 15 * ε + 15 * ε ^ 2 - 4 * ε ^ 3) /
    (3 + 5 * (1 - 2 * ε) ^ 4) with hq
  have hcont : ContinuousAt q 0 := by
    have hn : Continuous fun ε : ℝ => 8 * (5 - 15 * ε + 15 * ε ^ 2 - 4 * ε ^ 3) := by fun_prop
    have hd : Continuous fun ε : ℝ => 3 + 5 * (1 - 2 * ε) ^ 4 := by fun_prop
    exact hn.continuousAt.div hd.continuousAt (by norm_num)
  have hq0 : q 0 = 5 := by rw [hq]; norm_num
  have hlim : Filter.Tendsto q (nhdsWithin 0 {0}ᶜ) (nhds 5) :=
    hq0 ▸ tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  rw [err5_eq_sq_mul, hq]
  field_simp

/-- The gain of one round of Protocol 13.5:
`ε_out - ε = 8 ε (1 - ε) (2ε - 1) (7ε² - 7ε + 1) / (3 + 5 (1 - 2ε)^4)`. -/
theorem err5_sub_self (ε : ℝ) :
    err5 ε - ε = 8 * ε * (1 - ε) * (2 * ε - 1) * (7 * ε ^ 2 - 7 * ε + 1) /
      (3 + 5 * (1 - 2 * ε) ^ 4) := by
  have h1 : (0 : ℝ) < 3 + 5 * (1 - 2 * ε) ^ 4 := by positivity
  rw [err5]
  field_simp
  ring

/-- For `0 < ε < 1/2`, Protocol 13.5 lowers the error exactly when `7ε² - 7ε + 1 > 0`. -/
theorem err5_lt_self_iff {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    err5 ε < ε ↔ 0 < 7 * ε ^ 2 - 7 * ε + 1 := by
  have h1 : (0 : ℝ) < 3 + 5 * (1 - 2 * ε) ^ 4 := by positivity
  have hpos : 0 < 8 * ε * (1 - ε) * (1 - 2 * ε) := by
    have : 0 < 1 - ε := by linarith only [hε]
    have : 0 < 1 - 2 * ε := by linarith only [hε]
    positivity
  have hnum : 8 * ε * (1 - ε) * (2 * ε - 1) * (7 * ε ^ 2 - 7 * ε + 1) =
      -(8 * ε * (1 - ε) * (1 - 2 * ε) * (7 * ε ^ 2 - 7 * ε + 1)) := by ring
  rw [← sub_neg, err5_sub_self, div_neg_iff, hnum]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith only [h, h1]
    · by_contra hq
      push Not at hq
      linarith only [h, mul_le_mul_of_nonneg_left hq hpos.le]
  · intro h
    right
    exact ⟨by linarith only [mul_pos hpos h], h1⟩

/-- **The threshold of Protocol 13.5** (Bravyi–Kitaev 2005): for `0 < ε < 1/2`, one round
strictly lowers the face-state error exactly when `ε < ε* = (7 - √21)/14 = (1 - √(3/7))/2
≈ 0.173`. -/
theorem err5_lt_self_iff_lt_threshold {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    err5 ε < ε ↔ ε < (7 - Real.sqrt 21) / 14 := by
  rw [err5_lt_self_iff hε0 hε]
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 21 < 7 := by
    rw [show (7 : ℝ) = Real.sqrt 49 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg _
  have hfac : 7 * ε ^ 2 - 7 * ε + 1 =
      7 * (ε - (7 - Real.sqrt 21) / 14) * (ε - (7 + Real.sqrt 21) / 14) := by
    linear_combination (1 / 28 : ℝ) * h21
  have hr2 : ε - (7 + Real.sqrt 21) / 14 < 0 := by linarith only [hε, hs0]
  rw [hfac]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : 0 ≤ 7 * (ε - (7 - Real.sqrt 21) / 14) := by linarith only [hc]
    exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos this hr2.le))
  · intro h
    have : 7 * (ε - (7 - Real.sqrt 21) / 14) < 0 := by linarith only [h]
    exact mul_pos_of_neg_of_neg this hr2

/-- Five perfect face states, all `|R+⟩` or all `|R-⟩`, are accepted with probability `1/6`
(Gottesman, eq. (13.37): `A(±1/√3)/16 = 1/6` for the weight enumerator `A(x) = 1 + 15 x⁴`). -/
theorem trace_perfect_mul_projector {c : ℂ} (hc : c = invSqrt3 ∨ c = -invSqrt3) :
    (piKron (fun _ : Fin 5 => faceState c) * cyclic.projector).trace = 1 / 6 := by
  have h4 : c ^ 4 = 9⁻¹ := by
    have : c ^ 4 = (invSqrt3 ^ 2) ^ 2 := by rcases hc with rfl | rfl <;> ring
    rw [this, invSqrt3_sq]
    norm_num
  rw [trace_piKron_faceState_mul_projector, sum_powersetCard_prod_const,
    show Nat.choose 5 4 = 5 from rfl, h4]
  norm_num

/-- A single wrong input is always rejected (Gottesman, eq. (13.42)): five face states, one of
which is `|R-⟩` and four `|R+⟩`, have zero overlap with the five-qubit code. -/
theorem trace_oneError_mul_projector (k : Fin 5) :
    (piKron (fun j => faceState (if j = k then -invSqrt3 else invSqrt3)) *
      cyclic.projector).trace = 0 := by
  rw [trace_piKron_faceState_mul_projector]
  have hT : ∀ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 5)),
      ∏ j ∈ T, (if j = k then -invSqrt3 else invSqrt3) =
        (if k ∈ T then -1 else 1) * invSqrt3 ^ 4 := by
    intro T hT
    have hcard := (Finset.mem_powersetCard.1 hT).2
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    by_cases hk : k ∈ T
    · have h1 : T.filter (fun j => j = k) = {k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨hk, rfl⟩
      have h2 : #(T.filter fun j => ¬ j = k) = 3 := by
        have := Finset.card_filter_add_card_filter_not (s := T) (fun j => j = k)
        rw [h1, Finset.card_singleton, hcard] at this
        omega
      simp only [h1, h2, Finset.card_singleton, hk, ↓reduceIte]
      ring
    · have h1 : T.filter (fun j => j = k) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hj rfl
        exact hk hj
      have h2 : T.filter (fun j => ¬ j = k) = T := by
        ext j
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        rintro hj rfl
        exact hk hj
      simp [h1, h2, hcard, hk]
  rw [Finset.sum_congr rfl hT, ← Finset.sum_mul, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const]
  have hc : ∀ k : Fin 5, #((Finset.powersetCard 4 Finset.univ).filter fun T => k ∈ T) = 4 ∧
      #((Finset.powersetCard 4 Finset.univ).filter fun T => k ∉ T) = 1 := by decide +kernel
  rw [(hc k).1, (hc k).2, show invSqrt3 ^ 4 = (invSqrt3 ^ 2) ^ 2 by ring, invSqrt3_sq]
  norm_num

end FaceDistillation

namespace Distillation

open MagicTwirl

/-- The `Z`-error operator of a fault set is the matrix of the Pauli operator
`Z^{F2.indicator Φ}`. -/
theorem toMatrix_ofZ_indicator (Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) :
    Pauli.toMatrix (GenPauli.ofZ (F2.indicator Φ)) = zOn Φ := by
  rw [FaceDistillation.toMatrix_eq_smul_piKron, zOn]
  simp only [GenPauli.ofZ, AddChar.map_zero_eq_one, one_smul]
  congr 1
  funext q
  simp only [Pi.zero_apply, F2.indicator]
  split_ifs
  · rfl
  · ext a b
    simp [xzMat_apply, Matrix.one_apply]



/-! ### Part 7: Iterated (encoded) distillation trees (Protocol 13.4, step 8) -/

/-- The outcome of a (sub)round of distillation: the block was rejected, or accepted with a good
output, or accepted with a bad (logically wrong) output. -/
inductive Outcome
  | reject
  | good
  | bad
  deriving DecidableEq

instance : Fintype Outcome :=
  ⟨{.reject, .good, .bad}, fun x => by cases x <;> simp⟩

section Tree

variable {ι : Type} [Fintype ι] (C : CSSCode ι)

/-- The `Z`-error pattern of a list of child outcomes: `1` on the children with bad output. -/
def badVec (o : ι → Outcome) : ι → F2 := fun q => if o q = .bad then 1 else 0

open Classical in
/-- One round of distillation with the CSS code `C` (Protocols 13.2–13.4): the round is
rejected if any input block was rejected or if the `Z`-error pattern of its inputs has a
nontrivial `X` syndrome; an accepted round has a bad output exactly when the pattern is a
nontrivial logical `Z` operator. -/
noncomputable def combine (o : ι → Outcome) : Outcome :=
  if ∃ q, o q = .reject then .reject
  else if badVec o ∈ C.C_X.dual then (if badVec o ∈ C.C_Z then .good else .bad) else .reject

/-- The outcome of `r` nested rounds of distillation with `C` (Gottesman, Protocol 13.4, step 8:
"take the surviving magic states and repeat the protocol"). The `|ι|^r` input magic states are
indexed by `Fin r → ι` and `f` marks the bad ones. -/
noncomputable def treeStatus : (r : ℕ) → ((Fin r → ι) → Bool) → Outcome
  | 0, f => if f Fin.elim0 then .bad else .good
  | r + 1, f => combine C fun q => treeStatus r fun ℓ => f (Fin.cons q ℓ)

theorem card_filter_cons (r : ℕ) (f : (Fin (r + 1) → ι) → Bool) :
    #{ℓ | f ℓ = true} = ∑ q, #{ℓ : Fin r → ι | f (Fin.cons q ℓ) = true} := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => ι)
    (fun p : ι × (Fin r → ι) => if f (Fin.cons p.1 p.2) = true then 1 else 0) _
    (fun p => rfl), Fintype.sum_prod_type]

theorem hammingNorm_badVec (o : ι → Outcome) : hammingNorm (badVec o) = #{q | o q = .bad} := by
  classical
  rw [hammingNorm]
  congr 1
  ext q
  simp [badVec]

/-- **Fault counting for iterated distillation** (Gottesman, Section 13.5.1, after Protocol 13.4:
"two rounds give us states with error rate `O(p^9)`, detecting up to eight erroneous magic
states in the initial pool of `15²`"): if every undetected logical `Z` error of `C` has weight at
least `d`, then `r` nested rounds can only output an accepted bad state when at least `d ^ r` of
the input magic states are bad. -/
theorem pow_le_card_of_treeStatus_eq_bad {d : ℕ}
    (hd : ∀ z ∈ C.C_X.dual, z ∉ C.C_Z → d ≤ hammingNorm z) :
    ∀ (r : ℕ) (f : (Fin r → ι) → Bool), treeStatus C r f = .bad → d ^ r ≤ #{ℓ | f ℓ = true}
  | 0, f, h => by
    have hf : f Fin.elim0 = true := by
      by_contra hc
      simp [treeStatus, hc] at h
    rw [pow_zero, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨Fin.elim0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩
  | r + 1, f, h => by
    classical
    set o : ι → Outcome := fun q => treeStatus C r fun ℓ => f (Fin.cons q ℓ) with ho
    have h' : combine C o = .bad := h
    unfold combine at h'
    split_ifs at h' with h1 h2 h3
    have hw := hd _ h2 h3
    rw [hammingNorm_badVec] at hw
    rw [card_filter_cons, pow_succ']
    calc d * d ^ r ≤ #{q | o q = .bad} * d ^ r := Nat.mul_le_mul_right _ hw
      _ = ∑ q ∈ Finset.univ.filter (fun q => o q = .bad), d ^ r := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ Finset.univ.filter (fun q => o q = .bad),
          #{ℓ : Fin r → ι | f (Fin.cons q ℓ) = true} :=
        Finset.sum_le_sum fun q hq =>
          pow_le_card_of_treeStatus_eq_bad hd r _ (Finset.mem_filter.1 hq).2
      _ ≤ ∑ q, #{ℓ : Fin r → ι | f (Fin.cons q ℓ) = true} :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- An all-good input tree is accepted with a good output. -/
theorem treeStatus_false : ∀ r : ℕ, treeStatus C r (fun _ => false) = .good
  | 0 => by simp [treeStatus]
  | r + 1 => by
    classical
    have h : (fun q : ι => treeStatus C r fun (ℓ : Fin r → ι) => false) = fun _ => .good :=
      funext fun _ => treeStatus_false r
    change combine C (fun q => treeStatus C r fun ℓ => false) = .good
    rw [h]
    have hb : badVec (fun _ : ι => Outcome.good) = 0 := by
      funext q
      simp [badVec]
    simp [combine, hb]

/-- **The fault count `d ^ r` is attained**: if `z₀` is an undetected logical `Z` error of
weight `w`, marking bad exactly the inputs whose address lies in `supp z₀` at every level gives
`w ^ r` bad inputs and an accepted bad output after `r` rounds. -/
theorem treeStatus_support_pow {z₀ : ι → F2} (hz₁ : z₀ ∈ C.C_X.dual) (hz₂ : z₀ ∉ C.C_Z) :
    ∀ r : ℕ, treeStatus C r (fun ℓ => decide (∀ i, z₀ (ℓ i) = 1)) = .bad ∧
      #{ℓ : Fin r → ι | decide (∀ i, z₀ (ℓ i) = 1) = true} = hammingNorm z₀ ^ r
  | 0 => by
    refine ⟨by simp [treeStatus], ?_⟩
    simp
  | r + 1 => by
    classical
    obtain ⟨ih, -⟩ := treeStatus_support_pow hz₁ hz₂ r
    refine ⟨?_, ?_⟩
    · have hchild : ∀ q, treeStatus C r
            (fun ℓ => decide (∀ i, z₀ ((Fin.cons q ℓ : Fin (r + 1) → ι) i) = 1)) =
          if z₀ q = 1 then .bad else .good := by
        intro q
        have hpat : (fun ℓ : Fin r → ι =>
              decide (∀ i, z₀ ((Fin.cons q ℓ : Fin (r + 1) → ι) i) = 1)) =
            fun ℓ => decide (z₀ q = 1 ∧ ∀ i, z₀ (ℓ i) = 1) := by
          funext ℓ
          simp [Fin.forall_fin_succ]
        rw [hpat]
        by_cases hq : z₀ q = 1
        · simpa [hq] using ih
        · simpa [hq] using treeStatus_false C r
      change combine C (fun q => treeStatus C r fun ℓ =>
        decide (∀ i, z₀ ((Fin.cons q ℓ : Fin (r + 1) → ι) i) = 1)) = .bad
      simp_rw [hchild]
      have hb : badVec (fun q => if z₀ q = 1 then Outcome.bad else Outcome.good) = z₀ := by
        funext q
        rcases F2.eq_zero_or_eq_one (z₀ q) with h | h <;> simp [badVec, h]
      have hnr : ¬ ∃ q, (if z₀ q = 1 then Outcome.bad else Outcome.good) = .reject := by
        rintro ⟨q, hq⟩
        split_ifs at hq
      simp [combine, hb, hnr, hz₁, hz₂]
    · have hset : (Finset.univ.filter fun ℓ : Fin (r + 1) → ι =>
            decide (∀ i, z₀ (ℓ i) = 1) = true) =
          Fintype.piFinset fun _ => Finset.univ.filter fun q => z₀ q = 1 := by
        ext ℓ
        simp [Fintype.mem_piFinset]
      rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hammingNorm]
      congr 2
      ext q
      rcases F2.eq_zero_or_eq_one (z₀ q) with h | h <;> simp [h]

end Tree

/-- **Two rounds of 15-to-1 distillation** (Gottesman, Section 13.5.1): among the `15² = 225`
input magic states, any set of at most eight bad states is always detected or corrected (the
output is never accepted bad), while some set of nine bad states yields an accepted bad
output. More generally `r` rounds need at least `3 ^ r` bad inputs, and `3 ^ r` suffice. -/
theorem qrm15_tree_threshold (r : ℕ) :
    (∀ f : (Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0}) → Bool,
        treeStatus QRM15 r f = .bad → 3 ^ r ≤ #{ℓ | f ℓ = true}) ∧
      ∃ f : (Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0}) → Bool,
        treeStatus QRM15 r f = .bad ∧ #{ℓ | f ℓ = true} = 3 ^ r := by
  classical
  refine ⟨pow_le_card_of_treeStatus_eq_bad QRM15
    (fun z h1 h2 => QRM15.three_le_hammingNorm_logicalZ h1 h2) r, ?_⟩
  have hex : #{z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 |
      z ∈ QRM15.C_X.dual ∧ z ∉ QRM15.C_Z ∧ hammingNorm z = 3} = 35 :=
    QRM15.card_logicalZ_weight_three
  obtain ⟨z₀, hz₀⟩ : (Finset.univ.filter fun z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 =>
      z ∈ QRM15.C_X.dual ∧ z ∉ QRM15.C_Z ∧ hammingNorm z = 3).Nonempty := by
    rw [← Finset.card_pos, hex]
    norm_num
  obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hz₀).2
  obtain ⟨hb, hc⟩ := treeStatus_support_pow QRM15 h1 h2 r
  exact ⟨_, hb, hc.trans (by rw [h3])⟩


section TreeProb

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)

/-- The probability of a pattern of bad inputs when each input is bad independently with
probability `ε`. -/
def patternWeight (ε : ℝ) {r : ℕ} (f : (Fin r → ι) → Bool) : ℝ :=
  ∏ ℓ, if f ℓ then ε else 1 - ε

/-- The probability that `r` nested rounds of distillation with `C` end with outcome `s`, for
independent input errors of rate `ε`. -/
noncomputable def treeProb (ε : ℝ) (r : ℕ) (s : Outcome) : ℝ :=
  ∑ f : (Fin r → ι) → Bool, if treeStatus C r f = s then patternWeight ε f else 0

/-- Splitting the inputs of `r + 1` rounds into the input blocks of the first-round children. -/
def splitEquiv (r : ℕ) : ((Fin (r + 1) → ι) → Bool) ≃ (ι → (Fin r → ι) → Bool) where
  toFun f q ℓ := f (Fin.cons q ℓ)
  invFun g ℓ := g (ℓ 0) (Fin.tail ℓ)
  left_inv f := funext fun ℓ => by simp [Fin.cons_self_tail]
  right_inv g := funext fun q => funext fun ℓ => by simp

omit [DecidableEq ι] in
theorem patternWeight_succ (ε : ℝ) (r : ℕ) (f : (Fin (r + 1) → ι) → Bool) :
    patternWeight ε f = ∏ q, patternWeight ε (splitEquiv r f q) := by
  rw [patternWeight, ← Fintype.prod_equiv (Fin.consEquiv fun _ => ι)
    (fun p : ι × (Fin r → ι) => if f (Fin.cons p.1 p.2) then ε else 1 - ε) _ (fun p => rfl),
    Fintype.prod_prod_type]
  rfl

/-- **One more round of distillation**: the outcome probabilities after `r + 1` rounds are
obtained by feeding independent blocks with the outcome probabilities after `r` rounds into one
round of `C`. -/
theorem treeProb_succ (ε : ℝ) (r : ℕ) (s : Outcome) :
    treeProb C ε (r + 1) s =
      ∑ o : ι → Outcome, if combine C o = s then ∏ q, treeProb C ε r (o q) else 0 := by
  classical
  have hstep : ∀ g : ι → (Fin r → ι) → Bool,
      (if combine C (fun q => treeStatus C r (g q)) = s then ∏ q, patternWeight ε (g q) else 0) =
        ∑ o : ι → Outcome, if combine C o = s then
          ∏ q, (if treeStatus C r (g q) = o q then patternWeight ε (g q) else 0) else 0 := by
    intro g
    rw [Finset.sum_eq_single (fun q => treeStatus C r (g q))]
    · simp only [↓reduceIte]
    · intro o _ ho
      split_ifs with h
      · obtain ⟨q, hq⟩ : ∃ q, treeStatus C r (g q) ≠ o q := by
          by_contra hc
          push Not at hc
          exact ho (funext hc).symm
        exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [treeProb, ← (splitEquiv r).symm.sum_comp]
  rw [show (∑ g : ι → (Fin r → ι) → Bool,
      if treeStatus C (r + 1) ((splitEquiv r).symm g) = s then
        patternWeight ε ((splitEquiv r).symm g) else 0) =
      ∑ g : ι → (Fin r → ι) → Bool,
        if combine C (fun q => treeStatus C r (g q)) = s then ∏ q, patternWeight ε (g q)
          else 0 from Finset.sum_congr rfl fun g _ => by
        rw [patternWeight_succ, Equiv.apply_symm_apply]
        rfl]
  rw [Finset.sum_congr rfl fun g _ => hstep g, Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  split_ifs
  · simp only [treeProb]
    rw [Fintype.prod_sum]
  · simp

/-- An accepted round has no rejected child, so its children form a `Z`-error pattern `z`. -/
def ofPattern (z : ι → F2) : ι → Outcome := fun q => if z q = 1 then .bad else .good

omit [Fintype ι] [DecidableEq ι] in
theorem badVec_ofPattern (z : ι → F2) : badVec (ofPattern z) = z := by
  funext q
  rcases F2.eq_zero_or_eq_one (z q) with h | h <;> simp [badVec, ofPattern, h]

omit [Fintype ι] [DecidableEq ι] in
theorem ofPattern_injective : Function.Injective (ofPattern : (ι → F2) → ι → Outcome) :=
  fun z z' h => by rw [← badVec_ofPattern z, h, badVec_ofPattern]

omit [DecidableEq ι] in
open Classical in
theorem combine_ofPattern (z : ι → F2) :
    combine C (ofPattern z) =
      if z ∈ C.C_X.dual then (if z ∈ C.C_Z then .good else .bad) else .reject := by
  classical
  have hnr : ¬ ∃ q, ofPattern z q = .reject := by
    rintro ⟨q, hq⟩
    simp only [ofPattern] at hq
    split_ifs at hq
  simp only [combine, hnr, ↓reduceIte, badVec_ofPattern]

/-- Sums over child outcomes reduce to sums over `Z`-error patterns. -/
theorem sum_combine_eq (P : Outcome → ℝ) (s : Outcome) (hs : s ≠ .reject) :
    ∑ o : ι → Outcome, (if combine C o = s then ∏ q, P (o q) else 0) =
      ∑ z : ι → F2, if combine C (ofPattern z) = s then
        ∏ q, (if z q = 1 then P .bad else P .good) else 0 := by
  classical
  have hsupp : ∀ o ∉ Finset.univ.image (ofPattern (ι := ι)),
      (if combine C o = s then ∏ q, P (o q) else 0) = 0 := by
    intro o ho
    split_ifs with h
    · exfalso
      apply ho
      have hnr : ¬ ∃ q, o q = .reject := by
        intro hr
        simp [combine, hr] at h
        exact hs h.symm
      refine Finset.mem_image.2 ⟨badVec o, Finset.mem_univ _, funext fun q => ?_⟩
      push Not at hnr
      have := hnr q
      cases hoq : o q <;> simp_all [ofPattern, badVec]
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ _) fun o _ ho => hsupp o ho,
    Finset.sum_image fun z _ z' _ h => ofPattern_injective h]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [ofPattern]
  split_ifs <;> rfl

end TreeProb

/-! #### Iterated 15-to-1 distillation follows the 15-to-1 error polynomial -/

/-- The independent-error weight of a `Z`-error pattern on `QRM15`. -/
theorem faultWeight_eq_prod (e : ℝ) (Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) :
    faultWeight (fun _ => e) Φ = ∏ q, if F2.indicator Φ q = 1 then e else 1 - e := by
  classical
  have h : ∀ q, (if F2.indicator Φ q = 1 then e else 1 - e) = if q ∈ Φ then e else 1 - e := by
    intro q
    by_cases hq : q ∈ Φ <;> simp [F2.indicator, hq]
  rw [Finset.prod_congr rfl fun q _ => h q, Finset.prod_ite, faultWeight]
  have h1 : Finset.univ.filter (fun q => q ∈ Φ) = Φ := by ext; simp
  have h2 : Finset.univ.filter (fun q => q ∉ Φ) = Φᶜ := by ext; simp
  rw [h1, h2]


open Classical in
/-- The logical error weight of `QRM15` as a sum over `Z`-error patterns. -/
theorem logicalZErrProb_eq_sum (e : ℝ) :
    QRM15.logicalZErrProb e = ∑ z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2,
      if z ∈ QRM15.C_X.dual ∧ z ∉ QRM15.C_Z then ∏ q, (if z q = 1 then e else 1 - e) else 0 := by
  rw [QRM15.logicalZErrProb, Finset.sum_filter, ← Fintype.sum_equiv QRM15.faultVecEquiv
    (fun Φ => if F2.indicator Φ ∈ QRM15.C_X.dual ∧ F2.indicator Φ ∉ QRM15.C_Z then
      ∏ q, (if F2.indicator Φ q = 1 then e else 1 - e) else 0) _ (fun Φ => rfl)]
  simp_rw [faultWeight_eq_prod]

open Classical in
/-- The acceptance probability of `QRM15` as a sum over `Z`-error patterns. -/
theorem acceptProb_eq_sum' (e : ℝ) :
    QRM15.acceptProb e = ∑ z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2,
      if z ∈ QRM15.C_X.dual then ∏ q, (if z q = 1 then e else 1 - e) else 0 := by
  rw [QRM15.acceptProb, Finset.sum_filter, ← Fintype.sum_equiv QRM15.faultVecEquiv
    (fun Φ => if F2.indicator Φ ∈ QRM15.C_X.dual then
      ∏ q, (if F2.indicator Φ q = 1 then e else 1 - e) else 0) _ (fun Φ => rfl)]
  simp_rw [faultWeight_eq_prod]

open Classical in
/-- The acceptance probability of `QRM15`, split into the logical-error part and the good
part. -/
theorem acceptProb_eq_sum (e : ℝ) :
    QRM15.acceptProb e = QRM15.logicalZErrProb e + ∑ z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2,
      if z ∈ QRM15.C_X.dual ∧ z ∈ QRM15.C_Z then ∏ q, (if z q = 1 then e else 1 - e) else 0 := by
  rw [acceptProb_eq_sum', logicalZErrProb_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h1 : z ∈ QRM15.C_X.dual <;> by_cases h2 : z ∈ QRM15.C_Z <;> simp [h1, h2]

/-- Rescaling the outcome probabilities of a block to conditional ones. -/
theorem prod_ite_eq_pow_mul {B G : ℝ} (h : B + G ≠ 0) (z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) :
    ∏ q, (if z q = 1 then B else G) =
      (B + G) ^ 15 * ∏ q, (if z q = 1 then B / (B + G) else 1 - B / (B + G)) := by
  have h' : ∀ q, (if z q = 1 then B else G) =
      (B + G) * (if z q = 1 then B / (B + G) else 1 - B / (B + G)) := by
    intro q
    split_ifs
    · field_simp
    · field_simp
      ring
  rw [Finset.prod_congr rfl fun q _ => h' q, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, QRM15.card]

theorem treeProb_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (r : ℕ) (s : Outcome) :
    0 ≤ treeProb QRM15 ε r s :=
  Finset.sum_nonneg fun f _ => by
    split_ifs
    · exact Finset.prod_nonneg fun ℓ _ => by split_ifs <;> linarith
    · rfl

theorem treeProb_good_pos {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (r : ℕ) :
    0 < treeProb QRM15 ε r .good := by
  classical
  have hw : 0 < patternWeight ε (fun _ : Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0} => false) :=
    Finset.prod_pos fun ℓ _ => by simp; linarith
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun f =>
    if treeStatus QRM15 r f = .good then patternWeight ε f else 0)
    (fun f _ => by
      split_ifs
      · exact Finset.prod_nonneg fun ℓ _ => by split_ifs <;> linarith
      · rfl) (Finset.mem_univ (fun _ => false)))
  simp only [treeStatus_false, ↓reduceIte]
  exact hw

theorem treeProb_zero (ε : ℝ) (s : Outcome) :
    treeProb QRM15 ε 0 s = if s = .bad then ε else if s = .good then 1 - ε else 0 := by
  classical
  rw [treeProb, ← Fintype.sum_equiv
    (Equiv.funUnique (Fin 0 → {x : Fin 4 → ZMod 2 // x ≠ 0}) Bool).symm
    (fun b => if (if b then Outcome.bad else Outcome.good) = s then (if b then ε else 1 - ε)
      else 0)]
  · rw [Fintype.sum_bool]
    cases s <;> simp
  · intro b
    simp only [treeStatus, patternWeight, Fintype.prod_unique, Equiv.funUnique_symm_apply]
    rfl

open Classical in
theorem sum_combine_bad (B G : ℝ) (hBG : B + G ≠ 0) :
    (∑ z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2, if combine QRM15 (ofPattern z) = .bad then
        ∏ q, (if z q = 1 then B else G) else 0) =
      (B + G) ^ 15 * QRM15.logicalZErrProb (B / (B + G)) := by
  rw [logicalZErrProb_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [combine_ofPattern, prod_ite_eq_pow_mul hBG]
  by_cases h1 : z ∈ QRM15.C_X.dual <;> by_cases h2 : z ∈ QRM15.C_Z <;> simp [h1, h2]

open Classical in
theorem sum_combine_good (B G : ℝ) (hBG : B + G ≠ 0) :
    (∑ z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2, if combine QRM15 (ofPattern z) = .good then
        ∏ q, (if z q = 1 then B else G) else 0) =
      (B + G) ^ 15 *
        (QRM15.acceptProb (B / (B + G)) - QRM15.logicalZErrProb (B / (B + G))) := by
  rw [acceptProb_eq_sum, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [combine_ofPattern, prod_ite_eq_pow_mul hBG]
  by_cases h1 : z ∈ QRM15.C_X.dual <;> by_cases h2 : z ∈ QRM15.C_Z <;> simp [h1, h2]

/-- **Iterated (encoded) 15-to-1 distillation inherits the 15-to-1 error polynomial**
(Gottesman, Protocol 13.4, step 8, and the iteration discussion after it): for independent input
errors of rate `0 ≤ ε < 1`, the post-selected output error of `r` nested rounds,
`P(bad) / (P(bad) + P(good))`, equals `distill15Err ε r`, the `r`-fold iterate of the exact
15-to-1 map `ε ↦ ε_out`. The statement concerns only the logical bookkeeping, so it applies
verbatim when the magic states are encoded in an outer code `Q` and all Clifford operations are
performed by ideal gadgets of `Q`. -/
theorem treeError_eq_distill15Err {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (r : ℕ) :
    treeProb QRM15 ε r .bad / (treeProb QRM15 ε r .bad + treeProb QRM15 ε r .good) =
      distill15Err ε r := by
  classical
  induction r with
  | zero => simp [treeProb_zero]
  | succ r ih =>
    have hB := treeProb_nonneg h0 h1.le r .bad
    have hG := treeProb_good_pos h0 h1 r
    have hBG : treeProb QRM15 ε r .bad + treeProb QRM15 ε r .good ≠ 0 := by positivity
    have hK : 0 < (treeProb QRM15 ε r .bad + treeProb QRM15 ε r .good) ^ 15 := by positivity
    rw [treeProb_succ, treeProb_succ, sum_combine_eq QRM15 _ _ (by decide),
      sum_combine_eq QRM15 _ _ (by decide), sum_combine_bad _ _ hBG, sum_combine_good _ _ hBG,
      distill15Err_succ, ← ih, distill15Step, ← mul_add, add_sub_cancel,
      mul_div_mul_left _ _ hK.ne']

end Distillation
