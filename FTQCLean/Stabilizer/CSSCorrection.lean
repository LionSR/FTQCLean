/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import FTQCLean.Classical.Decoding
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Correcting `X` and `Z` errors separately in a CSS code

In a CSS code the bit flips and the phase flips are corrected independently. The `Z` checks
detect the `X` part `e_X` of a Pauli error `E = X^{e_X} Z^{e_Z}` through its classical syndrome,
and a classical decoder for the code of the `Z` checks returns a correction `ẽ_X` with the same
syndrome; the `X` checks and a decoder for the code of the `X` checks treat `e_Z` in the same
way. If `2 |e_X|` is less than the `X`-distance and `2 |e_Z|` less than the `Z`-distance, and the
decoders return words no heavier than the errors (for instance minimum-weight decoders), then
`e_X + ẽ_X` is an `X` stabilizer and `e_Z + ẽ_Z` a `Z` stabilizer, so that the correction
`Z^{ẽ_Z} X^{ẽ_X}` undoes `E` on every code state up to a global phase.

**Conventions.** The notes write `C_X`, `C_Z` for the classical codes checked by `H_X`, `H_Z`;
the library's `C.C_X`, `C.C_Z` are the row spaces of `H_X`, `H_Z`, that is the notes' `C_X⊥`,
`C_Z⊥`. The notes' distances `d_Z⊥ = min {|e| : e ∈ C_Z \ C_X⊥}` and
`d_X⊥ = min {|e| : e ∈ C_X \ C_Z⊥}` are `C.xDistance` and `C.zDistance`.

**Local fix (Part 2, §2.3, the decoders).** The notes assume that for every syndrome `s` there
is `ẽ` with that syndrome and `2 |ẽ| ≤ d_Z`. This fails in general: a syndrome need not be that
of any word (if `H_Z` does not have full rank), nor that of a light word. The proof of
Theorem 2.4 only uses `|ẽ_X + e_X| < d_Z⊥`, which holds as soon as `|ẽ_X| ≤ |e_X|`; this is
guaranteed by a minimum-weight decoder, which is the decoder used below. The proof in the notes
also uses `2 |ẽ_X| < d_Z` after assuming `2 |ẽ_X| ≤ d_Z`; the argument here does not need it.
Recorded in `docs/paper-gaps/trivedi_css_low_weight_preimage.tex`.

Source: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 2, §2.3, Theorem 2.4 and the error-correction procedure before it.

## Main definitions

* `CSSCode.cssCorrection HX HZ s`: the correction `Z^{ẽ_Z} X^{ẽ_X}` chosen by minimum-weight
  decoding of the two halves of the syndrome `s`.

## Main statements

* `CSSCode.add_mem_C_X_of_two_mul_lt_xDistance`, `CSSCode.add_mem_C_Z_of_two_mul_lt_zDistance`:
  the residual `X` and `Z` errors are stabilizers.
* `CSSCode.toSymp_mul_mem_hat_of_two_mul_lt`: the corrected error lies in the stabilizer up to a
  phase.
* `CSSCode.exists_toMatrix_mulVec_eq_of_two_mul_lt`: Theorem 2.4, for arbitrary decoders
  returning words of weight at most that of the error.
* `CSSCode.exists_toMatrix_cssCorrection_mulVec_eq`: Theorem 2.4 for the procedure of the notes,
  syndrome measurement and minimum-weight decoding of each half.
-/

open Matrix Module

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Pauli operator whose class lies in `S.hat` acts on the code space as a global phase
`i ^ k`. -/
theorem exists_toMatrix_mulVec_eq_of_toSymp_mem_hat {S : StabCode ι} {P : Pauli ι}
    (hP : P.toSymp ∈ S.hat) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    ∃ k : ZMod 4, Pauli.toMatrix P *ᵥ ψ = Complex.I ^ k.val • ψ := by
  obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 hP
  refine ⟨-a, ?_⟩
  have hPe : P = GenPauli.scalar (-a) * (GenPauli.scalar a * P) := by
    rw [← mul_assoc, ← GenPauli.scalar_add, neg_add_cancel, GenPauli.scalar_zero, one_mul]
  rw [hPe, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
    mem_codeSpace.1 hψ _ ha]

end StabCode

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- **Trivedi, NAT3045 (2026), Part 2, proof of Theorem 2.4 (the `X` part).** If the correction
`ẽ` has the same `Z`-syndrome as the `X` error `e` (`e + ẽ ∈ C_Z.dual`), is no heavier than `e`,
and `2 |e|` is less than the `X`-distance, then the residual `e + ẽ` is an `X` stabilizer. -/
theorem add_mem_C_X_of_two_mul_lt_xDistance (C : CSSCode ι) {e e' : ι → F2}
    (hs : e + e' ∈ C.C_Z.dual) (hw : hammingNorm e' ≤ hammingNorm e)
    (hd : ((2 * hammingNorm e : ℕ) : ℕ∞) < C.xDistance) : e + e' ∈ C.C_X := by
  by_contra hn
  have h1 : C.xDistance ≤ hammingNorm (e + e') :=
    iInf_le (fun x : {x : ι → F2 // x ∈ C.C_Z.dual ∧ x ∉ C.C_X} ↦ (hammingNorm x.val : ℕ∞))
      ⟨e + e', hs, hn⟩
  have h2 : hammingNorm (e + e') ≤ 2 * hammingNorm e := by
    have := hammingNorm_add_le e e'
    omega
  exact absurd (hd.trans_le (h1.trans (by exact_mod_cast h2))) (lt_irrefl _)

/-- **Trivedi, NAT3045 (2026), Part 2, proof of Theorem 2.4 (the `Z` part).** If the correction
`ẽ` has the same `X`-syndrome as the `Z` error `e` (`e + ẽ ∈ C_X.dual`), is no heavier than `e`,
and `2 |e|` is less than the `Z`-distance, then the residual `e + ẽ` is a `Z` stabilizer. -/
theorem add_mem_C_Z_of_two_mul_lt_zDistance (C : CSSCode ι) {e e' : ι → F2}
    (hs : e + e' ∈ C.C_X.dual) (hw : hammingNorm e' ≤ hammingNorm e)
    (hd : ((2 * hammingNorm e : ℕ) : ℕ∞) < C.zDistance) : e + e' ∈ C.C_Z :=
  C.dual.add_mem_C_X_of_two_mul_lt_xDistance hs hw hd

/-- **Trivedi, NAT3045 (2026), Part 2, Theorem 2.4 (Pauli form).** Let `E` be a Pauli error with
`2 |E.x|` less than the `X`-distance and `2 |E.z|` less than the `Z`-distance, and let `ẽ_X`,
`ẽ_Z` have the same syndromes as `E.x`, `E.z` and weights at most theirs. Then the corrected error
`Z^{ẽ_Z} X^{ẽ_X} E` is a stabilizer element up to a phase. -/
theorem toSymp_mul_mem_hat_of_two_mul_lt (C : CSSCode ι) {E : Pauli ι} {dX dZ : ι → F2}
    (hsX : E.x + dX ∈ C.C_Z.dual) (hwX : hammingNorm dX ≤ hammingNorm E.x)
    (hX : ((2 * hammingNorm E.x : ℕ) : ℕ∞) < C.xDistance)
    (hsZ : E.z + dZ ∈ C.C_X.dual) (hwZ : hammingNorm dZ ≤ hammingNorm E.z)
    (hZ : ((2 * hammingNorm E.z : ℕ) : ℕ∞) < C.zDistance) :
    (Pauli.ofZ dZ * Pauli.ofX dX * E).toSymp ∈ C.toStabCode.hat := by
  rw [mem_hat_toStabCode]
  simp only [GenPauli.toSymp_mul, map_add, GenPauli.x_toSymp, GenPauli.z_toSymp,
    GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofZ_x, GenPauli.ofZ_z, zero_add, add_zero]
  exact ⟨add_comm E.x dX ▸ C.add_mem_C_X_of_two_mul_lt_xDistance hsX hwX hX,
    add_comm E.z dZ ▸ C.add_mem_C_Z_of_two_mul_lt_zDistance hsZ hwZ hZ⟩

variable [DecidableEq ι]

/-- **Trivedi, NAT3045 (2026), Part 2, Theorem 2.4.** Let `E` be a Pauli error with
`2 |E.x| < d_Z⊥` and `2 |E.z| < d_X⊥` (the `X`- and `Z`-distances of `C`), and let `ẽ_X`, `ẽ_Z`
be the outputs of decoders that return words with the same syndromes as `E.x`, `E.z` and of
weight at most theirs. Applying `X^{ẽ_X}` and then `Z^{ẽ_Z}` to `E |ψ⟩` gives back `|ψ⟩` up to a
global phase, for every code state `|ψ⟩`. -/
theorem exists_toMatrix_mulVec_eq_of_two_mul_lt (C : CSSCode ι) {E : Pauli ι} {dX dZ : ι → F2}
    (hsX : E.x + dX ∈ C.C_Z.dual) (hwX : hammingNorm dX ≤ hammingNorm E.x)
    (hX : ((2 * hammingNorm E.x : ℕ) : ℕ∞) < C.xDistance)
    (hsZ : E.z + dZ ∈ C.C_X.dual) (hwZ : hammingNorm dZ ≤ hammingNorm E.z)
    (hZ : ((2 * hammingNorm E.z : ℕ) : ℕ∞) < C.zDistance)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ C.toStabCode.codeSpace) :
    ∃ k : ZMod 4, Pauli.toMatrix (Pauli.ofZ dZ) *ᵥ (Pauli.toMatrix (Pauli.ofX dX) *ᵥ
      (Pauli.toMatrix E *ᵥ ψ)) = Complex.I ^ k.val • ψ := by
  obtain ⟨k, hk⟩ := StabCode.exists_toMatrix_mulVec_eq_of_toSymp_mem_hat
    (C.toSymp_mul_mem_hat_of_two_mul_lt hsX hwX hX hsZ hwZ hZ) hψ
  refine ⟨k, ?_⟩
  rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hk
  exact hk

/-! ### The procedure with check matrices and minimum-weight decoders -/

section Check

variable {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]

/-- The correction of the CSS error-correction procedure: from the measured syndrome `s`, whose
`X`-check half `s ∘ Sum.inl` detects `Z` errors and whose `Z`-check half `s ∘ Sum.inr` detects
`X` errors, decode each half with a minimum-weight decoder and apply `X^{ẽ_X}` followed by
`Z^{ẽ_Z}` (Trivedi, NAT3045 (2026), Part 2, §2.3, steps (1) and (2)). -/
noncomputable def cssCorrection (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (s : ρX ⊕ ρZ → F2) : Pauli ι :=
  Pauli.ofZ (LinearCode.minWeightDecoder HX (s ∘ Sum.inl)) *
    Pauli.ofX (LinearCode.minWeightDecoder HZ (s ∘ Sum.inr))

omit [DecidableEq ι] in
/-- A word and its minimum-weight decoding have the same syndrome. -/
theorem add_minWeightDecoder_mem_dual {ρ : Type*} (H : Matrix ρ ι F2) (e : ι → F2) :
    e + LinearCode.minWeightDecoder H (H *ᵥ e) ∈ (LinearCode.ofGenerator H).dual := by
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, Matrix.mulVec_add,
    LinearCode.mulVec_minWeightDecoder ⟨e, rfl⟩]
  funext i
  exact CharTwo.add_self_eq_zero _

/-- **Trivedi, NAT3045 (2026), Part 2, Theorem 2.4, for the procedure of §2.3.** For the CSS
code with check matrices `H_X`, `H_Z` and a Pauli error `E` with `2 |E.x| < d_Z⊥` and
`2 |E.z| < d_X⊥`, measuring the checks and applying the minimum-weight corrections maps `E |ψ⟩`
to `|ψ⟩` up to a global phase, for every code state `|ψ⟩`. -/
theorem exists_toMatrix_cssCorrection_mulVec_eq (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0) {E : Pauli ι}
    (hX : ((2 * hammingNorm E.x : ℕ) : ℕ∞) < (ofCheck HX HZ h).xDistance)
    (hZ : ((2 * hammingNorm E.z : ℕ) : ℕ∞) < (ofCheck HX HZ h).zDistance)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ (ofCheck HX HZ h).toStabCode.codeSpace) :
    ∃ k : ZMod 4, Pauli.toMatrix
      (cssCorrection HX HZ (Pauli.syndrome (checkGenerators HX HZ) E)) *ᵥ
        (Pauli.toMatrix E *ᵥ ψ) = Complex.I ^ k.val • ψ := by
  rw [cssCorrection, syndrome_checkGenerators]
  obtain ⟨k, hk⟩ := (ofCheck HX HZ h).exists_toMatrix_mulVec_eq_of_two_mul_lt (E := E)
    (add_minWeightDecoder_mem_dual HZ E.x) (LinearCode.hammingNorm_minWeightDecoder_le rfl) hX
    (add_minWeightDecoder_mem_dual HX E.z) (LinearCode.hammingNorm_minWeightDecoder_le rfl) hZ hψ
  refine ⟨k, ?_⟩
  rw [map_mul, ← Matrix.mulVec_mulVec]
  exact hk

end Check

end CSSCode
