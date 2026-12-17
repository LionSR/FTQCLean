/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.VerifiableSharingVerification
import FTQCLean.Quantum.EntanglementDistillation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Verifiable quantum secret sharing: the two-basis verification

`FTQCLean.Crypto.VerifiableSharingVerification` proves the soundness of the dealer verification
of the verifiable quantum secret sharing (VQSS) of Crépeau, Gottesman and Smith for **one** check
in the computational basis on quantum states, and for both checks only in the Pauli-frame
picture. It leaves out the quantum analysis of the two checks together: the transversal
operation of the phase check shifts the data by the computational value of its ancilla, so a
cheating ancilla can spoil the bit frame of the data after the bit check has been passed. This
file proves the soundness of one round of **both checks on arbitrary quantum states**.

**The protocol** (`VQSS.Registers2`, `VQSS.afterChecks`). The dealer distributes the data shares
`x`, the shares `b` of a phase-check ancilla and the shares `a` of a bit-check ancilla; it may
keep, together with the cheaters, an environment `E` (purifications). The players run:
1. the **joint bit check** (`VQSS.JointBitPasses`): with uniformly random `r = (r₁, r₂)`, the
   transversal map `|x, b, a⟩ ↦ |x, b, a + r₁ x + r₂ b⟩`, measurement of `a` in the computational
   basis, broadcast; it passes if the broadcast word is a codeword of `CX` (the cheaters may lie
   about their sites). The phase-check ancilla is bit-checked together with the data;
2. the **phase check**: with uniformly random `s`, the transversal map
   `|x, b⟩ ↦ |x - s b, b⟩` (`VQSS.phaseShift`), measurement of `b` in the Fourier basis of the
   character `ψ`, broadcast; it passes if the outcome is a codeword of `CZ`
   (`VQSS.fourierPassProj`).

**Bit frame** (`VQSS.average_afterChecks_bad_le`). Averaged over `(r₁, r₂, s)`, the probability
that both checks pass and the **final** data does not agree with a codeword of `CX` on the
honest sites is at most `1/|F|` times the probability that `x` or `b` did not agree initially.
This holds for every projector measured on the phase ancilla. The phase check cannot spoil the
bit frame because `b` was bit-checked: if `x` and `b` agree with codewords on the honest sites,
so does `x - s b` (`VQSS.AgreesOn.sub_smul`); and if `x` or `b` does not agree, at most `|F|` of
the `|F|²` pairs `(r₁, r₂)` pass (`VQSS.card_agreesOn_add_smul_add_smul_le`). A projector on the
phase ancilla commuting with the data projector does not increase its weight
(`VQSS.re_trace_mul_conj_proj_le`).

**Phase frame** (`VQSS.sum_fourierBad_phaseCheck_le`, `VQSS.average_afterChecks_fourierBad_le`).
In the Fourier frame (`VQSS.fourierMat`, unitary by the character sums
`VQSS.sum_addChar_dotProduct`), the transversal map of the phase check is
`|x̂, b̂⟩ ↦ |x̂, b̂ + s x̂⟩` (`VQSS.fourierFrame_mul_submatrix_phaseShift`): it leaves the Fourier
frame of the data unchanged and is the computational-basis check in that frame. So for every
state entering the phase check, averaged over `s`, the probability that it passes while the
data is inconsistent with `CZ` in the Fourier basis is at most `1/|F|` times the probability of
that inconsistency; the bit check before it only lowers the weight.

**Both** (`VQSS.average_afterChecks_bad_or_fourierBad_le`): for every state of trace one,
averaged over the coefficients, the probability that both checks pass while the final data is
inconsistent in either frame is at most `2/|F|`. A nontrivial character exists over every prime
field (`VQSS.stdAddChar_ne_one`).

Restrictions. One round of checks with one ancilla per basis; the bit-check ancilla `a` is not
itself phase-checked, so the statement is about the frames of the data at the end, not about the
post-measurement state of the ancillas; repetition for soundness amplification, the full
interleaved CGS schedule and the simulation-based security of VQSS are not formalized. The
consistency notion is agreement with a codeword on the honest sites, in each frame separately,
as in `VQSS.AgreesOn`.

Sources:
* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138, Section 3.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only).

## Main definitions

* `VQSS.Registers2`, `VQSS.JointBitPasses`, `VQSS.phaseShift`, `VQSS.onPhaseAncilla`,
  `VQSS.afterChecks`: the two checks.
* `VQSS.fourierMat`, `VQSS.fourierFrame`, `VQSS.fourierShift`, `VQSS.fourierPassProj`,
  `VQSS.fourierBadData`: the Fourier frame.

## Main statements

* `VQSS.average_afterChecks_bad_le`: bit-frame soundness of both checks.
* `VQSS.sum_fourierBad_phaseCheck_le`, `VQSS.average_afterChecks_fourierBad_le`: phase-frame
  soundness.
* `VQSS.average_afterChecks_bad_or_fourierBad_le`: both frames, `2/|F|`.
-/

open Finset Matrix
open scoped ComplexOrder Kronecker

namespace VQSS

variable {F : Type} [Field F]

/-! ### Linear algebra of the checks -/

section Algebra

variable {ι : Type}

/-- Agreement is preserved by `x - s b`. -/
theorem AgreesOn.sub_smul {C : Submodule F (ι → F)} {H : Finset ι} {x b : ι → F}
    (hx : AgreesOn C H x) (hb : AgreesOn C H b) (s : F) : AgreesOn C H (x - s • b) := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact hx.add_smul hb (-s)

/-- **Soundness of the joint bit check.** If the data `x` or the phase-check ancilla `b` does not
agree with a codeword on the honest sites, then for every bit-check ancilla `a` at most `|F|` of
the `|F|²` coefficient pairs `(r₁, r₂)` make `a + r₁ x + r₂ b` agree with a codeword. -/
theorem card_agreesOn_add_smul_add_smul_le [Fintype F] {C : Submodule F (ι → F)}
    {H : Finset ι} {x b : ι → F} (hbad : ¬ AgreesOn C H x ∨ ¬ AgreesOn C H b) (a : ι → F)
    [DecidablePred fun r : F × F => AgreesOn C H (a + r.1 • x + r.2 • b)] :
    #{r : F × F | AgreesOn C H (a + r.1 • x + r.2 • b)} ≤ Fintype.card F := by
  classical
  rcases hbad with hx | hb
  · calc #{r : F × F | AgreesOn C H (a + r.1 • x + r.2 • b)}
        = ∑ r₂ : F, #{r₁ : F | AgreesOn C H ((a + r₂ • b) + r₁ • x)} := by
          rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          exact if_congr (Iff.of_eq (by rw [add_right_comm])) rfl rfl
      _ ≤ ∑ _r₂ : F, 1 := Finset.sum_le_sum fun r₂ _ => card_agreesOn_add_smul_le_one hx _
      _ = Fintype.card F := by simp
  · calc #{r : F × F | AgreesOn C H (a + r.1 • x + r.2 • b)}
        = ∑ r₁ : F, #{r₂ : F | AgreesOn C H ((a + r₁ • x) + r₂ • b)} := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.card_filter]
          exact Finset.sum_congr rfl fun r₂ _ => if_congr Iff.rfl rfl rfl
      _ ≤ ∑ _r₁ : F, 1 := Finset.sum_le_sum fun r₁ _ => card_agreesOn_add_smul_le_one hb _
      _ = Fintype.card F := by simp

end Algebra

/-! ### Diagonal estimates -/

section Diagonal

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- **A check passing on at most `K` coefficients** (the multiplicity version of
`VQSS.sum_re_trace_bad_pass_le`). -/
theorem sum_re_trace_bad_pass_le_mul {R : Type} [Fintype R] (bad : Ω → Prop)
    [DecidablePred bad] (pass : R → Ω → Prop) [∀ r, DecidablePred (pass r)] (K : ℕ)
    (hsound : ∀ ω, bad ω → #{r | pass r ω} ≤ K) {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef) :
    ∑ r, (diagProj bad * (diagProj (pass r) * ρ * diagProj (pass r))).trace.re ≤
      K * (diagProj bad * ρ).trace.re := by
  classical
  have hdiag : ∀ ω, 0 ≤ (ρ ω ω).re := fun ω => by
    have := hρ.diag_nonneg (i := ω)
    exact (Complex.nonneg_iff.1 this).1
  have hrhs : (diagProj bad * ρ).trace.re = ∑ ω, if bad ω then (ρ ω ω).re else 0 := by
    simp only [diagProj, Matrix.trace, Matrix.diag, diagonal_mul, Complex.re_sum]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  simp only [trace_diagProj_mul_conj, Complex.re_sum, hrhs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_le_sum fun ω _ => ?_
  by_cases hb : bad ω
  · simp only [hb, true_and, ↓reduceIte]
    calc ∑ r, (if pass r ω then ρ ω ω else 0).re
        = #{r | pass r ω} * (ρ ω ω).re := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
      _ ≤ K * (ρ ω ω).re := by
          refine mul_le_mul_of_nonneg_right ?_ (hdiag ω)
          exact_mod_cast hsound ω hb
  · simp [hb]

/-- The weight of a positive operator on a larger set of basis states is larger. -/
theorem re_trace_diagProj_mul_mono {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ω, P ω → Q ω) {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef) :
    (diagProj P * ρ).trace.re ≤ (diagProj Q * ρ).trace.re := by
  simp only [diagProj, Matrix.trace, Matrix.diag, diagonal_mul, Complex.re_sum]
  refine sum_le_sum fun ω _ => ?_
  have h0 : 0 ≤ (ρ ω ω).re := (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := ω))).1
  by_cases hP : P ω
  · simp [hP, hPQ ω hP]
  · by_cases hQ : Q ω <;> simp [hP, hQ, h0]

/-- The weight on `Q` after a permutation `u` of the basis states is the weight on `Q ∘ u`. -/
theorem trace_diagProj_mul_submatrix (u : Ω ≃ Ω) (Q : Ω → Prop) [DecidablePred Q]
    (Y : Matrix Ω Ω ℂ) :
    (diagProj Q * Y.submatrix u.symm u.symm).trace =
      (diagProj (fun ω => Q (u ω)) * Y).trace := by
  simp only [diagProj, Matrix.trace, Matrix.diag, diagonal_mul, submatrix_apply, ite_mul,
    one_mul, zero_mul]
  rw [← u.sum_comp]
  simp only [Equiv.symm_apply_apply]

omit [DecidableEq Ω] in
/-- **A projector that commutes with a diagonal projector does not increase its weight**: if `D`
and `P` are commuting orthogonal projectors and `Y ≥ 0`, then `tr(D P Y P) ≤ tr(D Y)`. -/
theorem re_trace_mul_conj_proj_le {D P Y : Matrix Ω Ω ℂ} (hD : Dᴴ = D) (hDD : D * D = D)
    (hP : Pᴴ = P) (hPP : P * P = P) (hDP : D * P = P * D) (hY : Y.PosSemidef) :
    (D * (P * Y * P)).trace.re ≤ (D * Y).trace.re := by
  classical
  set Q := D * (1 - P)
  have hQh : Qᴴ = Q := by
    simp only [Q, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hD, hP]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hDP]
  have hc : (1 - P) * D = D * (1 - P) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hDP]
  have hidem : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hQQ : Q * Q = Q := by
    calc D * (1 - P) * (D * (1 - P)) = D * ((1 - P) * D) * (1 - P) := by
          simp only [Matrix.mul_assoc]
      _ = (D * D) * ((1 - P) * (1 - P)) := by
          rw [hc]
          simp only [Matrix.mul_assoc]
      _ = D * (1 - P) := by rw [hDD, hidem]
  have h1 : (D * (P * Y * P)).trace = (D * P * Y).trace := by
    calc (D * (P * Y * P)).trace = (P * (D * P * Y)).trace := by
          rw [trace_mul_comm P]
          simp only [Matrix.mul_assoc]
      _ = (P * D * P * Y).trace := by simp only [Matrix.mul_assoc]
      _ = (D * P * P * Y).trace := by rw [← hDP]
      _ = (D * P * Y).trace := by rw [Matrix.mul_assoc D P P, hPP]
  have h2 : (D * Y).trace = (D * P * Y).trace + (Q * Y).trace := by
    rw [← trace_add, ← Matrix.add_mul]
    simp only [Q, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
  have h3 : 0 ≤ (Q * Y).trace.re := by
    have hpsd := hY.conjTranspose_mul_mul_same Q
    rw [hQh] at hpsd
    have := (Complex.nonneg_iff.1 hpsd.trace_nonneg).1
    rwa [trace_mul_comm (Q * Y) Q, ← Matrix.mul_assoc, hQQ] at this
  rw [h1, h2, Complex.add_re]
  linarith

omit [Fintype Ω] in
theorem conjTranspose_diagProj (Q : Ω → Prop) [DecidablePred Q] :
    (diagProj Q)ᴴ = diagProj Q := by
  rw [diagProj, diagonal_conjTranspose]
  congr 1
  funext ω
  split_ifs <;> simp [*]

theorem diagProj_mul_self (Q : Ω → Prop) [DecidablePred Q] :
    diagProj Q * diagProj Q = diagProj Q := by
  rw [diagProj, diagonal_mul_diagonal]
  congr 1
  funext ω
  split_ifs <;> simp

theorem posSemidef_diagProj_mul_mul (Q : Ω → Prop) [DecidablePred Q] {ρ : Matrix Ω Ω ℂ}
    (hρ : ρ.PosSemidef) : (diagProj Q * ρ * diagProj Q).PosSemidef := by
  have h := hρ.mul_mul_conjTranspose_same (diagProj Q)
  rwa [conjTranspose_diagProj] at h

omit [Fintype Ω] in
theorem diagProj_true : diagProj (fun _ : Ω => True) = 1 := by
  rw [diagProj]
  simp

/-- A positive operator has at most its trace on a diagonal projector. -/
theorem re_trace_diagProj_mul_le (Q : Ω → Prop) [DecidablePred Q] {ρ : Matrix Ω Ω ℂ}
    (hρ : ρ.PosSemidef) : (diagProj Q * ρ).trace.re ≤ ρ.trace.re := by
  have h := re_trace_diagProj_mul_mono (P := Q) (Q := fun _ => True) (fun _ _ => trivial) hρ
  rwa [diagProj_true, Matrix.one_mul] at h

/-- A check does not increase the trace. -/
theorem re_trace_diagProj_mul_mul_le (Q : Ω → Prop) [DecidablePred Q] {ρ : Matrix Ω Ω ℂ}
    (hρ : ρ.PosSemidef) : (diagProj Q * ρ * diagProj Q).trace.re ≤ ρ.trace.re := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, diagProj_mul_self]
  exact re_trace_diagProj_mul_le Q hρ

end Diagonal

/-! ### The two checks on quantum states -/

section TwoBasis

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F]

/-- The registers of the two-basis verification: the data shares `x` and the shares `b` of the
phase-check ancilla, then the shares `a` of the bit-check ancilla and the environment `E` of the
dealer and of the cheaters (who may hold purifications). All shares are in the computational
basis of the players' `F`-valued qudits. -/
abbrev Registers2 (F ι E : Type) : Type := ((ι → F) × (ι → F)) × ((ι → F) × E)

/-- **The joint bit check** with coefficients `r = (r₁, r₂)` passes on the basis state `ω`: the
players apply the transversal map `|x, b, a⟩ ↦ |x, b, a + r₁ x + r₂ b⟩`, measure the bit-check
ancilla in the computational basis and broadcast the outcome, which must be a codeword (the
cheaters may lie about their own sites). The phase-check ancilla is bit-checked together with
the data. -/
def JointBitPasses (C : Submodule F (ι → F)) (H : Finset ι) (r : F × F)
    (ω : Registers2 F ι E) : Prop :=
  AgreesOn C H (ω.2.1 + r.1 • ω.1.1 + r.2 • ω.1.2)

/-- **The transversal operation of the phase check** with coefficient `s`, as a permutation of
the computational basis: `|x, b⟩ ↦ |x - s b, b⟩`. In the Fourier basis it is the map
`|x̂, b̂⟩ ↦ |x̂, b̂ + s x̂⟩`, which copies `s` times the phase frame of the data onto the ancilla;
in the computational basis it **shifts the data by the ancilla's value**. -/
def phaseShift (s : F) : Registers2 F ι E ≃ Registers2 F ι E where
  toFun ω := ((ω.1.1 - s • ω.1.2, ω.1.2), ω.2)
  invFun ω := ((ω.1.1 + s • ω.1.2, ω.1.2), ω.2)
  left_inv ω := by simp
  right_inv ω := by simp

/-- A measurement projector `P` acting on the phase-check ancilla only. For the phase check, `P`
is the projector onto the Fourier-basis outcomes that are codewords on the honest sites; the
statements below hold for any projector. -/
noncomputable def onPhaseAncilla (P : Matrix (ι → F) (ι → F) ℂ) :
    Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ :=
  ((1 : Matrix (ι → F) (ι → F) ℂ) ⊗ₖ P) ⊗ₖ (1 : Matrix ((ι → F) × E) ((ι → F) × E) ℂ)

open Classical in
/-- **The state after both checks**, unnormalized: projection on the passing outcomes of the
joint bit check with coefficients `r`, the transversal operation of the phase check with
coefficient `s` (conjugation by a permutation unitary), and the projection `P` on the passing
outcomes of the phase-check measurement. -/
noncomputable def afterChecks (C : Submodule F (ι → F)) (H : Finset ι)
    (P : Matrix (ι → F) (ι → F) ℂ) (r : F × F) (s : F)
    (ρ : Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ) :
    Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ :=
  onPhaseAncilla P * ((diagProj (JointBitPasses C H r) * ρ *
    diagProj (JointBitPasses C H r)).submatrix (phaseShift s).symm (phaseShift s).symm) *
    onPhaseAncilla P

omit [Field F] [DecidableEq ι] [Fintype E] [Fintype F] in
theorem conjTranspose_onPhaseAncilla {P : Matrix (ι → F) (ι → F) ℂ}
    (hP : Pᴴ = P) : (onPhaseAncilla (E := E) P)ᴴ = onPhaseAncilla P := by
  simp only [onPhaseAncilla, conjTranspose_kronecker, conjTranspose_one, hP]

omit [Field F] in
theorem onPhaseAncilla_mul_self {P : Matrix (ι → F) (ι → F) ℂ} (hPP : P * P = P) :
    onPhaseAncilla (E := E) P * onPhaseAncilla P = onPhaseAncilla P := by
  simp only [onPhaseAncilla, ← mul_kronecker_mul, Matrix.mul_one, hPP]

omit [Field F] in
/-- A measurement of the phase-check ancilla commutes with any projector diagonal in the data. -/
theorem diagProj_data_mul_onPhaseAncilla (Q : (ι → F) → Prop) [DecidablePred Q]
    (P : Matrix (ι → F) (ι → F) ℂ) :
    diagProj (fun ω : Registers2 F ι E => Q ω.1.1) * onPhaseAncilla P =
      onPhaseAncilla P * diagProj (fun ω : Registers2 F ι E => Q ω.1.1) := by
  ext ⟨⟨x, b⟩, ⟨a, e⟩⟩ ⟨⟨x', b'⟩, ⟨a', e'⟩⟩
  simp only [diagProj, diagonal_mul, mul_diagonal, onPhaseAncilla, kroneckerMap_apply,
    Matrix.one_apply]
  by_cases hx : x = x'
  · subst hx
    ring
  · simp [hx]

open Classical in
/-- **Bit-frame soundness of the two-basis verification of VQSS** (Crépeau-Gottesman-Smith
2002, Section 3). Let a cheating dealer prepare **any** joint state `ρ` of the data shares, the
phase-check ancilla, the bit-check ancilla and the environment it shares with the cheaters. The
players run the joint bit check with uniformly random coefficients `(r₁, r₂)` (the bit-check
ancilla absorbs `r₁ x + r₂ b`), then the phase check with a uniformly random coefficient `s`,
whose transversal operation shifts the data by `-s b` in the computational basis, then measure
the phase-check ancilla with any projector `P`. Averaged over `(r₁, r₂, s)`, the probability that
both checks pass and the **final** data does not agree with a codeword of `C` on the honest sites
is at most `1/|F|` times the probability that the data or the phase-check ancilla did not agree
initially. The phase check cannot spoil the bit frame because its ancilla was bit-checked with
the data: if `x` and `b` agree with codewords on the honest sites, so does `x - s b`. -/
theorem average_afterChecks_bad_le (C : Submodule F (ι → F)) (H : Finset ι)
    {P : Matrix (ι → F) (ι → F) ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    {ρ : Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ} (hρ : ρ.PosSemidef) :
    ((Fintype.card F : ℝ) ^ 3)⁻¹ * ∑ r : F × F, ∑ s : F,
        (diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn C H ω.1.1) *
          afterChecks C H P r s ρ).trace.re ≤
      (Fintype.card F : ℝ)⁻¹ * (diagProj (fun ω : Registers2 F ι E =>
        ¬ AgreesOn C H ω.1.1 ∨ ¬ AgreesOn C H ω.1.2) * ρ).trace.re := by
  classical
  set bad : Registers2 F ι E → Prop := fun ω => ¬ AgreesOn C H ω.1.1 ∨ ¬ AgreesOn C H ω.1.2
  set σ : F × F → Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ := fun r =>
    diagProj (JointBitPasses C H r) * ρ * diagProj (JointBitPasses C H r)
  have hσ : ∀ r, (σ r).PosSemidef := fun r => posSemidef_diagProj_mul_mul _ hρ
  have hterm : ∀ r s, (diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn C H ω.1.1) *
      afterChecks C H P r s ρ).trace.re ≤ (diagProj bad * σ r).trace.re := by
    intro r s
    calc (diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn C H ω.1.1) *
          afterChecks C H P r s ρ).trace.re
        ≤ (diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn C H ω.1.1) *
            (σ r).submatrix (phaseShift s).symm (phaseShift s).symm).trace.re :=
          re_trace_mul_conj_proj_le (conjTranspose_diagProj _) (diagProj_mul_self _)
            (conjTranspose_onPhaseAncilla hP) (onPhaseAncilla_mul_self hPP)
            (diagProj_data_mul_onPhaseAncilla (fun x => ¬ AgreesOn C H x) P)
            ((hσ r).submatrix _)
      _ = (diagProj (fun ω => ¬ AgreesOn C H (phaseShift s ω).1.1) * σ r).trace.re := by
          rw [trace_diagProj_mul_submatrix]
      _ ≤ (diagProj bad * σ r).trace.re := by
          refine re_trace_diagProj_mul_mono (fun ω hω => ?_) (hσ r)
          by_contra h
          simp only [bad, not_or, not_not] at h
          exact hω (h.1.sub_smul h.2 s)
  have hcount : ∀ ω, bad ω → #{r : F × F | JointBitPasses C H r ω} ≤ Fintype.card F :=
    fun ω hω => card_agreesOn_add_smul_add_smul_le hω ω.2.1
  have hsum := sum_re_trace_bad_pass_le_mul bad (JointBitPasses C H) (Fintype.card F) hcount hρ
  have hF : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  calc ((Fintype.card F : ℝ) ^ 3)⁻¹ * ∑ r : F × F, ∑ s : F,
        (diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn C H ω.1.1) *
          afterChecks C H P r s ρ).trace.re
      ≤ ((Fintype.card F : ℝ) ^ 3)⁻¹ * ∑ r : F × F, ∑ _s : F, (diagProj bad * σ r).trace.re :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun s _ => hterm r s)
          (by positivity)
    _ = ((Fintype.card F : ℝ) ^ 3)⁻¹ * (Fintype.card F *
          ∑ r : F × F, (diagProj bad * σ r).trace.re) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ ((Fintype.card F : ℝ) ^ 3)⁻¹ * (Fintype.card F *
          (Fintype.card F * (diagProj bad * ρ).trace.re)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hF.le) (by positivity)
    _ = (Fintype.card F : ℝ)⁻¹ * (diagProj bad * ρ).trace.re := by
        field_simp

end TwoBasis

/-! ### The Fourier frame -/

section Fourier

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F]

/-- **Character sums**: for a nontrivial additive character `ψ` of `F`,
`∑_x ψ(u · x) = |F|^n [u = 0]`. -/
theorem sum_addChar_dotProduct {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (u : ι → F) :
    ∑ x : ι → F, ψ (u ⬝ᵥ x) = if u = 0 then (Fintype.card (ι → F) : ℂ) else 0 := by
  split_ifs with hu
  · subst hu
    simp
  · obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    have hx₀ : u ⬝ᵥ Pi.single i (c / u i) = c := by
      rw [dotProduct_single, mul_div_cancel₀ _ hi]
    have h := Equiv.sum_comp (Equiv.addLeft (Pi.single i (c / u i) : ι → F))
      fun x => ψ (u ⬝ᵥ x)
    simp only [Equiv.coe_addLeft, dotProduct_add, AddChar.map_add_eq_mul, hx₀,
      ← Finset.mul_sum] at h
    exact eq_zero_of_mul_eq_self_left hc h

/-- **The quantum Fourier transform** of `n` qudits of dimension `|F|`, with the character `ψ`:
`⟨ŷ|W|x⟩ = |F|^{-n/2} ψ(ŷ · x)`. Its rows are the Fourier-basis states (complex conjugated). -/
noncomputable def fourierMat (ψ : AddChar F ℂ) : Matrix (ι → F) (ι → F) ℂ :=
  fun y x => BellPair.amp (ι → F) * ψ (y ⬝ᵥ x)

omit [Fintype F] [DecidableEq F] in
theorem star_addChar [Finite F] (ψ : AddChar F ℂ) (t : F) : star (ψ t) = ψ (-t) :=
  (AddChar.map_neg_eq_conj ψ t).symm

/-- The quantum Fourier transform is unitary. -/
theorem fourierMat_mul_conjTranspose {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    fourierMat (ι := ι) ψ * (fourierMat ψ)ᴴ = 1 := by
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, fourierMat, star_mul', BellPair.star_amp,
    star_addChar]
  have h : ∀ x : ι → F, BellPair.amp (ι → F) * ψ (y ⬝ᵥ x) *
      (BellPair.amp (ι → F) * ψ (-(y' ⬝ᵥ x))) =
      BellPair.amp (ι → F) * BellPair.amp (ι → F) * ψ ((y - y') ⬝ᵥ x) := fun x => by
    rw [sub_dotProduct, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [h, ← Finset.mul_sum, sum_addChar_dotProduct hψ, BellPair.amp_mul_amp, sub_eq_zero,
    Matrix.one_apply]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · exact mul_zero _

theorem conjTranspose_fourierMat_mul {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (fourierMat (ι := ι) ψ)ᴴ * fourierMat ψ = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, fourierMat, star_mul', BellPair.star_amp,
    star_addChar]
  have h : ∀ y : ι → F, BellPair.amp (ι → F) * ψ (-(y ⬝ᵥ x)) *
      (BellPair.amp (ι → F) * ψ (y ⬝ᵥ x')) =
      BellPair.amp (ι → F) * BellPair.amp (ι → F) * ψ ((x' - x) ⬝ᵥ y) := fun y => by
    rw [sub_dotProduct, dotProduct_comm x', dotProduct_comm x, sub_eq_neg_add,
      AddChar.map_add_eq_mul]
    ring
  simp only [h, ← Finset.mul_sum, sum_addChar_dotProduct hψ, BellPair.amp_mul_amp, sub_eq_zero,
    Matrix.one_apply]
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact mul_zero _

/-- The change to the Fourier frame of the data and of the phase-check ancilla. -/
noncomputable def fourierFrame (ψ : AddChar F ℂ) :
    Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ :=
  (fourierMat ψ ⊗ₖ fourierMat ψ) ⊗ₖ (1 : Matrix ((ι → F) × E) ((ι → F) × E) ℂ)

theorem fourierFrame_mul_conjTranspose {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    fourierFrame (ι := ι) (E := E) ψ * (fourierFrame ψ)ᴴ = 1 := by
  simp only [fourierFrame, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    fourierMat_mul_conjTranspose hψ, Matrix.mul_one, one_kronecker_one]

/-- **The phase check in the Fourier frame**: the transversal operation `|x, b⟩ ↦ |x - s b, b⟩`
is, in the Fourier frame, the map `|x̂, b̂⟩ ↦ |x̂, b̂ + s x̂⟩`. -/
def fourierShift (s : F) : Registers2 F ι E ≃ Registers2 F ι E where
  toFun ω := ((ω.1.1, ω.1.2 + s • ω.1.1), ω.2)
  invFun ω := ((ω.1.1, ω.1.2 - s • ω.1.1), ω.2)
  left_inv ω := by simp
  right_inv ω := by simp

omit [Fintype E] in
theorem fourierFrame_apply_phaseShift (ψ : AddChar F ℂ) (s : F) (ω' ω : Registers2 F ι E) :
    fourierFrame ψ ω' (phaseShift s ω) = fourierFrame ψ ((fourierShift s).symm ω') ω := by
  obtain ⟨⟨y, c⟩, q⟩ := ω'
  obtain ⟨⟨x, b⟩, q'⟩ := ω
  simp only [fourierFrame, kroneckerMap_apply, fourierMat, phaseShift, fourierShift,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  have h : ψ (y ⬝ᵥ (x - s • b)) * ψ (c ⬝ᵥ b) = ψ (y ⬝ᵥ x) * ψ ((c - s • y) ⬝ᵥ b) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm y b]
    ring
  linear_combination BellPair.amp (ι → F) * BellPair.amp (ι → F) *
    (1 : Matrix ((ι → F) × E) ((ι → F) × E) ℂ) q q' * h

/-- **The frame change**: conjugating by the transversal operation of the phase check, then
changing to the Fourier frame, is changing to the Fourier frame, then permuting by
`fourierShift`. -/
theorem fourierFrame_mul_submatrix_phaseShift (ψ : AddChar F ℂ) (s : F)
    (Y : Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ) :
    fourierFrame ψ * Y.submatrix (phaseShift s).symm (phaseShift s).symm *
        (fourierFrame ψ)ᴴ =
      (fourierFrame ψ * Y * (fourierFrame ψ)ᴴ).submatrix (fourierShift s).symm
        (fourierShift s).symm := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply]
  rw [← (phaseShift s).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (phaseShift s).sum_comp]
  simp only [Equiv.symm_apply_apply, fourierFrame_apply_phaseShift]

open Classical in
/-- The projector of the phase check: the Fourier-basis outcomes of the phase-check ancilla that
agree with a codeword of `C` on the honest sites. -/
noncomputable def fourierPassProj (ψ : AddChar F ℂ) (C : Submodule F (ι → F)) (H : Finset ι) :
    Matrix (ι → F) (ι → F) ℂ :=
  (fourierMat ψ)ᴴ * diagProj (AgreesOn C H) * fourierMat ψ

open Classical in
/-- The projector onto data that, **in the Fourier basis**, does not agree with a codeword of `C`
on the honest sites: the phase frame of the data is inconsistent. -/
noncomputable def fourierBadData (ψ : AddChar F ℂ) (C : Submodule F (ι → F)) (H : Finset ι) :
    Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ :=
  (fourierFrame ψ)ᴴ * diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn C H ω.1.1) *
    fourierFrame ψ

omit [Field F] [DecidableEq ι] [Fintype F] [Fintype E] in
theorem diagProj_snd_eq_kronecker (Q : (ι → F) → Prop) [DecidablePred Q]
    [DecidablePred fun ω : Registers2 F ι E => Q ω.1.2] :
    diagProj (fun ω : Registers2 F ι E => Q ω.1.2) =
      ((1 : Matrix (ι → F) (ι → F) ℂ) ⊗ₖ diagProj Q) ⊗ₖ
        (1 : Matrix ((ι → F) × E) ((ι → F) × E) ℂ) := by
  ext ⟨⟨x, b⟩, q⟩ ⟨⟨x', b'⟩, q'⟩
  simp only [diagProj, diagonal_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hb : b = b' <;> by_cases hq : q = q' <;> simp [hx, hb, hq]

open Classical in
theorem onPhaseAncilla_fourierPassProj {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (C : Submodule F (ι → F))
    (H : Finset ι) :
    onPhaseAncilla (E := E) (fourierPassProj ψ C H) = (fourierFrame ψ)ᴴ *
      diagProj (fun ω : Registers2 F ι E => AgreesOn C H ω.1.2) * fourierFrame ψ := by
  classical
  rw [diagProj_snd_eq_kronecker]
  simp only [fourierFrame, onPhaseAncilla, fourierPassProj, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, conjTranspose_fourierMat_mul hψ]

open Classical in
theorem conjTranspose_fourierPassProj (ψ : AddChar F ℂ) (C : Submodule F (ι → F))
    (H : Finset ι) : (fourierPassProj ψ C H)ᴴ = fourierPassProj ψ C H := by
  simp only [fourierPassProj, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_diagProj, Matrix.mul_assoc]

open Classical in
theorem fourierPassProj_mul_self {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (C : Submodule F (ι → F))
    (H : Finset ι) : fourierPassProj ψ C H * fourierPassProj ψ C H = fourierPassProj ψ C H := by
  have h1 : fourierMat (ι := ι) ψ * (fourierMat ψ)ᴴ = 1 := fourierMat_mul_conjTranspose hψ
  simp only [fourierPassProj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fourierMat ψ) (fourierMat ψ)ᴴ, h1, Matrix.one_mul,
    ← Matrix.mul_assoc (diagProj (AgreesOn C H)), diagProj_mul_self]

omit [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ}
    (hT : T * Tᴴ = 1)
    (A B Y : Matrix n n ℂ) :
    ((Tᴴ * A * T) * ((Tᴴ * B * T) * Y * (Tᴴ * B * T))).trace =
      (A * (B * (T * Y * Tᴴ) * B)).trace := by
  have hTT : ∀ X : Matrix n n ℂ, T * (Tᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have h : (Tᴴ * A * T) * ((Tᴴ * B * T) * Y * (Tᴴ * B * T)) =
      Tᴴ * ((A * (B * (T * Y * Tᴴ) * B)) * T) := by
    simp only [Matrix.mul_assoc, hTT]
  rw [h, trace_mul_comm, Matrix.mul_assoc, hT, Matrix.mul_one]

open Classical in
/-- **Phase-frame soundness of the phase check** (Crépeau-Gottesman-Smith 2002). For **any**
state `σ` entering the phase check (for instance the state after the joint bit check), averaged
over the uniformly random coefficient `s`, the probability that the phase check passes (the
Fourier-basis outcome of the ancilla agrees with a codeword of `C` on the honest sites) while
the data is inconsistent **in the Fourier basis** is at most `1/|F|` times the probability that
the data is inconsistent in the Fourier basis. The phase check leaves the Fourier frame of the
data unchanged and copies `s` times it onto the ancilla, so it is the computational-basis check in
the Fourier frame. -/
theorem sum_fourierBad_phaseCheck_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (C : Submodule F (ι → F))
    (H : Finset ι) {σ : Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ} (hσ : σ.PosSemidef) :
    ∑ s : F, (fourierBadData ψ C H * (onPhaseAncilla (fourierPassProj ψ C H) *
        σ.submatrix (phaseShift s).symm (phaseShift s).symm *
        onPhaseAncilla (fourierPassProj ψ C H))).trace.re ≤
      (fourierBadData ψ C H * σ).trace.re := by
  classical
  set T : Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ := fourierFrame ψ
  have hT : T * Tᴴ = 1 := fourierFrame_mul_conjTranspose hψ
  set σ' := T * σ * Tᴴ
  have hσ' : σ'.PosSemidef := hσ.mul_mul_conjTranspose_same T
  set bad : Registers2 F ι E → Prop := fun ω => ¬ AgreesOn C H ω.1.1
  set pass : F → Registers2 F ι E → Prop := fun s ω => AgreesOn C H (ω.1.2 + s • ω.1.1)
  have hterm : ∀ s : F, (fourierBadData ψ C H * (onPhaseAncilla (fourierPassProj ψ C H) *
      σ.submatrix (phaseShift s).symm (phaseShift s).symm *
      onPhaseAncilla (fourierPassProj ψ C H))).trace =
      (diagProj bad * (diagProj (pass s) * σ' * diagProj (pass s))).trace := by
    intro s
    rw [onPhaseAncilla_fourierPassProj hψ, fourierBadData, trace_conj_unitary hT,
      fourierFrame_mul_submatrix_phaseShift, trace_diagProj_mul_conj, trace_diagProj_mul_conj]
    conv_lhs => rw [← (fourierShift s).sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [submatrix_apply, Equiv.symm_apply_apply]
    exact if_congr Iff.rfl rfl rfl
  simp only [hterm]
  refine le_trans (sum_re_trace_bad_pass_le bad pass
    (fun ω hω => card_agreesOn_add_smul_le_one hω _) hσ') (le_of_eq ?_)
  congr 1
  calc (diagProj bad * (T * σ * Tᴴ)).trace = ((diagProj bad * T * σ) * Tᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Tᴴ * (diagProj bad * T * σ)).trace := trace_mul_comm _ _
    _ = (Tᴴ * diagProj bad * T * σ).trace := by simp only [Matrix.mul_assoc]

end Fourier

/-! ### Both frames -/

section Both

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F]

open Classical in
/-- **Phase-frame soundness of the two-basis verification of VQSS.** With the phase check
measuring the Fourier-basis outcome of its ancilla against the code `CZ`, averaged over the
coefficients `(r₁, r₂, s)` of both checks, the probability that both checks pass while the
final data is inconsistent with `CZ` **in the Fourier basis** is at most `1/|F|`, for every
state `ρ` of the dealer and the cheaters. -/
theorem average_afterChecks_fourierBad_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {ρ : Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ} (hρ : ρ.PosSemidef) :
    ((Fintype.card F : ℝ) ^ 3)⁻¹ * ∑ r : F × F, ∑ s : F,
        (fourierBadData ψ CZ H * afterChecks CX H (fourierPassProj ψ CZ H) r s ρ).trace.re ≤
      (Fintype.card F : ℝ)⁻¹ * ρ.trace.re := by
  set T : Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ := fourierFrame ψ
  have hT : T * Tᴴ = 1 := fourierFrame_mul_conjTranspose hψ
  set σ : F × F → Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ := fun r =>
    diagProj (JointBitPasses CX H r) * ρ * diagProj (JointBitPasses CX H r)
  have hσ : ∀ r, (σ r).PosSemidef := fun r => posSemidef_diagProj_mul_mul _ hρ
  have hr : ∀ r, ∑ s : F, (fourierBadData ψ CZ H *
      afterChecks CX H (fourierPassProj ψ CZ H) r s ρ).trace.re ≤ ρ.trace.re := by
    intro r
    calc ∑ s : F, (fourierBadData ψ CZ H *
          afterChecks CX H (fourierPassProj ψ CZ H) r s ρ).trace.re
        ≤ (fourierBadData ψ CZ H * σ r).trace.re :=
          sum_fourierBad_phaseCheck_le hψ CZ H (hσ r)
      _ = (diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn CZ H ω.1.1) *
            (T * σ r * Tᴴ)).trace.re := by
          rw [fourierBadData]
          refine congrArg _ ?_
          calc (Tᴴ * diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn CZ H ω.1.1) * T *
                σ r).trace
              = (Tᴴ * (diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn CZ H ω.1.1) * T *
                σ r)).trace := by simp only [Matrix.mul_assoc]
            _ = ((diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn CZ H ω.1.1) * T * σ r) *
                Tᴴ).trace := trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]
      _ ≤ (T * σ r * Tᴴ).trace.re :=
          re_trace_diagProj_mul_le _ ((hσ r).mul_mul_conjTranspose_same T)
      _ = (σ r).trace.re := by
          rw [trace_mul_comm, ← Matrix.mul_assoc, (mul_eq_one_comm.1 hT), Matrix.one_mul]
      _ ≤ ρ.trace.re := re_trace_diagProj_mul_mul_le _ hρ
  have hF : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  calc ((Fintype.card F : ℝ) ^ 3)⁻¹ * ∑ r : F × F, ∑ s : F,
        (fourierBadData ψ CZ H * afterChecks CX H (fourierPassProj ψ CZ H) r s ρ).trace.re
      ≤ ((Fintype.card F : ℝ) ^ 3)⁻¹ * ∑ _r : F × F, ρ.trace.re :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hr r) (by positivity)
    _ = (Fintype.card F : ℝ)⁻¹ * ρ.trace.re := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        field_simp

open Classical in
/-- **Soundness of the two-basis verification of VQSS** (Crépeau-Gottesman-Smith 2002,
Section 3, for one round of checks). A cheating dealer prepares any joint state `ρ` (trace one)
of the data, the two ancillas and the environment it shares with the cheaters. The players run
the joint bit check against `CX` (coefficients `r₁, r₂`) and then the phase check against `CZ`
(coefficient `s`, Fourier-basis measurement of the phase ancilla). Averaged over the
coefficients, the probability that **both checks pass and the final data is inconsistent in
either frame** (not a codeword of `CX` up to the cheaters' sites in the computational basis,
or not a codeword of `CZ` up to the cheaters' sites in the Fourier basis) is at most `2/|F|`. -/
theorem average_afterChecks_bad_or_fourierBad_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {ρ : Matrix (Registers2 F ι E) (Registers2 F ι E) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    ((Fintype.card F : ℝ) ^ 3)⁻¹ * ∑ r : F × F, ∑ s : F,
        ((diagProj (fun ω : Registers2 F ι E => ¬ AgreesOn CX H ω.1.1) *
            afterChecks CX H (fourierPassProj ψ CZ H) r s ρ).trace.re +
          (fourierBadData ψ CZ H * afterChecks CX H (fourierPassProj ψ CZ H) r s ρ).trace.re) ≤
      2 / Fintype.card F := by
  have h1 := average_afterChecks_bad_le CX H (conjTranspose_fourierPassProj ψ CZ H)
    (fourierPassProj_mul_self hψ CZ H) hρ
  have h2 := average_afterChecks_fourierBad_le hψ CX CZ H hρ
  have h3 : (diagProj (fun ω : Registers2 F ι E =>
      ¬ AgreesOn CX H ω.1.1 ∨ ¬ AgreesOn CX H ω.1.2) * ρ).trace.re ≤ ρ.trace.re :=
    re_trace_diagProj_mul_le _ hρ
  rw [htr, Complex.one_re] at h2 h3
  simp only [Finset.sum_add_distrib, mul_add]
  have hF : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  calc _ ≤ (Fintype.card F : ℝ)⁻¹ * 1 + (Fintype.card F : ℝ)⁻¹ * 1 := by
        refine add_le_add (h1.trans ?_) h2
        exact mul_le_mul_of_nonneg_left h3 hF
    _ = 2 / Fintype.card F := by ring

/-- **The hypotheses are satisfiable**: over the prime field `ZMod p`, the standard additive
character `j ↦ exp(2πi j / p)` is nontrivial. -/
theorem stdAddChar_ne_one (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
  intro h
  have h1 : ZMod.stdAddChar (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
    rw [h, one_apply, AddChar.map_zero_eq_one]
  exact one_ne_zero (ZMod.injective_stdAddChar h1)

end Both

end VQSS
