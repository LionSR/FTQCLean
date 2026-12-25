/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.RotatedCSS
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# The 15-to-1 scheme of Bravyi–Kitaev §6 as a measurement of the rotated code

Bravyi–Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*,
quant-ph/0403025, §6. The distillation scheme measures the syndrome `(μ, η)` of the rotated code
`CSS(σ^z, L_2; A, L_1)` by Clifford operations only: measure the `σ^z`-syndrome `μ`, choose `w`
with `μ(v) = (w, v)`, apply `A(w)^†`, measure the `σ^x`-syndrome `η` and accept on `η = 0`. This
file composes Lemma CSS=CSS (`FTQCLean.Codes.Quantum.RotatedCSS`) with the Hilbert-space analysis
of the 15-to-1 protocol (`FTQCLean.Codes.Quantum.DistillationHilbert`).

The operator `A = (σ^x + σ^y)/√2` of the paper is the twirling Clifford `U = X R_{π/4}^†` of the
library (`uT_eq_aMat`), and `|A_0⟩ = e^{iπ/8} |T⟩` is the library's `|T⟩ = R_{π/8}|+⟩` up to a
global phase, so `|A_0⟩⟨A_0| = |T⟩⟨T|`; the dephasing `D(η) = (η + A η A^†)/2` is `twirlT`.

## Main statements

* `rotOp_uT_mul_synZ`: `A(w) P_w = P_0 A(w)`, where `P_w` is the projector onto the
  `σ^z`-syndrome `v ↦ (w, v)` (`synZ`) and `P_0 = Π_z` (eq. `AZ-proj`).
* `bk6_postMeasurement`: for every `σ^z`-syndrome, the unnormalized accepted state is
  `ρ_s = Π A(w)^† ρ_in A(w) Π = Π ρ_in Π` (the paper's display after eq. `H-initial`).
* `bk6_mulVec_mem_rotated`: the accepted state lies in the code subspace `H(0, 0)` of the rotated
  code, which is `G(0, 0)` by Lemma CSS=CSS.
* `bk6_output`, `sum_bk6_output`: after decoding, each syndrome contributes `2^{-10}` times the
  output of the teleportation form of the protocol, and the `|L_2| = 2^{10}` syndromes together
  give exactly that output, `(acceptProb ε - logicalZErrProb ε) |T⟩⟨T| + logicalZErrProb ε ·
  Z|T⟩⟨T|Z` (`DistillationHilbert.protocol132_output`); `trace_sum_bk6_output` is the success
  probability `p_s = QRM15.acceptProb ε`.

The decoding is the library's `QRM15.decoder` followed by `R_{π/4}` (Gottesman's Protocol 13.3,
`DistillationHilbert.protocol133Kraus`): the transversal `R_{π/8}` is the logical `R_{-π/8}`, and
`R_{π/4}` restores the orientation of `|A_0⟩`. Bravyi–Kitaev instead choose the logical frame
`Ẑ = -σ^z^{⊗15}`; the two decoders differ by a one-qubit Clifford.

**Scope restriction (decoder frame):** the output is computed for the library's decoder followed
by `R_{π/4}`, not for the source's frame `Ẑ = -σ^z^{⊗15}`, and one representative `w` per
`σ^z`-syndrome is supplied as a finset of cardinality `|L_2|` (`sum_bk6_output`). Documented in
`docs/paper-gaps/bk05_thresholds_assembly.tex` (update on the decoded fifteen-qubit round).
-/

open Matrix

namespace BKRotatedDistillation

open MagicTwirl GateTeleportation DistillationHilbert RotatedCSS QRM15

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- `e^{iπ/8}` squared is `e^{iπ/4}` (Bravyi–Kitaev, quant-ph/0403025, §6, the entries of `A`). -/
theorem tPhase_sq : tPhase ^ 2 = omega8 := by
  rw [tPhase, omega8, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The operator `A = (σ^x + σ^y)/√2 = [[0, e^{-iπ/4}], [e^{iπ/4}, 0]]` of Bravyi–Kitaev
(quant-ph/0403025, §6) is the twirling Clifford `U = X R_{π/4}^†` of the library. -/
theorem uT_eq_aMat : uT = aMat omega8 := by
  have h7 : omega8 ^ 7 = (tPhase⁻¹) ^ 2 := by
    rw [omega8_pow_seven, inv_pow, tPhase_sq, omega8, Complex.exp_neg]
  obtain ⟨h00, h01, h10, h11⟩ := aMat_apply omega8
  ext a b
  rw [uT_apply]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl
  · simp [h00]
  · simp [h01, h7]
  · simp [h10, tPhase_sq]
  · simp [h11]

/-- `A` is Hermitian (Bravyi–Kitaev, quant-ph/0403025, §6: "the one-qubit Hermitian operator
`A`"). -/
theorem uT_conjTranspose : uTᴴ = uT := by
  ext a b
  rw [conjTranspose_apply, uT_apply, uT_apply]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    simp [star_tPhase]

/-- `A(w)^† = A(w)` (Bravyi–Kitaev, quant-ph/0403025, §6, so the correction `A(w)^†` of the
syndrome measurement is `A(w)`). -/
theorem rotOp_uT_conjTranspose (w : Q15 → F2) : (rotOp uT w)ᴴ = rotOp uT w := by
  rw [rotOp, conjTranspose_piKronecker]
  congr 1; funext i
  split_ifs <;> simp [uT_conjTranspose]

/-- `A σ^z = -σ^z A` (Bravyi–Kitaev, quant-ph/0403025, §6). -/
theorem uT_mul_zMat : uT * zMat = -(zMat * uT) := by
  rw [uT_eq_aMat]
  exact aMat_mul_zMat omega8

/-- `ketBra (-v) = ketBra v`. -/
theorem ketBra_neg {n : Type} (v : n → ℂ) : ketBra (-v) = ketBra v := by
  ext i j
  simp [ketBra, vecMulVec_apply]

/-- The dephasing `D` is invariant under `A`: `A D(ρ) A^† = D(ρ)` (Bravyi–Kitaev,
quant-ph/0403025, §6, `ρ = D(ρ)` is diagonal in the basis `|A_0⟩, |A_1⟩` of eigenvectors of
`A`). -/
theorem uT_mul_twirlT_mul (ρ : Matrix F2 F2 ℂ) : uT * twirlT ρ * uTᴴ = twirlT ρ := by
  rw [twirlT_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_ketBra_mul_conjTranspose,
    mul_ketBra_mul_conjTranspose, uT_mulVec_magicStateT, uT_mulVec_magicStateTPerp, ketBra_neg]

/-- `A(w)^† ρ_in A(w) = ρ_in` for `ρ_in = D(ρ)^{⊗15}` (Bravyi–Kitaev, quant-ph/0403025, §6, the
step `Π A(w)^† ρ_in A(w) Π = Π ρ_in Π`, which uses `A(u)|A_w⟩ = (-1)^{(u,w)}|A_w⟩`). -/
theorem rotOp_uT_mul_piKron_twirlT (ρ : Matrix F2 F2 ℂ) (w : Q15 → F2) :
    rotOp uT w * Matrix.piKronecker (fun _ : Q15 => twirlT ρ) * (rotOp uT w)ᴴ =
      Matrix.piKronecker (fun _ : Q15 => twirlT ρ) := by
  rw [rotOp, conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]
  congr 1; funext i
  split_ifs
  · simp
  · exact uT_mul_twirlT_mul ρ

open Classical in
/-- The projector `P_w = |L_2|⁻¹ ∑_{v ∈ L_2} (-1)^{(w, v)} σ^z(v)` onto the `σ^z`-syndrome
`μ(v) = (w, v)` of the rotated code `CSS(σ^z, L_2; A, L_1)`, `L_2 = C_Z` (Bravyi–Kitaev,
quant-ph/0403025, §6: "we measure `μ` (i.e., the `σ^z` part of the syndrome) first"; for `w = 0`
it is `Π_z` of eq. `AZ-proj`). -/
noncomputable def synZ (w : Q15 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  (Nat.card QRM15.C_Z : ℂ)⁻¹ • ∑ v ∈ Finset.univ.filter (· ∈ QRM15.C_Z),
    ((-1 : ℂ) ^ (w ⬝ᵥ v).val) • Pauli.toMatrix (Pauli.ofZ v)

/-- The trivial `σ^z`-syndrome projector is `Π_z` (Bravyi–Kitaev, quant-ph/0403025, §6, eq.
`AZ-proj`). -/
theorem synZ_zero : synZ 0 = QRM15.projZ := by
  simp [synZ, CSSCode.projZ]

/-- `A(w) P_w = Π_z A(w)`: the correction `A(w)^† = A(w)` moves the `σ^z`-syndrome `(w, ·)` to the
trivial one (Bravyi–Kitaev, quant-ph/0403025, §6, proof of Lemma CSS=CSS: `σ^z(v) A(w)^† =
(-1)^{(w,v)} A(w)^† σ^z(v)`). -/
theorem rotOp_uT_mul_synZ (w : Q15 → F2) :
    rotOp uT w * synZ w = QRM15.projZ * rotOp uT w := by
  classical
  rw [synZ, CSSCode.projZ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_smul, ← rotOp_zMat, rotOp_mul_rotOp_of_anticomm uT_mul_zMat, smul_smul,
    neg_one_pow_mul_neg_one_pow_self, one_smul]

/-- **The accepted branch of the Bravyi–Kitaev scheme** for the `σ^z`-syndrome `(w, ·)`
(Bravyi–Kitaev, quant-ph/0403025, §6): measure `μ` (`P_w`), apply `A(w)^† = A(w)`, keep the
trivial `σ^x`-syndrome (`Π_x`), decode and apply `R_{π/4}`. -/
noncomputable def bk6Kraus (w : Q15 → F2) : Matrix F2 (Q15 → F2) ℂ :=
  Qubit.rot (Real.pi / 4) * decoder * QRM15.projX * rotOp uT w * synZ w

/-- `Π_x A(w) P_w = Π A(w)` with `Π = Π_x Π_z` the projector onto the code space (Bravyi–Kitaev,
quant-ph/0403025, §6, `ρ_s = Π A(w)^† ρ_in A(w) Π`). -/
theorem projX_mul_rotOp_uT_mul_synZ (w : Q15 → F2) :
    QRM15.projX * rotOp uT w * synZ w = QRM15.toStabCode.projector * rotOp uT w := by
  rw [Matrix.mul_assoc, rotOp_uT_mul_synZ, CSSCode.projector_eq_projX_mul_projZ,
    Matrix.mul_assoc]

/-- Each accepted branch of the Bravyi–Kitaev scheme is Protocol 13.3 after the correction
`A(w)` (Bravyi–Kitaev, quant-ph/0403025, §6). -/
theorem bk6Kraus_eq (w : Q15 → F2) : bk6Kraus w = protocol133Kraus * rotOp uT w := by
  rw [bk6Kraus, Matrix.mul_assoc _ QRM15.projX, Matrix.mul_assoc _ (QRM15.projX * rotOp uT w),
    projX_mul_rotOp_uT_mul_synZ, protocol133Kraus]
  simp only [Matrix.mul_assoc]

/-- **`ρ_s = Π A(w)^† ρ_in A(w) Π = Π ρ_in Π`** (Bravyi–Kitaev, quant-ph/0403025, §6, the display
after eq. `H-initial`): for every `σ^z`-syndrome `(w, ·)`, the unnormalized state after the
accepted syndrome measurement of the rotated code does not depend on the syndrome. -/
theorem bk6_postMeasurement (ρ : Matrix F2 F2 ℂ) (w : Q15 → F2) :
    (QRM15.projX * rotOp uT w * synZ w) * Matrix.piKronecker (fun _ : Q15 => twirlT ρ) *
        (QRM15.projX * rotOp uT w * synZ w)ᴴ =
      QRM15.toStabCode.projector * Matrix.piKronecker (fun _ : Q15 => twirlT ρ) *
        (QRM15.toStabCode.projector)ᴴ := by
  rw [projX_mul_rotOp_uT_mul_synZ, conjTranspose_mul]
  conv_rhs => rw [← rotOp_uT_mul_piKron_twirlT ρ w]
  simp only [Matrix.mul_assoc]

/-- **Composition with Lemma CSS=CSS** (Bravyi–Kitaev, quant-ph/0403025, §6): the accepted state of
the syndrome measurement lies in the code subspace `H(0, 0)` of the rotated code
`CSS(σ^z, L_2; A, L_1)`, for every `σ^z`-syndrome `(w, ·)` and every input vector; `H(0, 0) =
G(0, 0)` by `RotatedCSS.qrm15_rotated_codeSpace`. -/
theorem bk6_mulVec_mem_rotated (w : Q15 → F2) (φ : (Q15 → F2) → ℂ) :
    InSyndrome zMat QRM15.C_Z 0 uT QRM15.C_X 0
      ((QRM15.projX * rotOp uT w * synZ w) *ᵥ φ) := by
  have h : (QRM15.projX * rotOp uT w * synZ w) *ᵥ φ ∈ QRM15.toStabCode.codeSpace := by
    rw [projX_mul_rotOp_uT_mul_synZ, ← Matrix.mulVec_mulVec, StabCode.projector_eq_projMatrix]
    exact Submodule.projMatrix_mulVec_mem _ _
  rw [uT_eq_aMat] at h ⊢
  exact (qrm15_rotated_codeSpace omega8_pow_eight _).2 h

/-- **One syndrome of the Bravyi–Kitaev scheme** (Bravyi–Kitaev, quant-ph/0403025, §6): for 15
copies of a state `ρ` of fidelity `1 - ε` with `|A_0⟩`, dephased, the decoded accepted output of
the `σ^z`-syndrome `(w, ·)` is `2^{-10}` times
`(acceptProb ε - logicalZErrProb ε) |A_0⟩⟨A_0| + logicalZErrProb ε · |A_1⟩⟨A_1|`. -/
theorem bk6_output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) (w : Q15 → F2) :
    bk6Kraus w * Matrix.piKronecker (fun _ : Q15 => twirlT ρ) * (bk6Kraus w)ᴴ =
      (1024 : ℂ)⁻¹ • (((QRM15.acceptProb ε - QRM15.logicalZErrProb ε : ℝ) : ℂ) •
        ketBra magicStateT + (QRM15.logicalZErrProb ε : ℂ) • ketBra magicStateTPerp) := by
  rw [← protocol133_output hρ hε, bk6Kraus_eq, conjTranspose_mul]
  conv_rhs => rw [← rotOp_uT_mul_piKron_twirlT ρ w]
  simp only [Matrix.mul_assoc]

/-- `|L_2| = 2^{10}`: the number of `σ^z`-syndromes `μ ∈ L_2^*` of the 15-qubit code
(Bravyi–Kitaev, quant-ph/0403025, §6, "the factor `|L_2|` reflects the number of possible values
of `μ`"). -/
theorem natCard_C_Z : Nat.card QRM15.C_Z = 1024 := by
  rw [Module.natCard_eq_pow_finrank (K := F2), finrank_C_Z, Nat.card_zmod]
  norm_num

/-- **The Bravyi–Kitaev scheme is the 15-to-1 protocol** (Bravyi–Kitaev, quant-ph/0403025, §6,
`p_s = |L_2| tr ρ_s`): summing the decoded accepted outputs over one representative `w` of each
of the `|L_2|` `σ^z`-syndromes gives exactly the output of the teleportation form of the
protocol, `∑_b K_b D(ρ)^{⊗15} K_b^†` (`DistillationHilbert.protocol132_output`). -/
theorem sum_bk6_output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) {S : Finset (Q15 → F2)}
    (hS : S.card = Nat.card QRM15.C_Z) :
    ∑ w ∈ S, bk6Kraus w * Matrix.piKronecker (fun _ : Q15 => twirlT ρ) * (bk6Kraus w)ᴴ =
      ∑ b, protocol132Kraus b * Matrix.piKronecker (fun _ : Q15 => twirlT ρ) *
        (protocol132Kraus b)ᴴ := by
  rw [protocol132_output hρ hε, Finset.sum_congr rfl fun w _ => bk6_output hρ hε w,
    Finset.sum_const, hS, natCard_C_Z, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- The success probability of the Bravyi–Kitaev scheme is `p_s = QRM15.acceptProb ε =
∑_{v ∈ L_1^⊥} ε^{|v|} (1-ε)^{15-|v|}` (Bravyi–Kitaev, quant-ph/0403025, §6, the display for
`p_s`). -/
theorem trace_sum_bk6_output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) {S : Finset (Q15 → F2)}
    (hS : S.card = Nat.card QRM15.C_Z) :
    (∑ w ∈ S, bk6Kraus w * Matrix.piKronecker (fun _ : Q15 => twirlT ρ) *
        (bk6Kraus w)ᴴ).trace = QRM15.acceptProb ε := by
  rw [sum_bk6_output hρ hε hS, trace_protocol132_output hρ hε]

end BKRotatedDistillation
