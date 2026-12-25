/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.DistillationStepsSteane

/-!
# Protocol 13.4 for the Steane code: the stochastic output error

`FTQCLean.FT.Distill134.Steane` proves that every Kraus branch of a round of
Protocol 13.4 (Gottesman, p. 239) with steps 2–7 concrete Steane circuits is a fault-tolerant
preparation of `|T̄⟩` when its faults are within the per-block budgets. This file combines that
fault count with the `O(ε³)` analysis of Protocol 13.2 (`DistillationHilbert.protocol132_output`,
`QRM15.logicalZErrProb_le`): the input magic blocks are encodings of the `T`-twirled noisy magic
states `twirlT ρ` of fidelity `1 - ε` (with per-block input errors).

## Results

* `protocol132Kraus_twirl`: for each outcome `b` of the teleportations, the (unnormalized) output
  of Protocol 13.2 on `(twirlT ρ)^{⊗ 15}` is `2^{-15} ρ_out` with
  `ρ_out = (acc - err) |T⟩⟨T| + err Z|T⟩⟨T|Z`, `acc = QRM15.acceptProb ε`,
  `err = QRM15.logicalZErrProb ε` (independently of `b`).
* `RoundBranch.output_twirl`: **every branch within its fault budget** maps the encoded noisy
  input `WM (⨂ enc) (twirlT ρ)^{⊗ 15} (⋯)†` to `2^{-15} (G enc) ρ_out (G enc)†` for an error `G` on
  at most `outFaults` sites.
* `RoundBranch.decDens_output_twirl`: its ideal decoding is `w ρ_out` with `w ≥ 0`.
* `steane_protocol134_stochastic`: **the stochastic statement**. For any finite family of
  branches, split into the good ones (within the budgets: at most one fault per block and at
  most one fault in steps 6–7) and the others, the decoded output has
  `⟨T⊥| · |T⊥⟩ = W · err + (contribution of the other branches)` and
  `⟨T| · |T⟩ = W · (acc - err) + (contribution of the other branches)` with the same `W ≥ 0`,
  while `err ≤ 35 ε³ + 2^15 ε⁵` and `acc ≥ (1 - ε)^15`. So the branches with at most one fault
  (per block) output the logical error rate `err / acc = O(ε³)` of Protocol 13.2, and every other
  logical error comes from branches with at least two faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Protocol 13.4 (p. 239), Section 13.5, eqs. (13.23)–(13.26).
-/

open Finset Matrix
open FaceDistillation (logicalEquiv)

namespace DistillSteps

open QCode DistillGadget DistillationHilbert MagicTwirl GateTeleportation

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### Protocol 13.2 on twirled noisy magic states, one outcome at a time -/

/-- The output of Protocol 13.2 on `T`-twirled noisy magic states of error `ε`, summed over the
error patterns: `(acc - err) |T⟩⟨T| + err Z|T⟩⟨T|Z`. -/
noncomputable def rhoOut (ε : ℝ) : Matrix F2 F2 ℂ :=
  ((QRM15.acceptProb ε - QRM15.logicalZErrProb ε : ℝ) : ℂ) • ketBra magicStateT +
    (QRM15.logicalZErrProb ε : ℂ) • ketBra magicStateTPerp

/-- The weight `2^{-15}` of one outcome of the teleportations. -/
noncomputable abbrev mu15 : ℂ := telNorm Q15 * star (telNorm Q15)

open Classical in
/-- **Protocol 13.2 for one outcome**: on `(twirlT ρ)^{⊗ 15}`, the Kraus operator of every outcome
`b` outputs `2^{-15} ρ_out` (the phases `(-1)^{e · b}` drop out of `|·⟩⟨·|`). -/
theorem protocol132Kraus_twirl {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) (b : Q15 → F2) :
    protocol132Kraus b * Matrix.piKron (fun _ : Q15 => twirlT ρ) * (protocol132Kraus b)ᴴ =
      mu15 • rhoOut ε := by
  rw [piKron_twirlT_eq_sum_ketBra hρ hε, mul_sum_ketBra_mul]
  have h : ∀ e : Q15 → F2, ketBra (protocol132Kraus b *ᵥ
      (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) =
      mu15 • (if e ∈ QRM15.C_X.dual then
        (if e ∈ QRM15.C_Z then ketBra magicStateT else ketBra magicStateTPerp) else 0) := by
    intro e
    rw [protocol132Kraus_mulVec_ofZ]
    by_cases h1 : e ∈ QRM15.C_X.dual
    · rw [ite_eq_left h1, ite_eq_left h1, ketBra_smul, neg_one_pow_mul_star,
        ketBra_xzMat_magicStateT]
      by_cases h2 : e ∈ QRM15.C_Z
      · rw [ite_eq_left (QRM15.mem_C_Z_iff.1 h2).2, ite_eq_left h2]
      · have hβ : e ⬝ᵥ 1 ≠ 0 := fun h => h2 (QRM15.mem_C_Z_iff.2 ⟨h1, h⟩)
        rw [ite_eq_right hβ, ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_right h1, ketBra_zero, smul_zero]
  rw [Finset.sum_congr rfl fun Φ _ => by rw [h, smul_comm], ← Finset.smul_sum,
    sum_faultWeight_smul_outcome, rhoOut]

theorem kappa_mul_star (b : Q15 → F2) : kappa b * star (kappa b) = 1 := by
  have hc : Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
      star (Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [kappa, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  by_cases h : b j = 0
  · rw [ite_eq_left h, hc]
  · rw [ite_eq_right h, star_one, mul_one]

/-- **The logical circuit of the Steane slots as a matrix**: `kappa b •` Protocol 13.2 on the
logical qubits of the blocks. -/
theorem distillLogical_eq (b : Q15 → F2) :
    decL * Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL =
      kappa b • (protocol132Kraus b).submatrix logicalEquiv eQ := by
  ext x σ
  have hs : (Pi.single (eQ σ) (1 : ℂ)) ∘ eQ = Pi.single σ 1 := by
    funext τ
    by_cases h : τ = σ
    · subst h
      rw [Function.comp_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Function.comp_apply, Pi.single_eq_of_ne (eQ.injective.ne h), Pi.single_eq_of_ne h]
  have h := congrFun (distillLogical_mulVec b (Pi.single (eQ σ) 1)) x
  rw [hs, Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Function.comp_apply,
    Matrix.mulVec_single_one, Matrix.col_apply] at h
  rw [h, Matrix.smul_apply, Matrix.submatrix_apply]

/-- **The logical circuit on the twirled noisy magic states**, for every outcome `b`. -/
theorem distillLogical_twirl {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) (b : Q15 → F2) :
    (decL * Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *
        (Matrix.piKron fun _ : Q15 => twirlT ρ).submatrix eQ eQ *
        (decL * Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL)ᴴ =
      (mu15 • rhoOut ε).submatrix logicalEquiv logicalEquiv := by
  rw [distillLogical_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_comm, kappa_mul_star, one_smul,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    protocol132Kraus_twirl hρ hε]

/-! ### Encoded rounds on twirled noisy magic states -/

section Steane

open SteaneFTProtocol SteaneMagicT HilbertStrip.CodeSim PauliFrame CliffordCat

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState} {hMin : F.IsMinWeight}
  (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

include hZ hX in
/-- **A round on a corrupted encoder**: with input errors `WM` of weight `rM j` on block `j`,
corrected by the EC of step 2, a round within its budgets acts as `G enc` after the logical
circuit, with `G` on at most `outFaults` sites. -/
theorem RoundBranch.mul_blockEnc (b : RoundBranch) {rM : Q15 → ℕ}
    {WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ}
    (hWM : WM ∈ blockErrors (fun _ : Fin 7 => F2) rM) (hrM : ∀ j, rM j + (b.ec j).Φ.card ≤ 1)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    ∃ G ∈ siteErrors (fun _ : Fin 7 => F2) b.outFaults,
      b.op (z := z) (hMin := hMin) hZ hX *
          (WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15) =
        G * F.encoderMatrix z * (decL *
          Matrix.piKron (fun j => slotLogical ((b.slot j).meas.outcome)) * zipPairs plusL) := by
  obtain ⟨W', hW', hW'e⟩ := (F.toIdealDecoder z hMin steane_distGE).piKron_ec_mul_blockEnc
    (fun j => (b.ec j).isFTEC) hrM hWM
  obtain ⟨G, hG, hGe⟩ := QCode.IdealDecoder.distillOp_mul_blockEnc_local
    (fun j => (b.slot j).toSlot (z := z) (hMin := hMin) hZ hX) (b.prep.isFTBlockPrep hZ hX)
    (b.dec.isBlockToOneLocal hZ hX) hW' (fun j => hblk j) hout
  refine ⟨G, hG, ?_⟩
  calc b.op (z := z) (hMin := hMin) hZ hX *
        (WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15)
      = QCode.IdealDecoder.distillOp (fun j => (b.slot j).toSlot (z := z) (hMin := hMin) hZ hX)
          b.prep.state b.dec.op * (Matrix.piKron (fun j => (b.ec j).op) * WM *
            blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15) := by
        simp only [RoundBranch.op, Matrix.mul_assoc]
    _ = _ := by
        rw [hW'e, ← Matrix.mul_assoc, hGe]
        rfl

/-- The encoded noisy input: the logical magic blocks are `T`-twirled noisy magic states, with
per-block input errors `WM`. -/
noncomputable def encTwirl (ρ : Matrix F2 F2 ℂ)
    (WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ) :
    Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ :=
  (WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15) *
    (Matrix.piKron fun _ : Q15 => twirlT ρ).submatrix eQ eQ *
    (WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15)ᴴ

/-- The (unnormalized) output state of a round branch. -/
noncomputable def RoundBranch.out (b : RoundBranch) (ρ : Matrix F2 F2 ℂ)
    (WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  b.op (z := z) (hMin := hMin) hZ hX * encTwirl (z := z) (hMin := hMin) ρ WM *
    (b.op (z := z) (hMin := hMin) hZ hX)ᴴ

include hZ hX in
/-- **A round on encoded twirled noisy magic states**: every branch within its budgets outputs
`2^{-15} (G enc) ρ_out (G enc)†`, the output of Protocol 13.2 behind an error `G` on at most
`outFaults` sites. -/
theorem RoundBranch.output_twirl (b : RoundBranch) {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1)
    {ε : ℝ} (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) {rM : Q15 → ℕ}
    {WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ}
    (hWM : WM ∈ blockErrors (fun _ : Fin 7 => F2) rM) (hrM : ∀ j, rM j + (b.ec j).Φ.card ≤ 1)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    ∃ G ∈ siteErrors (fun _ : Fin 7 => F2) b.outFaults,
      b.out (z := z) (hMin := hMin) hZ hX ρ WM =
        (G * F.encoderMatrix z) * (mu15 • rhoOut ε).submatrix logicalEquiv logicalEquiv *
          (G * F.encoderMatrix z)ᴴ := by
  obtain ⟨G, hG, hGe⟩ := b.mul_blockEnc (z := z) (hMin := hMin) hZ hX hWM hrM hblk hout
  refine ⟨G, hG, ?_⟩
  rw [RoundBranch.out, encTwirl,
    ← distillLogical_twirl hρ hε (fun j => (b.slot j).meas.outcome)]
  calc _ = (b.op (z := z) (hMin := hMin) hZ hX *
        (WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15)) *
        (Matrix.piKron fun _ : Q15 => twirlT ρ).submatrix eQ eQ *
        (b.op (z := z) (hMin := hMin) hZ hX *
          (WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [hGe]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The ideal decoding of a density matrix of one Steane block. -/
noncomputable def decDens (M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) : Matrix L1 L1 ℂ :=
  ∑ k, (F.toIdealDecoder z hMin steane_distGE).dec.op k * M *
    ((F.toIdealDecoder z hMin steane_distGE).dec.op k)ᴴ

/-- **The ideal decoder removes a correctable error**: the decoding of `(G enc) X (G enc)†` is
`w X` with `w ≥ 0`. -/
theorem decDens_mul_enc {G : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {s : ℕ} (hs : s ≤ 1)
    (hG : G ∈ siteErrors (fun _ : Fin 7 => F2) s) (X : Matrix L1 L1 ℂ) :
    ∃ w : ℝ, 0 ≤ w ∧ decDens (z := z) (hMin := hMin) ((G * F.encoderMatrix z) * X *
      (G * F.encoderMatrix z)ᴴ) = (w : ℂ) • X := by
  choose a ha using fun k => (F.toIdealDecoder z hMin steane_distGE).exists_scalar_of_le hs hG k
  refine ⟨∑ k, Complex.normSq (a k), Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _, ?_⟩
  rw [decDens, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (F.toIdealDecoder z hMin steane_distGE).dec.op k * (G * F.encoderMatrix z) =
      a k • 1 := by
    rw [← Matrix.mul_assoc]
    exact ha k
  calc (F.toIdealDecoder z hMin steane_distGE).dec.op k * (G * F.encoderMatrix z * X *
        (G * F.encoderMatrix z)ᴴ) * ((F.toIdealDecoder z hMin steane_distGE).dec.op k)ᴴ
      = ((F.toIdealDecoder z hMin steane_distGE).dec.op k * (G * F.encoderMatrix z)) * X *
          ((F.toIdealDecoder z hMin steane_distGE).dec.op k * (G * F.encoderMatrix z))ᴴ := by
        rw [Matrix.conjTranspose_mul ((F.toIdealDecoder z hMin steane_distGE).dec.op k)]
        simp only [Matrix.mul_assoc]
    _ = (Complex.normSq (a k) : ℂ) • X := by
        rw [hk, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          Complex.star_def, Complex.mul_conj]

theorem decDens_sum {I : Type*} (s : Finset I) (M : I → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    decDens (z := z) (hMin := hMin) (∑ i ∈ s, M i) =
      ∑ i ∈ s, decDens (z := z) (hMin := hMin) (M i) := by
  simp only [decDens, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem decDens_add (M N : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    decDens (z := z) (hMin := hMin) (M + N) =
      decDens (z := z) (hMin := hMin) M + decDens (z := z) (hMin := hMin) N := by
  simp only [decDens, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

include hZ hX in
/-- **The decoded output of a good branch** is `w ρ_out` with `w ≥ 0`. -/
theorem RoundBranch.decDens_output_twirl (b : RoundBranch) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε)
    {rM : Q15 → ℕ} {WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ}
    (hWM : WM ∈ blockErrors (fun _ : Fin 7 => F2) rM) (hrM : ∀ j, rM j + (b.ec j).Φ.card ≤ 1)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    ∃ w : ℝ, 0 ≤ w ∧ decDens (z := z) (hMin := hMin) (b.out (z := z) (hMin := hMin) hZ hX ρ WM) =
      (w : ℂ) • (rhoOut ε).submatrix logicalEquiv logicalEquiv := by
  obtain ⟨G, hG, hGe⟩ := b.output_twirl hZ hX hρ hε hWM hrM hblk hout
  obtain ⟨w, hw, hwe⟩ := decDens_mul_enc (z := z) (hMin := hMin) hout hG
    ((mu15 • rhoOut ε).submatrix logicalEquiv logicalEquiv)
  have hmu : mu15 = (((2 : ℝ) ^ 15)⁻¹ : ℝ) := by
    rw [mu15, telNorm_mul_star]
    simp
  have hsub : (mu15 • rhoOut ε).submatrix logicalEquiv logicalEquiv = mu15 • (rhoOut ε).submatrix
    logicalEquiv logicalEquiv := by
    ext
    simp
  refine ⟨w * ((2 : ℝ) ^ 15)⁻¹, by positivity, ?_⟩
  rw [hGe, hwe, hsub, smul_smul, hmu, Complex.ofReal_mul]

/-- The logical `Z|T⟩` of one block. -/
noncomputable abbrev magicLPerp : L1 → ℂ := magicStateTPerp ∘ logicalEquiv

theorem dotProduct_submatrix_e1 (M : Matrix F2 F2 ℂ) (v : F2 → ℂ) :
    star (v ∘ logicalEquiv) ⬝ᵥ (M.submatrix logicalEquiv logicalEquiv *ᵥ (v ∘ logicalEquiv)) =
    star v ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact logicalEquiv.sum_comp (fun y => star (v y) * (M *ᵥ v) y)

theorem rhoOut_perp {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    star magicLPerp ⬝ᵥ ((rhoOut ε).submatrix logicalEquiv logicalEquiv *ᵥ magicLPerp) =
      QRM15.logicalZErrProb ε := by
  rw [dotProduct_submatrix_e1]
  have h := protocol132_output_error hρ hε
  rwa [protocol132_output hρ hε] at h

theorem rhoOut_magic (ε : ℝ) :
    star magicL ⬝ᵥ ((rhoOut ε).submatrix logicalEquiv logicalEquiv *ᵥ magicL) =
      QRM15.acceptProb ε - QRM15.logicalZErrProb ε := by
  have h00 : star magicStateT ⬝ᵥ magicStateT = 1 := tBasis_orthonormal false false
  have h01 : star magicStateTPerp ⬝ᵥ magicStateT = 0 := tBasis_orthonormal true false
  have h10 : star magicStateT ⬝ᵥ magicStateTPerp = 0 := tBasis_orthonormal false true
  rw [magicL, dotProduct_submatrix_e1, rhoOut, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, ketBra_mulVec, ketBra_mulVec, h00, h01, smul_smul, smul_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul, h00, h10]
  push_cast
  simp

include hZ hX in
/-- **Protocol 13.4 for the Steane code: the stochastic output error** (Gottesman, p. 239, with
Section 13.5). The 15 magic blocks are encoded `T`-twirled noisy magic states `twirlT ρ` of
fidelity `1 - ε`, with input errors; a finite family of Kraus branches of a round (each with its
input error `WM i`) is split into the good ones `g` (within the budgets of
`RoundBranch.isFTPrep`: one fault per block, one fault in steps 6–7) and the others `bd`. Then
there is a weight `W ≥ 0` such that the ideally decoded output has
* logical error `⟨T⊥| · |T⊥⟩ = W · err + (the same component of the branches of bd)`;
* correct component `⟨T| · |T⟩ = W · (acc - err) + (the same component of the branches of bd)`;

where `err = QRM15.logicalZErrProb ε ≤ 35 ε³ + 2^15 ε⁵` and `acc = QRM15.acceptProb ε ≥
(1 - ε)^15`. The good branches thus have the logical error rate `err / acc = O(ε³)` of
Protocol 13.2, and the remaining logical errors come from the branches with at least two
faults. -/
theorem steane_protocol134_stochastic {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {I : Type*} (g bd : Finset I) (b : I → RoundBranch)
    (WM : I → Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ) (rM : I → Q15 → ℕ)
    (hgood : ∀ i ∈ g, WM i ∈ blockErrors (fun _ : Fin 7 => F2) (rM i) ∧
      (∀ j, rM i j + ((b i).ec j).Φ.card ≤ 1) ∧ (∀ j, (b i).blockFaults j ≤ 1) ∧
        (b i).outFaults ≤ 1) :
    ∃ W : ℝ, 0 ≤ W ∧
      star magicLPerp ⬝ᵥ (decDens (z := z) (hMin := hMin)
          (∑ i ∈ g, (b i).out (z := z) (hMin := hMin) hZ hX ρ (WM i) +
            ∑ i ∈ bd, (b i).out (z := z) (hMin := hMin) hZ hX ρ (WM i)) *ᵥ magicLPerp) =
        (W : ℂ) * QRM15.logicalZErrProb ε + ∑ i ∈ bd, star magicLPerp ⬝ᵥ
          (decDens (z := z) (hMin := hMin) ((b i).out (z := z) (hMin := hMin) hZ hX ρ (WM i)) *ᵥ
            magicLPerp) ∧
      star magicL ⬝ᵥ (decDens (z := z) (hMin := hMin)
          (∑ i ∈ g, (b i).out (z := z) (hMin := hMin) hZ hX ρ (WM i) +
            ∑ i ∈ bd, (b i).out (z := z) (hMin := hMin) hZ hX ρ (WM i)) *ᵥ magicL) =
        (W : ℂ) * (QRM15.acceptProb ε - QRM15.logicalZErrProb ε) + ∑ i ∈ bd, star magicL ⬝ᵥ
          (decDens (z := z) (hMin := hMin) ((b i).out (z := z) (hMin := hMin) hZ hX ρ (WM i)) *ᵥ
            magicL) ∧
      QRM15.logicalZErrProb ε ≤ 35 * ε ^ 3 + 2 ^ 15 * ε ^ 5 ∧
      (1 - ε) ^ 15 ≤ QRM15.acceptProb ε := by
  choose w hw hwe using fun (i : I) (hi : i ∈ g) => (b i).decDens_output_twirl hZ hX hρ hε
    (hgood i hi).1 (hgood i hi).2.1 (hgood i hi).2.2.1 (hgood i hi).2.2.2
  have hgsum : decDens (z := z) (hMin := hMin)
      (∑ i ∈ g, (b i).out (z := z) (hMin := hMin) hZ hX ρ (WM i)) =
      ((∑ i ∈ g.attach, w i.val i.property : ℝ) : ℂ) • (rhoOut ε).submatrix logicalEquiv
        logicalEquiv := by
    rw [decDens_sum, ← Finset.sum_attach, Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hwe i.val i.property
  refine ⟨∑ i ∈ g.attach, w i.val i.property,
    Finset.sum_nonneg fun i _ => hw i.val i.property, ?_, ?_,
    QRM15.logicalZErrProb_le hε0 hε1, QRM15.acceptProb_ge hε0 hε1⟩
  · rw [decDens_add, hgsum, decDens_sum, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add,
      dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, rhoOut_perp hρ hε, smul_eq_mul]
  · rw [decDens_add, hgsum, decDens_sum, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add,
      dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, rhoOut_magic, smul_eq_mul]

end Steane

end DistillSteps
