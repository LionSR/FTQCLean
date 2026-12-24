/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135.MagicPrep
import FTQCLean.FT.Magic133.MagicProtocol
import FTQCLean.FT.Magic133Det.CtrlRound

/-!
# Theorem 13.3 with the magic ancilla prepared by the deterministic Lemma 13.5 (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.3) with
the deterministic clause of Lemma 13.5. The magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the `T_j` gadget
is the encoded `T|+⟩` of the code of the magic ancilla (`Magic133.exists_magicFrame`). It is
prepared from any input by measuring the logical Clifford involution `T X T†` of that code
`2 t + 1` times, each round by the teleported gadget of `FTQCLean.FT.Magic133Det.CtrlRound`,
interleaved with Knill error correction, and by applying a transversal logical Pauli correction
when the majority of the reported values is `1`. No branch is discarded and no distillation is
used. The other gadgets are those of `StabProtocol.Multi.Magic133.protocol`.

**Scope restriction:** the ancilla pairs of the rounds are given by their distance to the ideal
ancillas (see `FTQCLean.FT.Magic133Det.CtrlRound`); the error correction between the rounds is
that of the code of the magic ancilla; storage is one layer of single-qubit faults.

Unit `g13.td_magic`.
-/

open Finset Matrix QCode CliffordCat

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open Distill134 MagicPrep Magic133Det DistillGadget
open CliffordMeasurement (eigProj)

/-! ### The measured operator on one qubit -/

/-- `X` on qubit `j` maps a vector `v` to `s ↦ v (s + e_j)`. -/
theorem toMatrix_X_mulVec_apply {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (v : (ι → F2) → ℂ) (s : ι → F2) :
    (Pauli.toMatrix (Pauli.X j : Pauli ι) *ᵥ v) s = v (s + Pi.single j 1) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (s + Pi.single j 1)]
  · rw [Pauli.toMatrix_X_apply, ite_eq_left (by rw [add_assoc, ZModModule.add_self, add_zero]),
      one_mul]
  · intro b _ hb
    rw [Pauli.toMatrix_X_apply, ite_eq_right fun h => hb (by
      rw [h, add_assoc, ZModModule.add_self, add_zero]), zero_mul]
  · simp

/-- `T` maps the constant vector `1` of one qubit to `√2 T|+⟩`. -/
theorem tGate_mulVec_one :
    Clifford.tGate (0 : Fin 1) *ᵥ (fun _ => (1 : ℂ)) = ((Real.sqrt 2 : ℝ) : ℂ) • magicL := by
  rw [tGate_eq_diagonal_magicStateT]
  funext s
  rw [Matrix.mulVec_diagonal]
  simp [magicL, e1]

/-- `T|+⟩` is an eigenvector of eigenvalue `ω 0 = 1` of the one-qubit Clifford involution
`T X T†`. -/
theorem tConjX_mulVec_magicL :
    tConjX (0 : Fin 1) *ᵥ magicL = CliffordMeasurement.ω (0 : ZMod 2) • magicL := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hX : Pauli.toMatrix (Pauli.X 0 : Pauli (Fin 1)) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 :=
    funext fun s => toMatrix_X_mulVec_apply 0 _ s
  have h := congrArg (· *ᵥ (fun _ => (1 : ℂ))) (tConjX_mul_tGate_mul_X (j := (0 : Fin 1)))
  simp only [← Matrix.mulVec_mulVec, hX, tGate_mulVec_one, Matrix.mulVec_smul] at h
  rw [AddChar.map_zero_eq_one, one_smul]
  exact smul_right_injective _ hs h

/-- `Z T|+⟩` is an eigenvector of eigenvalue `ω 1 = -1` of the one-qubit Clifford involution
`T X T†`. -/
theorem tConjX_mulVec_Z_magicL :
    tConjX (0 : Fin 1) *ᵥ (Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)) *ᵥ magicL) =
      CliffordMeasurement.ω (1 : ZMod 2) •
        (Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)) *ᵥ magicL) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hX : Pauli.toMatrix (Pauli.X 0 : Pauli (Fin 1)) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 :=
    funext fun s => toMatrix_X_mulVec_apply 0 _ s
  have h := congrArg (· *ᵥ (fun _ => (1 : ℂ)))
    (tConjX_mul_Z_mul_tGate_mul_X (j := (0 : Fin 1)))
  simp only [← Matrix.mulVec_mulVec, hX, tGate_mulVec_one, Matrix.mulVec_smul,
    Matrix.neg_mulVec, ← smul_neg] at h
  rw [CliffordMeasurement.ω_two_one, neg_one_smul]
  exact smul_right_injective _ hs h

/-- `T|+⟩` and `Z T|+⟩` span the states of one qubit. -/
theorem exists_eq_smul_magicL_add (y : (Fin 1 → F2) → ℂ) :
    ∃ a b : ℂ, y = a • magicL + b • (Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)) *ᵥ magicL) := by
  have hm : ∀ s, magicL s ≠ 0 := fun s => by
    rw [magicL, Function.comp_apply, GateTeleportation.magicStateT_apply]
    exact mul_ne_zero (Complex.exp_ne_zero _) (by simp)
  set u : (Fin 1 → F2) → ℂ := fun s => y s / magicL s
  refine ⟨(u 0 + u (fun _ => 1)) / 2, (u 0 - u (fun _ => 1)) / 2, ?_⟩
  funext s
  have hZ : (Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)) *ᵥ magicL) s =
      (-1) ^ (s 0).val * magicL s := by
    rw [Clifford.toMatrix_Z_eq_diagonal, Matrix.mulVec_diagonal]
  have hy : y s = u s * magicL s := by simp [u, div_mul_cancel₀ _ (hm s)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hZ, hy]
  rcases F2.eq_zero_or_eq_one (s 0) with h | h
  · obtain rfl : s = 0 := funext fun i => by fin_cases i; exact h
    rw [Pi.zero_apply, ZMod.val_zero, pow_zero]
    ring
  · obtain rfl : s = fun _ => 1 := funext fun i => by fin_cases i; exact h
    rw [show (1 : F2).val = 1 from rfl, pow_one]
    ring

/-- **The spectral projectors of `T X T†`**: on `a T|+⟩ + b Z T|+⟩` the projector of the value
`0` keeps `a T|+⟩` and that of the value `1` keeps `b Z T|+⟩`. -/
theorem eigProj_tConjX_mulVec (a b : ℂ) (c : ZMod 2) :
    eigProj (tConjX (0 : Fin 1)) c *ᵥ
        (a • magicL + b • (Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)) *ᵥ magicL)) =
      if c = 0 then a • magicL else b • (Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)) *ᵥ magicL) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    CliffordMeasurement.eigProj_mulVec_of_eigen tConjX_mulVec_magicL,
    CliffordMeasurement.eigProj_mulVec_of_eigen tConjX_mulVec_Z_magicL]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp

/-- **The eigenspace `+1` of `T X T†` is spanned by `T|+⟩`.** -/
theorem exists_eigProj_tConjX_zero (y : (Fin 1 → F2) → ℂ) :
    ∃ a : ℂ, eigProj (tConjX (0 : Fin 1)) (0 : ZMod 2) *ᵥ y = a • magicL := by
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_magicL_add y
  exact ⟨a, by rw [eigProj_tConjX_mulVec, ite_eq_left rfl]⟩

/-- **`Z` maps the eigenspace `-1` of `T X T†` into `ℂ T|+⟩`.** -/
theorem exists_Z_eigProj_tConjX_one (y : (Fin 1 → F2) → ℂ) :
    ∃ a : ℂ, Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)) *ᵥ
      (eigProj (tConjX (0 : Fin 1)) (1 : ZMod 2) *ᵥ y) = a • magicL := by
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_magicL_add y
  refine ⟨b, ?_⟩
  rw [eigProj_tConjX_mulVec, ite_eq_right one_ne_zero, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_Z _), Matrix.one_mulVec]

/-- The logical Clifford operator `T_j X_j T_j†` is an involution. -/
theorem tConjX_mul_self {k : ℕ} (j : Fin k) : tConjX j * tConjX j = 1 := by
  have hT : Clifford.tGate j * (Clifford.tGate j)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Clifford.tGate_mem_unitaryGroup j)
  rw [show tConjX j * tConjX j = tConjX j * Clifford.tGate j *
      Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) * (Clifford.tGate j)ᴴ by
    simp only [tConjX, Matrix.mul_assoc], tConjX_mul_tGate_mul_X, hT]

/-- **The one-qubit Clifford involution `T X T†`** (the correction of Protocol 13.1 for the Bell
outcome `X`), whose eigenspace `+1` is spanned by `T|+⟩`. -/
noncomputable def tConjXOne : _root_.Clifford (Fin 1) :=
  ⟨HierarchyTeleportation.teleportCorr ⟨Clifford.tGate 0, Clifford.tGate_mem_unitaryGroup 0⟩
    (Pauli.X 0), HierarchyTeleportation.teleportCorr_mem_clifford
      (Clifford.tGate_mem_hierarchy_three 0) _⟩

/-- The matrix of `tConjXOne` is `T X T†`. -/
theorem coe_tConjXOne :
    ((tConjXOne : Matrix.unitaryGroup (Fin 1 → F2) ℂ) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) =
      tConjX 0 :=
  HierarchyTeleportation.coe_teleportCorr _ _

/-- `tConjXOne` is an involution. -/
theorem tConjXOne_mul_self : tConjXOne * tConjXOne = 1 :=
  Subtype.ext (Subtype.ext ((congrArg₂ (· * ·) coe_tConjXOne coe_tConjXOne).trans
    (tConjX_mul_self 0)))

/-! ### The data of the deterministic preparation -/

section Gadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F : S.Frame (Fin k) κ}
  {z : F.toLogicalFrame.ZeroState} {j : Fin k} {t : ℕ}

/-- **The data of the deterministic preparation of the magic ancilla of `T_j`**: the data of
the teleported measurement of a logical Clifford involution `C` of the code of the magic
ancilla whose frame encodes `T|+⟩` as a nonzero multiple of the magic ancilla; `T|+⟩` spans the
eigenspace `+1` of `C`, and a transversal operator `⨂ Wc` implements a logical operator `Lc`
mapping the eigenspace `-1` into it. -/
structure DetData (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    (t : ℕ) where
  /-- The data of the teleported measurement over the code of the magic ancilla. -/
  td : TeleData (magicCode F z j) (Fin 1) (Fin (magicCode F z j).rank) t
  /-- The measured operator is an involution. -/
  hCC : td.C * td.C = 1
  /-- The factor of the encoded `T|+⟩`. -/
  c : ℂ
  /-- The factor is nonzero. -/
  hc0 : c ≠ 0
  /-- The frame encodes `T|+⟩` as `c` times the magic ancilla. -/
  hc : td.F.encoderMatrix td.z *ᵥ magicL = c • magicAnc F z j
  /-- The eigenspace `+1` of the measured operator is spanned by `T|+⟩`. -/
  hfix : ∀ y, ∃ a : ℂ, eigProj td.UL (0 : ZMod 2) *ᵥ y = a • magicL
  /-- The factors of the transversal correction. -/
  Wc : Fin 2 × ι → Matrix F2 F2 ℂ
  /-- The factors of the correction are unitary. -/
  hWc : ∀ p, Wc p ∈ Matrix.unitaryGroup F2 ℂ
  /-- The logical operator of the correction. -/
  Lc : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ
  /-- The transversal correction implements `Lc`. -/
  hWL : Matrix.piKron Wc * td.F.encoderMatrix td.z = td.F.encoderMatrix td.z * Lc
  /-- The correction maps the eigenspace `-1` of the measured operator into `ℂ T|+⟩`. -/
  hcorr : ∀ y, ∃ a : ℂ, Lc *ᵥ (eigProj td.UL (1 : ZMod 2) *ᵥ y) = a • magicL

set_option linter.unusedSectionVars false in
omit [Fintype κ] [DecidableEq κ] in
/-- **The data of the deterministic preparation exist for every stabilizer code** of distance
at least `2 t + 1` and every logical qubit `j`. -/
theorem nonempty_detData (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) : Nonempty (DetData F z j t) := by
  obtain ⟨F₁, hMin₁, hF₁⟩ := exists_magicFrame F z j
  obtain ⟨z₁⟩ := StabCode.LogicalFrame.nonempty_zeroState F₁.toLogicalFrame
  obtain ⟨c, hc0, hc⟩ := hF₁ z₁
  obtain ⟨f, hf⟩ := exists_zbar_eq F₁
  obtain ⟨V, hVu, hV⟩ := exists_resetGate F₁ z₁
    (tConjXOne : Matrix.unitaryGroup (Fin 1 → F2) ℂ).property
    (encodedGate_mul_encoderMatrix F₁ z₁ _)
  have hZe : Pauli.toMatrix (F₁.zbar 0) * F₁.encoderMatrix z₁ =
      F₁.encoderMatrix z₁ * Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)) := by
    have h := F₁.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z₁ (Pauli.Z 0)
    rwa [StabCode.LogicalFrame.toHom_Z] at h
  refine ⟨⟨⟨F₁, z₁, hMin₁, distGE_magicCode F z j hd, tConjXOne, V, hVu, hV⟩,
    tConjXOne_mul_self, c, hc0, hc, fun y => ?_, zWj F₁ 0, fun _ => siteHerm_mem_unitaryGroup _ _,
    sgn (f 0) • Pauli.toMatrix (Pauli.Z 0 : Pauli (Fin 1)), ?_, fun y => ?_⟩⟩
  · simpa only [TeleData.UL, coe_tConjXOne] using exists_eigProj_tConjX_zero y
  · rw [show Matrix.piKron (zWj F₁ 0) = sgn (f 0) • Pauli.toMatrix (F₁.zbar 0) by
      rw [hf 0, smul_smul, sgn_mul_self, one_smul], Matrix.smul_mul, hZe, Matrix.mul_smul]
  · obtain ⟨a, ha⟩ := exists_Z_eigProj_tConjX_one y
    refine ⟨sgn (f 0) * a, ?_⟩
    simp only [TeleData.UL, coe_tConjXOne]
    rw [Matrix.smul_mulVec, ha, smul_smul]

/-- **A branch of the deterministic preparation of the magic ancilla**: an EC branch on any
input, `2 t + 1` rounds of the teleported measurement interleaved with EC branches, and the
error after the transversal correction. -/
structure DetPrepBranch (dd : DetData F z j t) (n : ℕ) where
  /-- The input. -/
  ψ : (Fin 2 × ι → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : VerKnillBranch (magicCode F z j) t
  /-- The rounds. -/
  rounds : ℕ → TeleRound dd.td n
  /-- The EC branches between the rounds. -/
  ecs : ℕ → VerKnillBranch (magicCode F z j) t
  /-- The error after the correction. -/
  eb : CSSProtocol.ErrBranch (Fin 2 × ι)

namespace DetPrepBranch

variable {dd : DetData F z j t} {n : ℕ}

/-- The reported value: the majority of the values reported by the rounds. -/
noncomputable def outcome (b : DetPrepBranch dd n) : ZMod 2 :=
  qmaj t fun i => (b.rounds i).outcome

/-- The output of the branch: the first EC, the rounds interleaved with EC, the transversal
correction when the reported value is `1`, and the error. -/
noncomputable def state (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) (tv : ℕ)
    (b : DetPrepBranch dd n) : (Fin 2 × ι → F2) → ℂ :=
  (b.eb.E * FT.transversal1 (if b.outcome = 0 then fun _ => 1 else dd.Wc)) *ᵥ
    (IdealDecoder.measBlocks (fun _ i => (b.rounds i).op e tv) (fun _ i => (b.ecs i).2.op) t 1 *ᵥ
      (b.ec₀.2.op *ᵥ b.ψ))

/-- The faults of the branch. -/
noncomputable def faults (tv : ℕ) (b : DetPrepBranch dd n) : ℕ :=
  b.ec₀.faults + (IdealDecoder.blockFaults (fun _ i => (b.rounds i).faults tv)
    (fun _ i => (b.ecs i).faults) t 1 + b.eb.s)

omit [Fintype κ] [DecidableEq κ] in
/-- **Lemma 13.5, deterministic form, for the magic ancilla of `T_j` of any stabilizer code**:
every branch of the preparation is a fault-tolerant preparation, in the code of the magic
ancilla, of `T|+⟩`, whatever the outcomes. -/
theorem isFTPrep (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) (tv : ℕ)
    (b : DetPrepBranch dd n) : dd.td.dec.IsFTPrep magicL (b.state e tv) (b.faults tv) := by
  have hpow : dd.td.UL ^ 2 = 1 := by
    have h := congrArg (fun x : Clifford (Fin 1) =>
      ((x : Matrix.unitaryGroup (Fin 1 → F2) ℂ) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ)) dd.hCC
    simpa [TeleData.UL, sq] using h
  have hC : dd.td.dec.IsFTGate (if b.outcome = 0 then 1 else dd.Lc)
      (b.eb.E * FT.transversal1 (if b.outcome = 0 then fun _ => 1 else dd.Wc)) b.eb.s := by
    unfold TeleData.dec
    split_ifs
    · exact dd.td.F.transversal1_isFTGate dd.td.z dd.td.hMin dd.td.hd
        (fun _ => SteaneFTProtocol.one_unitary)
        (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.eb.hE
    · exact dd.td.F.transversal1_isFTGate dd.td.z dd.td.hMin dd.td.hd dd.hWc
        (by rw [FT.transversal1]; exact dd.hWL) b.eb.hE
  have hv : ∀ y, ∃ a : ℂ, (if b.outcome = 0 then 1 else dd.Lc) *ᵥ
      (IdealDecoder.blockProjQ (fun _ i => (b.rounds i).outcome) (fun _ => dd.td.UL) t 1 *ᵥ y) =
        a • magicL := by
    intro y
    have hP : IdealDecoder.blockProjQ (fun _ i => (b.rounds i).outcome) (fun _ => dd.td.UL) t 1 =
        eigProj dd.td.UL b.outcome := by
      simp [IdealDecoder.blockProjQ, VerifiedCatChain.descProd, outcome]
    rw [hP]
    rcases F2.eq_zero_or_eq_one b.outcome with h | h
    · rw [ite_eq_left h, Matrix.one_mulVec, h]
      exact dd.hfix y
    · rw [ite_eq_right (by rw [h]; exact one_ne_zero), h]
      exact dd.hcorr y
  have hB : ∀ B : VerKnillBranch (magicCode F z j) t, dd.td.dec.IsFTEC B.2.op B.faults :=
    fun B => VerKnillBranch.isFTEC dd.td.F dd.td.z dd.td.hMin dd.td.hd B
  exact IdealDecoder.measBlocks_correct_isFTPrep_of_isMeasRound (k := 1)
    (Ubar := fun _ => dd.td.UL) (oA := fun _ i => (b.rounds i).outcome) (fun _ _ => hpow)
    (fun _ _ i _ => (b.rounds i).isMeasRound hpow e tv) (fun _ _ j _ => hB (b.ecs j)) hC
    (hB b.ec₀) hv b.ψ

omit [Fintype κ] [DecidableEq κ] in
/-- **The deterministic preparation prepares the magic ancilla**: a branch with at most `t`
faults outputs a state within as many Pauli errors of `(I ⊗ T̄_j)|Φ̄⟩` as it has faults. -/
theorem state_mem_nearSpace (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι))
    (tv : ℕ) (b : DetPrepBranch dd n) (hb : b.faults tv ≤ t) :
    b.state e tv ∈ nearSpace (magicAnc F z j) (b.faults tv) := by
  have h := b.isFTPrep e tv
  unfold TeleData.dec at h
  exact mem_nearSpace_magicAnc_of_isFTPrep (F₁ := dd.td.F) (z₁ := dd.td.z) dd.td.hMin dd.td.hd
    dd.hc h hb

end DetPrepBranch

/-- The data of a branch of the `T_j` gadget: the branch of the deterministic preparation of
the magic ancilla, the Bell record of the teleportation through it, and the data of the
teleported Clifford correction. -/
structure DetMagicRec (dd : DetData F z j t) (n : ℕ) where
  /-- The branch of the preparation of the magic ancilla. -/
  prep : DetPrepBranch dd n
  /-- The record of the first Bell measurement. -/
  mx : ι → F2
  /-- The record of the first Bell measurement. -/
  mz : ι → F2
  /-- The data of the teleported Clifford correction. -/
  corr : VerTeleRec ι

variable {n : ℕ} (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) (tv : ℕ)

/-- **A Kraus branch of the `T_j` gadget with the magic ancilla prepared by the deterministic
Lemma 13.5** (Protocol 13.1): the preparation, the teleportation through the magic ancilla, and
the teleported Clifford correction with an ancilla prepared from verified cat states. -/
abbrev DetTBranch (dd : DetData F z j t) :=
  Σ r : DetMagicRec dd n, KBranch (verMagic F z (Clifford.tGate_mem_hierarchy_three j)
    (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (r.prep.state e tv) t r.corr.r r.mx r.mz r.corr.mx r.corr.mz)

/-- The faults of a branch of the `T_j` gadget: those of the preparation of the magic ancilla,
those of the teleportations, and those of the cat verifications of the correction ancilla. -/
noncomputable def DetTBranch.faults {dd : DetData F z j t} (b : DetTBranch e tv dd) : ℕ :=
  b.1.prep.faults tv + b.2.Φ.card + b.1.corr.r.catFaults
    (stateStab (corrAnc F z (Clifford.tGate_mem_hierarchy_three j)
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) b.1.mx b.1.mz)) t

variable (F z) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))

/-- **The `T_j` gadget with a deterministically prepared magic ancilla is fault-tolerant**
(Protocol 13.1, Definitions 10.10 and 10.11), with no post-selection. -/
theorem DetTBranch.isFTGate (dd : DetData F z j t) (b : DetTBranch e tv dd) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j) b.2.op (DetTBranch.faults e tv b) := by
  by_cases h : b.1.prep.faults tv ≤ t
  · exact (Gadget.isGa_iff_isFTGate F z hMin hd).mp
      (verMagic_hilbert_isGa S hd F z hMin (Clifford.tGate_mem_hierarchy_three j)
        (b.1.prep.state_mem_nearSpace e tv h) b.1.corr.r b.1.mx b.1.mz b.1.corr.mx b.1.corr.mz
        (A := fun _ => Unit) (fun _ => b.2.isFault) _)
  · have hgt : t < DetTBranch.faults e tv b := by unfold DetTBranch.faults; omega
    exact ⟨fun _ hr => absurd hr (by omega), fun _ hr => absurd hr (by omega)⟩

variable {κ' : Type} [NeZero k]

/-- **Theorem 13.3 for a stabilizer code with `k ≥ 1` logical qubits per block, with the magic
ancilla prepared by the deterministic Lemma 13.5** (Definition 10.5): the gadgets of
`StabProtocol.Multi.Magic133.protocol`, except that `T_j` is teleported through a magic ancilla
prepared by the measurement of a logical Clifford involution (`DetTBranch`).

**Scope restriction:** see the module docstring. -/
noncomputable def protocolDet [Finite κ'] {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (hMin₂ : F₂.IsMinWeight) (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2))
    (dd : ∀ j, DetData F z j t) :
    FTProtocol S.codeSpace t (Fin k → F2) where
  dec := F.toIdealDecoder z hMin hd
  prepState := Pi.single 0 1
  prepState_ne_zero h := by
    have h0 := congrFun h 0
    simp at h0
  prep := ⟨VerZeroBranch F z t, fun b => b.2.op, VerZeroBranch.faults⟩
  prep_ft b := VerZeroBranch.isFTPrep F z hMin hd b
  Outcome := Fin k → F2
  measProj o := Matrix.single o o 1
  measProj_isHermitian o := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]
  measProj_mul_self o := by rw [Matrix.single_mul_single_same, mul_one]
  sum_measProj := QCode.sum_single_self
  Residual := ι → F2
  meas := ⟨VerMeasBranch S t, VerMeasBranch.outcome f, VerMeasBranch.op k (zWs F),
    VerMeasBranch.faults k⟩
  meas_ft b := VerMeasBranch.isFTMeas F z hMin hd hf b
  Gate₁ := Fin k ⊕ Fin k ⊕ {p : Fin k × Fin k // p.1 ≠ p.2}
  gate₁Logical := blockGate₁
  gate₁ g := match g with
    | Sum.inl j => ⟨VerCliffBranch F z (hadC j) t, fun b => b.2.op, VerCliffBranch.faults⟩
    | Sum.inr (Sum.inl j) => ⟨DetTBranch e tv (dd j), fun b => b.2.op, DetTBranch.faults e tv⟩
    | Sum.inr (Sum.inr p) => ⟨VerCliffBranch F z (cnotC p) t, fun b => b.2.op,
        VerCliffBranch.faults⟩
  gate₁_ft g b := match g, b with
    | Sum.inl _, b => VerCliffBranch.isFTGate F z hMin hd b
    | Sum.inr (Sum.inl j), b => DetTBranch.isFTGate F z e tv hMin hd (dd j) b
    | Sum.inr (Sum.inr _), b => VerCliffBranch.isFTGate F z hMin hd b
  Gate := Fin k × Fin k
  arity _ := 2
  gateLogical g := crossCNOTBlocks g.1 g.2
  gate g := ⟨VerCXBranch F₂ z₂ g.1 g.2 t,
    fun b => b.2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm,
    VerCXBranch.faults⟩
  gate_ft _ b := VerCXBranch.isFTBlockGate F z hMin hd F₂ z₂ hMin₂ hF₂ b
  universal := isUniversal_blocks
  storage := ⟨CSSProtocol.ErrBranch ι, fun b => b.E * FT.transversal1 (fun _ => 1),
    CSSProtocol.ErrBranch.s⟩
  storage_ft b := F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
    (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.hE
  ec := ⟨VerKnillBranch S t, fun b => b.2.op, VerKnillBranch.faults⟩
  ec_ft b := VerKnillBranch.isFTEC F z hMin hd b
  switch := none

end Gadgets

/-! ### Existence -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 13.3 (Gottesman) for every stabilizer code with `k ≥ 1` logical qubits, with the
magic ancilla prepared by the deterministic Lemma 13.5**: for a code of distance at least
`2 t + 1` there is a universal fault-tolerant protocol whose preparation, error correction,
measurement, Clifford gates and storage are those of `StabProtocol.Multi.Magic133.protocol`, and
whose `T_j` gadget, for every `j`, is the gadget `DetTBranch` for some data of the
deterministic preparation: no branch is discarded and no distillation is used. -/
theorem exists_protocol_det (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (P : FTProtocol S.codeSpace t (Fin k → F2))
      (g : Fin k → P.Gate₁),
        P.dec = F.toIdealDecoder z hMin hd ∧
        P.prep = ⟨VerZeroBranch F z t, fun b => b.2.op, VerZeroBranch.faults⟩ ∧
        P.ec = ⟨VerKnillBranch S t, fun b => b.2.op, VerKnillBranch.faults⟩ ∧
        ∀ j : Fin k, P.gate₁Logical (g j) = Clifford.tGate j ∧
          ∃ (n : ℕ) (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) (tv : ℕ)
            (dd : DetData F z j t),
            P.gate₁ (g j) = ⟨DetTBranch e tv dd, fun b => b.2.op, DetTBranch.faults e tv⟩ := by
  have hι := nonempty_of_numLogical S hk
  obtain ⟨F, hMin⟩ := exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  obtain ⟨F₂, hF₂, hMin₂⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 2)
  obtain ⟨z₂⟩ := StabCode.LogicalFrame.nonempty_zeroState F₂.toLogicalFrame
  have hcard : Fintype.card (SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) - 1 + 1 =
      Fintype.card (SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) :=
    Nat.sub_add_cancel Fintype.card_pos
  let e := (finCongr hcard).trans (Fintype.equivFin _).symm
  let dd := fun j => Classical.choice (nonempty_detData F z j hd)
  exact ⟨hι, F, z, hMin, protocolDet F z e t hMin hd hf F₂ z₂ hMin₂ hF₂ dd,
    fun j => Sum.inr (Sum.inl j), rfl, rfl, rfl,
    fun j => ⟨rfl, _, e, t, dd j, rfl⟩⟩

end Existence

end StabProtocol.Multi.Magic133.Det
