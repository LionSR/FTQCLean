/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135.MagicPrep
import FTQCLean.FT.Magic133.MagicProtocol
import FTQCLean.FT.Magic133Det.CtrlRound

/-!
# The data of the deterministic preparation of the magic ancilla

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.3) with
the deterministic clause of Lemma 13.5. The magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the `T_j` gadget
is the encoded `T|+⟩` of the code of the magic ancilla (`Magic133.exists_magicFrame`). It is
prepared from any input by measuring the logical Clifford involution `T X T†` of that code
`2 t + 1` times, interleaved with error correction, and by applying a transversal logical
correction when the majority of the reported values is `1`. This file has the spectral facts on
`T X T†` and the data of this preparation (`DetData`), which exist for every stabilizer code of
distance at least `2 t + 1` (`nonempty_detData`). The rounds of the measurement and the
protocol are those of `FTQCLean.FT.Magic133Det.TieRound` and
`FTQCLean.FT.Magic133Det.TieMagic`.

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

end Gadgets

end StabProtocol.Multi.Magic133.Det
