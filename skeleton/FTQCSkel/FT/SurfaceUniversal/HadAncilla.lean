/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.SrcRunRound

/-!
# The register of patches with an ancilla on the spare `|0̄⟩` patch

The logical Hadamard of `HadLogic` is a lattice-surgery program with one ancilla next to the
logical qubits `κ`. On the register of `|κ| + 2` patches the ancilla is the spare patch kept in
`|0̄⟩`; this file describes the register with that patch read as an extra logical qubit `none`.

* `ancPatch a`: the patch of the qubit `a : Option κ` (`dataPatch x` for `some x`, `spareZero`
  for `none`).
* `ancKet`, `ancBasis`, `ancEnc`: the encoding of the logical states of `Option κ` in the
  register, the spare `|+̄⟩` patch kept in `|+̄⟩`.
* `ancEnc_tens`: with the ancilla in `|0⟩` this is the encoding `regEnc` of the register.
* The action of the logical Paulis of the patches on the encoded basis, and the transport of a
  one-patch operator acting on the encoded basis as a one-qubit matrix
  (`onPatch_mul_ancMat_of_ket`), as for `regEnc` in `RealSurgery` and `SrcSource`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 to 17.3.4.
-/
open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery

section Patches

variable {κ : Type} [Fintype κ]

/-- The two spare patches are different. -/
theorem spareZero_ne_sparePlus : (spareZero : Fin (nPatch κ)) ≠ sparePlus := by
  intro e
  have := congrArg Fin.val e
  simp [spareZero, sparePlus] at this

/-- **The patch of a qubit of the register with an ancilla**: the patch of `x` for `some x`, the
spare `|0̄⟩` patch for the ancilla `none`. -/
noncomputable def ancPatch : Option κ → Fin (nPatch κ)
  | some x => dataPatch x
  | none => spareZero

/-- Different qubits have different patches. -/
theorem ancPatch_ne {a b : Option κ} (h : a ≠ b) : ancPatch a ≠ ancPatch b := by
  cases a with
  | none =>
    cases b with
    | none => exact absurd rfl h
    | some y => exact (dataPatch_ne_spareZero y).symm
  | some x =>
    cases b with
    | none => exact dataPatch_ne_spareZero x
    | some y => exact dataPatch_ne fun e => h (congrArg some e)

/-- No qubit sits on the spare `|+̄⟩` patch. -/
theorem ancPatch_ne_sparePlus (a : Option κ) : ancPatch a ≠ (sparePlus : Fin (nPatch κ)) := by
  cases a with
  | none => exact spareZero_ne_sparePlus
  | some x => exact dataPatch_ne_sparePlus x

/-- The state of the patch `k` in the encoding with an ancilla of the basis state `u`: `|u_x⟩` on
the patch of `x`, `|u_none⟩` on the spare `|0̄⟩` patch, `|+̄⟩` on the spare `|+̄⟩` patch. -/
noncomputable def ancKet (m : ℕ) (u : Option κ → F2) (k : Fin (nPatch κ)) :
    (SurfaceQubit m → F2) → ℂ :=
  Fin.addCases (fun q => (surfaceLogicalBlock m).ket (u (some ((Fintype.equivFin κ).symm q))))
    (fun s : Fin 2 =>
      if s = 0 then (surfaceLogicalBlock m).ket (u none) else (surfaceLogicalBlock m).ketPlus) k

/-- The state of the patch of a qubit is the encoded basis state of its bit. -/
theorem ancKet_ancPatch (m : ℕ) (u : Option κ → F2) (a : Option κ) :
    ancKet m u (ancPatch a) = (surfaceLogicalBlock m).ket (u a) := by
  cases a with
  | none => simp [ancKet, ancPatch, spareZero]
  | some x => simp [ancKet, ancPatch, dataPatch]

/-- The state of the spare `|+̄⟩` patch is `|+̄⟩`. -/
theorem ancKet_sparePlus (m : ℕ) (u : Option κ → F2) :
    ancKet m u sparePlus = (surfaceLogicalBlock m).ketPlus := by
  simp [ancKet, sparePlus]

/-- The state of every patch is a code state of the patch. -/
theorem ancKet_mem (m : ℕ) (u : Option κ → F2) (k : Fin (nPatch κ)) :
    ancKet m u k ∈ (surfaceCode m).toStabCode.codeSpace := by
  induction k using Fin.addCases with
  | left q =>
    simp only [ancKet, Fin.addCases_left]
    exact (surfaceLogicalBlock m).ket_mem_codeSpace _
  | right s =>
    simp only [ancKet, Fin.addCases_right]
    split_ifs
    · exact (surfaceLogicalBlock m).ket_mem_codeSpace _
    · exact (surfaceLogicalBlock m).ketPlus_mem_codeSpace

/-- **The encoding with an ancilla of the basis state `u`**: the product of the states of the
patches. -/
noncomputable def ancBasis (m : ℕ) (u : Option κ → F2) : SurfReg (nPatch κ) m → ℂ :=
  fun X => ∏ k, ancKet m u k (getP k X)

/-- The encoded basis states are code states of the register. -/
theorem ancBasis_mem (m : ℕ) (u : Option κ → F2) : ancBasis m u ∈ surfRegCode (nPatch κ) m :=
  fun k g hg => PatchRegister.onPatch_mulVec_prod k _
    (StabCode.mem_codeSpace.mp (ancKet_mem m u k) g hg)

variable [DecidableEq κ]

/-- **The encoding of the logical states of `κ` and the ancilla** in the register of patches of
`surfaceCode m`. -/
noncomputable def ancEnc (m : ℕ) : ((Option κ → F2) → ℂ) →ₗ[ℂ] (SurfReg (nPatch κ) m → ℂ) :=
  Matrix.mulVecLin (Matrix.of fun X u => ancBasis m u X)

/-- The encoding as a combination of the encoded basis states. -/
theorem ancEnc_eq_sum (m : ℕ) (Ψ : (Option κ → F2) → ℂ) :
    ancEnc m Ψ = ∑ u, Ψ u • ancBasis m u := by
  funext X
  simp [ancEnc, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Encoded states are code states of the register. -/
theorem ancEnc_mem (m : ℕ) (Ψ : (Option κ → F2) → ℂ) : ancEnc m Ψ ∈ surfRegCode (nPatch κ) m := by
  rw [ancEnc_eq_sum]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (ancBasis_mem m u)

-- SKEL unit=g17.had_ancilla size=S route=split the sum over `Option κ → F2` by the value at `none`
--   (`Equiv.piOptionEquivProd`); the terms with `u none = 1` vanish; for `u none = 0` the factors
--   agree patch by patch with `patchKet` (`Fin.addCases`)
/-- **With the ancilla in `|0⟩` the encoding is that of the register**: the state `φ` of the
logical qubits next to `|0⟩` on the ancilla is encoded as `regEnc m φ`. -/
theorem ancEnc_tens (m : ℕ) (φ : (κ → F2) → ℂ) :
    ancEnc m (LogicalCompile.tens φ (Pi.single 0 1)) = regEnc m φ := by
  sorry

/-- An operator sending every encoded basis state `u` to a multiple of the encoded basis state
`σ u` acts on encoded states through the corresponding monomial operator. -/
theorem mulVec_ancEnc {m : ℕ} {M : Matrix (SurfReg (nPatch κ) m) (SurfReg (nPatch κ) m) ℂ}
    (c : (Option κ → F2) → ℂ) (σ : (Option κ → F2) ≃ (Option κ → F2))
    (h : ∀ u, M *ᵥ ancBasis m u = c u • ancBasis m (σ u)) (Ψ : (Option κ → F2) → ℂ) :
    M *ᵥ ancEnc m Ψ = ancEnc m (fun u => c (σ.symm u) * Ψ (σ.symm u)) := by
  rw [ancEnc_eq_sum, ancEnc_eq_sum, Matrix.mulVec_sum,
    ← Equiv.sum_comp σ (fun u => (c (σ.symm u) * Ψ (σ.symm u)) • ancBasis m u)]
  simp only [Matrix.mulVec_smul, h, smul_smul, Equiv.symm_apply_apply, mul_comm]

omit [DecidableEq κ] in
/-- The logical `Z̄` of the patch of a qubit on an encoded basis state is the sign of its bit. -/
theorem ZL_ancPatch_ancBasis (m : ℕ) (a : Option κ) (u : Option κ → F2) :
    SurfaceCNOT.ZL (ancPatch a) *ᵥ ancBasis m u = ((-1 : ℂ) ^ (u a).val) • ancBasis m u :=
  MergeRecords.onPatch_mulVec_prod_of_eq_smul _ _ _ _ (by
    rw [ancKet_ancPatch]
    exact (surfaceLogicalBlock m).logZ_mulVec_ket _)

omit [DecidableEq κ] in
/-- The logical `X̄` of the spare `|+̄⟩` patch fixes the encoded basis states. -/
theorem XL_sparePlus_ancBasis (m : ℕ) (u : Option κ → F2) :
    SurfaceCNOT.XL sparePlus *ᵥ ancBasis m u = (1 : ℂ) • ancBasis m (Equiv.refl _ u) :=
  MergeRecords.onPatch_mulVec_prod_of_eq_smul _ _ _ _ (by
    rw [ancKet_sparePlus, one_smul]
    exact SurfaceCNOT.XL_plusBar)

-- SKEL unit=g17.had_ancilla size=S route=as `XL_dataPatch_regBasis`:
--   `MergeRecords.onPatch_mulVec_prod`, `logX_mulVec_ket`, then an analogue of `update_patchKet`
--   for `ancKet` (cases on `a`, `Fin.addCases` on the patch)
/-- The logical `X̄` of the patch of a qubit flips its bit in an encoded basis state. -/
theorem XL_ancPatch_ancBasis (m : ℕ) (a : Option κ) (u : Option κ → F2) :
    SurfaceCNOT.XL (ancPatch a) *ᵥ ancBasis m u =
      (1 : ℂ) • ancBasis m (Equiv.addRight (Pi.single a 1) u) := by
  sorry

-- SKEL unit=g17.had_ancilla size=M route=copy of `onPatch_mul_regMat_of_ket` (SrcSource) with
--   `ancBasis`, `ancPatch a` in place of `regBasis`, `dataPatch x`: split the product at the patch
--   of `a`, the other factors do not depend on `u a` (an `ancKet` analogue of
--   `PrepRecords.patchKet_update`), `PrepRecords.sum_ite_agree`
/-- **A one-patch operator acting on the encoded basis as a one-qubit matrix.** If `B` sends
every encoded basis state `|ā⟩` of a patch to `c ∑_b K_{ba} |b̄⟩`, then `B` on the patch of the
qubit `a` acts on the matrix of the encoding with an ancilla as `c` times `K` on `a`. -/
theorem onPatch_mul_ancMat_of_ket (m : ℕ) (a : Option κ)
    (B : Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ) (K : Matrix F2 F2 ℂ) (c : ℂ)
    (hB : ∀ y, B *ᵥ (surfaceLogicalBlock m).ket y =
      c • ∑ b, K b y • (surfaceLogicalBlock m).ket b) :
    onPatch (ancPatch a) B * Matrix.of (fun X u => ancBasis m u X) =
      c • (Matrix.of (fun X u => ancBasis m u X) * Qubit.onSite a K) := by
  sorry

end Patches

/-- **A norm-preserving operator on one patch preserves the norm on the register.** -/
theorem vecNormSq_onPatch_mulVec {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {i j : Fin n}
    (hij : i ≠ j) (B : Matrix (α → F2) (α → F2) ℂ)
    (hB : ∀ φ, vecNormSq (B *ᵥ φ) = vecNormSq φ) (Ψ : Reg n α → ℂ) :
    vecNormSq (onPatch i B *ᵥ Ψ) = vecNormSq Ψ := by
  simpa using sum_vecNormSq_onPatch hij (fun _ : Unit => B) (by simpa using hB) Ψ

end SurfaceComputation
