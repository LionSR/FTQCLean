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

/-- The state of a patch other than that of `a` does not depend on the bit of `a`. -/
theorem ancKet_update (m : ℕ) (a : Option κ) (u : Option κ → F2) (b : F2) {l : Fin (nPatch κ)}
    (hl : l ≠ ancPatch a) : ancKet m (Function.update u a b) l = ancKet m u l := by
  induction l using Fin.addCases with
  | left q =>
    have hq : some ((Fintype.equivFin κ).symm q) ≠ a := by
      rintro rfl
      exact hl (by simp [ancPatch, dataPatch])
    simp [ancKet, Function.update_of_ne hq]
  | right s =>
    by_cases hs : s = 0
    · subst hs
      have ha : (none : Option κ) ≠ a := by
        rintro rfl
        exact hl rfl
      simp [ancKet, Function.update_of_ne ha]
    · simp [ancKet, hs]

/-- Flipping the bit of `a` changes only the state of its patch. -/
theorem update_ancKet (m : ℕ) (u : Option κ → F2) (a : Option κ) :
    Function.update (ancKet m u) (ancPatch a) ((surfaceLogicalBlock m).ket (u a + 1)) =
      ancKet m (u + Pi.single a 1) := by
  have hu : u + Pi.single a 1 = Function.update u a (u a + 1) := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp
    · simp [hb]
  funext l
  by_cases hl : l = ancPatch a
  · subst hl
    rw [Function.update_self, ancKet_ancPatch, hu, Function.update_self]
  · rw [Function.update_of_ne hl, hu, ancKet_update m a u _ hl]

omit [DecidableEq κ] in
/-- With the ancilla in `|0⟩` the encoded basis state is that of the register. -/
theorem ancBasis_piOptionEquivProd_symm (m : ℕ) (v : κ → F2) :
    ancBasis m (Equiv.piOptionEquivProd.symm (0, v)) = regBasis m v := by
  funext X
  refine prod_congr rfl fun k _ => ?_
  induction k using Fin.addCases with
  | left q => simp [ancKet, patchKet]
  | right s => simp [ancKet, patchKet]

/-- **With the ancilla in `|0⟩` the encoding is that of the register**: the state `φ` of the
logical qubits next to `|0⟩` on the ancilla is encoded as `regEnc m φ`. -/
theorem ancEnc_tens (m : ℕ) (φ : (κ → F2) → ℂ) :
    ancEnc m (LogicalCompile.tens φ (Pi.single 0 1)) = regEnc m φ := by
  rw [ancEnc_eq_sum, MergeRecords.regEnc_eq_sum, ← Equiv.sum_comp Equiv.piOptionEquivProd.symm,
    Fintype.sum_prod_type, Fintype.sum_eq_single 0 fun a ha => ?_]
  · refine sum_congr rfl fun v _ => ?_
    rw [ancBasis_piOptionEquivProd_symm]
    simp [LogicalCompile.tens]
  · refine sum_eq_zero fun v _ => ?_
    simp [LogicalCompile.tens, ha]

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

/-- The logical `X̄` of the patch of a qubit flips its bit in an encoded basis state. -/
theorem XL_ancPatch_ancBasis (m : ℕ) (a : Option κ) (u : Option κ → F2) :
    SurfaceCNOT.XL (ancPatch a) *ᵥ ancBasis m u =
      (1 : ℂ) • ancBasis m (Equiv.addRight (Pi.single a 1) u) := by
  rw [one_smul]
  refine (MergeRecords.onPatch_mulVec_prod _ _ _).trans ?_
  rw [ancKet_ancPatch]
  change (fun X => ∏ l, Function.update (ancKet m u) (ancPatch a)
    (Pauli.toMatrix (surfaceLogicalBlock m).logX *ᵥ (surfaceLogicalBlock m).ket (u a)) l
      (getP l X)) = _
  rw [(surfaceLogicalBlock m).logX_mulVec_ket, update_ancKet]
  rfl

/-- **A one-patch operator acting on the encoded basis as a one-qubit matrix.** If `B` sends
every encoded basis state `|ā⟩` of a patch to `c ∑_b K_{ba} |b̄⟩`, then `B` on the patch of the
qubit `a` acts on the matrix of the encoding with an ancilla as `c` times `K` on `a`. -/
theorem onPatch_mul_ancMat_of_ket (m : ℕ) (a : Option κ)
    (B : Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ) (K : Matrix F2 F2 ℂ) (c : ℂ)
    (hB : ∀ y, B *ᵥ (surfaceLogicalBlock m).ket y =
      c • ∑ b, K b y • (surfaceLogicalBlock m).ket b) :
    onPatch (ancPatch a) B * Matrix.of (fun X u => ancBasis m u X) =
      c • (Matrix.of (fun X u => ancBasis m u X) * Qubit.onSite a K) := by
  ext X u
  set k := ancPatch a
  set M : Matrix (SurfReg (nPatch κ) m) (Option κ → F2) ℂ := Matrix.of (fun X u => ancBasis m u X)
  set P : (Option κ → F2) → ℂ := fun u => ∏ l ∈ univ.erase k, ancKet m u l (getP l X)
  have hsplit (u : Option κ → F2) (Y : SurfReg (nPatch κ) m) : ancBasis m u Y =
      ancKet m u k (getP k Y) * ∏ l ∈ univ.erase k, ancKet m u l (getP l Y) :=
    (Finset.mul_prod_erase univ _ (mem_univ k)).symm
  have hrest (u : Option κ → F2) (w) :
      ∏ l ∈ univ.erase k, ancKet m u l (getP l (setP k X w)) = P u :=
    prod_congr rfl fun l hl => by rw [getP_setP_ne (ne_of_mem_erase hl)]
  have hP (u : Option κ → F2) (b : F2) :
      ∏ l ∈ univ.erase k, ancKet m (Function.update u a b) l (getP l X) = P u :=
    prod_congr rfl fun l hl => by rw [ancKet_update m a u b (ne_of_mem_erase hl)]
  have hL : (onPatch k B * M) X u =
      (B *ᵥ (surfaceLogicalBlock m).ket (u a)) (getP k X) * P u := by
    rw [show (onPatch k B * M) X u = (onPatch k B *ᵥ fun Y => M Y u) X from rfl,
      onPatch_mulVec]
    simp only [M, Matrix.of_apply, hsplit, getP_setP, hrest, k, ancKet_ancPatch]
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hL, hB, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [M, Matrix.of_apply, CompilingEmbedded.onSite_apply_entry', mul_ite, mul_zero]
  rw [PrepRecords.sum_ite_agree]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [hsplit, hP, ancKet_ancPatch, Function.update_self]
  ring

end Patches

/-- **A norm-preserving operator on one patch preserves the norm on the register.** -/
theorem vecNormSq_onPatch_mulVec {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {i j : Fin n}
    (hij : i ≠ j) (B : Matrix (α → F2) (α → F2) ℂ)
    (hB : ∀ φ, vecNormSq (B *ᵥ φ) = vecNormSq φ) (Ψ : Reg n α → ℂ) :
    vecNormSq (onPatch i B *ᵥ Ψ) = vecNormSq Ψ := by
  simpa using sum_vecNormSq_onPatch hij (fun _ : Unit => B) (by simpa using hB) Ψ

end SurfaceComputation
