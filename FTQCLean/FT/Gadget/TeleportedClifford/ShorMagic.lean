/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.Selection
import FTQCLean.FT.Gadget.TeleportedClifford.ShorConj
import FTQCLean.FT.Gadget.TeleportedClifford.ShorLemma

/-!
# The magic ancilla of Theorem 13.3, prepared on two blocks of the code

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 and Lemma 13.5
(§13.3). The gate `T_j` on a block of a stabilizer code is teleported through the state
`(I ⊗ T_j)|Φ⟩` of the logical qubits of two blocks, for the Bell state `|Φ⟩ ∝ ∑ₐ |a⟩|a⟩`, a
stabilizer state. Lemma 13.5 for the code of two blocks prepares it fault-tolerantly from an
arbitrary state: the measured operators are `T_j P_a T_j†` for the generators `P_a` of the
stabilizer of `|Φ⟩`, all of them, and the correction is `T_j Q T_j†`. A layer of one-qubit Pauli
gates then gives the ancilla in the form used by the teleportation gadget.

## Main definitions

* `StabProtocol.Multi.Magic133.Det.bellMagic`: the input of Lemma 13.5 for `(I ⊗ T_j)|Φ⟩`.
* `StabProtocol.Multi.Magic133.Det.TwoBlockFrame`: a frame of least weight for two blocks of the
  code, with the logical operators of the blocks.
* `StabProtocol.Multi.Magic133.Det.MagicBranch`: the Kraus branches of the preparation.

## Main statements

* `StabProtocol.Multi.Magic133.Det.MagicBranch.state_mem_nearSpace`: a branch with `s ≤ t` faults
  outputs a state within `s` Pauli errors of the magic ancilla.
-/

open Finset Matrix QCode

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla ShorPrepared VerPrepared Magic133Det

/-! ### The magic state of the logical qubits of two blocks -/

section Logical

variable {lam : Type} [Fintype lam] [DecidableEq lam]

/-- The Bell state `∑ₐ |a⟩|a⟩` of the logical qubits of two blocks is the vectorized identity. -/
theorem bellState_bot : bellState (⊥ : StabCode lam) = vecState 1 := by
  have h : (⊥ : StabCode lam).projector = 1 := by
    refine Matrix.mulVec_injective <| funext <| fun v => ?_
    rw [StabCode.projector_eq_projMatrix, Matrix.one_mulVec]
    exact Submodule.projMatrix_mulVec_of_mem _ (by rw [StabCode.codeSpace_bot]; trivial)
  rw [bellState, h]

/-- The gate `T` on the qubit `j` of the second block maps the vectorized identity to the
vectorized gate `T_j`. -/
theorem tGate_mulVec_vecState_one (j : lam) :
    Clifford.tGate ((1 : Fin 2), j) *ᵥ vecState (1 : Matrix (lam → F2) (lam → F2) ℂ) =
      vecState (Clifford.tGate j) := by
  funext u
  rw [Clifford.tGate, Clifford.rot_eq_diagonal, Matrix.mulVec_diagonal, Clifford.tGate,
    Clifford.rot_eq_diagonal]
  simp only [vecState, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- **The input of Lemma 13.5 for the magic ancilla of `T_j`** (Theorem 13.3): the gate `T` on the
logical qubit `j` of the second block, and the Bell state of the logical qubits of two blocks with
any independent generators of its stabilizer. -/
noncomputable def bellMagic (j : lam) : StateData (Fin 2 × lam) where
  V := ⟨Clifford.tGate ((1 : Fin 2), j), Clifford.tGate_mem_unitaryGroup _⟩
  hV := Clifford.tGate_mem_hierarchy_three _
  R := stateStab (bellState (⊥ : StabCode lam))
  hR := (StabCode.numLogical_eq_zero_iff _).2
    (le_antisymm (isStateHat_stateStab_bellState _).dual_le
      (isStateHat_stateStab_bellState _).le_dual)
  ξ := bellState (⊥ : StabCode lam)
  hξ := mem_codeSpace_stateStab (bellState_ne_zero _)
  hξ0 := bellState_ne_zero _
  P := (StabCode.exists_isBasis _).choose
  hP := (StabCode.exists_isBasis _).choose_spec

/-- The state prepared by Lemma 13.5 for the magic ancilla is the vectorized gate `T_j`. -/
theorem bellMagic_state (j : lam) : (bellMagic j).state = vecState (Clifford.tGate j) := by
  change Clifford.tGate ((1 : Fin 2), j) *ᵥ bellState (⊥ : StabCode lam) = _
  rw [bellState_bot, tGate_mulVec_vecState_one]

end Logical

/-! ### Two blocks of the code -/

section TwoBlocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {k : ℕ} {κ : Type}

/-- **A frame for two blocks of the code** (Section 11.2.2): the logical operators are those of the
two blocks, and the decoder is of least weight. -/
structure TwoBlockFrame (F : S.Frame (Fin k) κ) where
  /-- The frame of the code of two blocks. -/
  F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) (Fin (S.blockPower (Fin 2)).rank)
  /-- An encoded zero state of two blocks. -/
  z₂ : F₂.toLogicalFrame.ZeroState
  hMin₂ : F₂.IsMinWeight
  hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2)

/-- Every frame of a code has a frame of two blocks. -/
theorem nonempty_twoBlockFrame (F : S.Frame (Fin k) κ) : Nonempty (TwoBlockFrame F) := by
  obtain ⟨F₂, hF₂, hMin₂⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 2)
  obtain ⟨z₂⟩ := StabCode.LogicalFrame.nonempty_zeroState F₂.toLogicalFrame
  exact ⟨⟨F₂, z₂, hMin₂, hF₂⟩⟩

variable {F : S.Frame (Fin k) κ} (z : F.toLogicalFrame.ZeroState) (B : TwoBlockFrame F)

/-- **The magic ancilla of the teleportation gadget is a Pauli operator applied to the state
prepared by Lemma 13.5** (Theorem 13.3), with the same operator for every `j`. -/
theorem TwoBlockFrame.exists_pauli_magicAnc :
    ∃ (R : Pauli (Fin 2 × ι)) (c : ℂ), ∀ j : Fin k,
      Pauli.toMatrix R *ᵥ (B.F₂.encoderMatrix B.z₂ *ᵥ (bellMagic j).state) =
        c • magicAnc F z j := by
  obtain ⟨R, c, -, h⟩ := exists_pauli_cliffordAncState F z
  obtain ⟨d, -, hd⟩ := F.toLogicalFrame.exists_encoderMatrix_eq_smul_blockPowerEnc z
    B.F₂.toLogicalFrame (fun p => by rw [B.hF₂]; rfl) (fun p => by rw [B.hF₂]; rfl) B.z₂
  refine ⟨R, d * c, fun j => ?_⟩
  rw [bellMagic_state, hd, Matrix.smul_mulVec, Matrix.mulVec_smul, h, smul_smul]

/-- The layer of one-qubit Pauli gates applied to the output of Lemma 13.5. -/
noncomputable def TwoBlockFrame.pauli : Pauli (Fin 2 × ι) := (B.exists_pauli_magicAnc z).choose

/-- An error on at most `s` qubits maps a state within `r` Pauli errors of `|ζ⟩` to a state within
`r + s` Pauli errors of `|ζ⟩`. -/
theorem siteErrors_mulVec_mem_nearSpace {Q : Type*} [Fintype Q] [DecidableEq Q]
    {E : Matrix (Q → F2) (Q → F2) ℂ} {s r : ℕ} (hE : E ∈ siteErrors (fun _ : Q => F2) s)
    {ζ ψ : (Q → F2) → ℂ} (hψ : ψ ∈ nearSpace ζ r) : E *ᵥ ψ ∈ nearSpace ζ (r + s) := by
  rw [siteErrors_eq_span] at hE
  induction hE using Submodule.span_induction with
  | mem A hA =>
    exact nearSpace_mono ζ (Nat.add_le_add_left hA r)
      (mulVec_mem_nearSpace_of_isSupportedOn (isSupportedOn_opSupport A) hψ)
  | zero => rw [Matrix.zero_mulVec]; exact zero_mem _
  | add A A' _ _ hA hA' => rw [Matrix.add_mulVec]; exact add_mem hA hA'
  | smul c A _ hA => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ c hA

variable [Nonempty ι] {t : ℕ}

/-- **A Kraus branch of the deterministic preparation of the magic ancilla of `T_j`** (Theorem
13.3): a branch of the preparation of Lemma 13.5 for `(I ⊗ T_j)|Φ⟩` in two blocks of the code,
and the error of the layer of Pauli gates that follows. -/
structure MagicBranch (𝔈 : ECFamily t) (B : TwoBlockFrame F) (hd : S.DistGE (2 * t + 1))
    (j : Fin k) where
  /-- The branch of the preparation of Lemma 13.5. -/
  prep : StateBranch 𝔈 (bellMagic j) B.F₂ B.z₂ B.hMin₂ (distGE_blockPower hd 2)
  /-- The error of the layer of Pauli gates. -/
  err : StabProtocol.ErrBranch (Fin 2 × ι)

namespace MagicBranch

variable {𝔈 : ECFamily t} {B} {hd : S.DistGE (2 * t + 1)} {j : Fin k}

/-- The output of the branch. -/
noncomputable def state (b : MagicBranch 𝔈 B hd j) : (Fin 2 × ι → F2) → ℂ :=
  b.err.E *ᵥ (Pauli.toMatrix (B.pauli z) *ᵥ StateBranch.state b.prep)

/-- The faults of the branch. -/
noncomputable def faults (b : MagicBranch 𝔈 B hd j) : ℕ := StateBranch.faults b.prep + b.err.s

/-- **The magic ancilla of `T_j` is prepared fault-tolerantly** (Lemma 13.5): a branch with
`s ≤ t` faults outputs a state within `s` Pauli errors of `(I ⊗ T̄_j)|Φ̄⟩`, whatever the outcomes
of the measurements. -/
theorem state_mem_nearSpace (b : MagicBranch 𝔈 B hd j) (hb : b.faults ≤ t) :
    b.state z ∈ nearSpace (magicAnc F z j) b.faults := by
  obtain ⟨c, hc⟩ := (B.exists_pauli_magicAnc z).choose_spec
  have h := toMatrix_mulVec_mem_nearSpace_mulVec (B.pauli z)
    (StateBranch.state_mem_nearSpace b.prep (le_trans (Nat.le_add_right _ _) hb))
  rw [show Pauli.toMatrix (B.pauli z) *ᵥ (B.F₂.encoderMatrix B.z₂ *ᵥ (bellMagic j).state) =
    c • magicAnc F z j from hc j] at h
  exact siteErrors_mulVec_mem_nearSpace b.err.hE (nearSpace_smul_le c _ _ h)

end MagicBranch

end TwoBlocks

end StabProtocol.Multi.Magic133.Det
