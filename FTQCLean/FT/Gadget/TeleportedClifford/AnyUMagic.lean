/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CliffordMeasurement.MagicProtocol
import FTQCLean.FT.Gadget.TeleportedClifford.AnyUFrame
import FTQCLean.FT.Gadget.TeleportedClifford.AnyUPlace
import FTQCLean.FT.Gadget.TeleportedClifford.ShorMagic

/-!
# Teleportation of any gate of the third level of the Clifford hierarchy

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 and Lemma 13.5
(§13.3). Let `U` be a gate of the third level of the Clifford hierarchy on the logical qubits of a
block of a stabilizer code. It is teleported through the state `(I ⊗ U)|Φ⟩` of the logical qubits
of two blocks, for the Bell state `|Φ⟩ ∝ ∑ₐ |a⟩|a⟩`, a stabilizer state.

* The ancilla is prepared by the deterministic clause of Lemma 13.5: the measured operators are
  `U P_a U†`, Clifford gates, for the generators `P_a` of the stabilizer of `|Φ⟩`, and the
  correction is `U Q U†` for a Pauli operator `Q`, a Clifford gate. No outcome is discarded. The
  state is prepared in the code of two blocks in which it is the ancilla of the teleportation gadget
  (`StabProtocol.Multi.Magic133.Det.AncFrame`), so nothing is applied to it before it is used.
* The correction of the teleportation is `U P U†` for the Pauli operator `P` of the Bell record: a
  Clifford gate, teleported as in Theorem 13.2.

The logical qubits are indexed by any finite type, so the block may consist of several blocks of a
smaller code.

## Main definitions

* `StabProtocol.Multi.Magic133.Det.gateMagic`: the input of Lemma 13.5 for `(I ⊗ U)|Φ⟩`.
* `StabProtocol.Multi.Magic133.Det.ECUBranch`: the Kraus branches of the gadget of `U`.

## Main statements

* `StabProtocol.Multi.Magic133.Det.ECUBranch.isFTGate`: the gadget is fault-tolerant.
-/

open Finset Matrix QCode CliffordCat CompilingEmbedded

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open Distill134 MagicPrep Magic133Det DistillGadget

/-! ### The magic state of the logical qubits of two blocks -/

section Logical

variable {lam : Type} [Fintype lam] [DecidableEq lam]

/-- A gate on the second block maps the vectorized identity to the vectorized gate: the state
`(I ⊗ U)∑ₐ |a⟩|a⟩`. -/
theorem embMat_mulVec_vecState_one (M : Matrix (lam → F2) (lam → F2) ℂ) :
    embMat (Prod.mk (1 : Fin 2)) M *ᵥ vecState (1 : Matrix (lam → F2) (lam → F2) ℂ) =
      vecState M := by
  funext u
  change ∑ s, embMat (Prod.mk (1 : Fin 2)) M u s * vecState 1 s = _
  rw [Finset.sum_eq_single fun p : Fin 2 × lam => u (0, p.2)]
  · rw [embMat_apply, vecState, Matrix.one_apply_eq, mul_one, ite_eq_left]
    · rfl
    · rintro ⟨a, i⟩ h
      fin_cases a
      · rfl
      · exact absurd rfl (h i)
  · intro s _ hs
    rw [embMat_apply, vecState, Matrix.one_apply]
    split_ifs with h1 h2
    · refine absurd (funext fun p => ?_) hs
      obtain ⟨a, i⟩ := p
      have h0 : u (0, i) = s (0, i) := h1 (0, i) fun k hk => by simp at hk
      fin_cases a
      · exact h0.symm
      · exact (congrFun h2 i).trans h0.symm
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The input of Lemma 13.5 for the magic ancilla of `U`** (Theorem 13.3): the gate `U` on the
logical qubits of the second block, of the third level of the Clifford hierarchy, and the Bell
state of the logical qubits of two blocks with any independent generators of its stabilizer. -/
noncomputable def gateMagic {U : Matrix.unitaryGroup (lam → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy lam 3) : StateData (Fin 2 × lam) where
  V := embU (Prod.mk_right_injective (1 : Fin 2)) U
  hV := Clifford.embU_mem_hierarchy_three _ hU
  R := stateStab (bellState (⊥ : StabCode lam))
  hR := (StabCode.numLogical_eq_zero_iff _).2
    (le_antisymm (isStateHat_stateStab_bellState _).dual_le
      (isStateHat_stateStab_bellState _).le_dual)
  ξ := bellState (⊥ : StabCode lam)
  hξ := mem_codeSpace_stateStab (bellState_ne_zero _)
  hξ0 := bellState_ne_zero _
  P := (StabCode.exists_isBasis _).choose
  hP := (StabCode.exists_isBasis _).choose_spec

/-- The state prepared by Lemma 13.5 for the magic ancilla of `U` is the vectorized gate `U`. -/
theorem gateMagic_state {U : Matrix.unitaryGroup (lam → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy lam 3) :
    (gateMagic hU).state = vecState (U : Matrix (lam → F2) (lam → F2) ℂ) := by
  change embMat (Prod.mk (1 : Fin 2)) (U : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
    bellState (⊥ : StabCode lam) = _
  rw [bellState_bot, embMat_mulVec_vecState_one]

end Logical

/-! ### The gadget of the gate `U` -/

section Gadget

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι}
  {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] {F : S.Frame lam κ}
  {z : F.toLogicalFrame.ZeroState} {t : ℕ} {U : Matrix.unitaryGroup (lam → F2) ℂ}

omit [Fintype κ] [DecidableEq κ] in
/-- **The magic ancilla of `U` is prepared fault-tolerantly** (Lemma 13.5): a branch of the
deterministic preparation with `s ≤ t` faults outputs a state within `s` Pauli errors of the
ancilla `(I ⊗ Ū)|Φ̄⟩` of the teleportation gadget, whatever the outcomes of the measurements. -/
theorem state_gateMagic_mem_nearSpace {𝔈 : ECFamily t} {B : AncFrame F z}
    {hd : S.DistGE (2 * t + 1)} (hU : U ∈ Clifford.hierarchy lam 3)
    (b : StateBranch 𝔈 (gateMagic hU) B.F₂ B.z₂ B.hMin₂ (B.distGE hd))
    (hb : StateBranch.faults b ≤ t) :
    StateBranch.state b ∈ nearSpace (cliffordAncState S
      (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ))) (StateBranch.faults b) := by
  have h := StateBranch.state_mem_nearSpace b hb
  rw [gateMagic_state, B.encoder_mulVec] at h
  exact nearSpace_smul_le _ _ _ h

/-- The data of a branch of the gadget of `U`: the branch of the deterministic preparation of the
magic ancilla, the Bell record of the teleportation through it, and the data of the teleported
Clifford correction. -/
structure ECURec (𝔈 : ECFamily t) (B : AncFrame F z) (hd : S.DistGE (2 * t + 1))
    (hU : U ∈ Clifford.hierarchy lam 3) where
  /-- The branch of the preparation of the magic ancilla. -/
  prep : StateBranch 𝔈 (gateMagic hU) B.F₂ B.z₂ B.hMin₂ (B.distGE hd)
  /-- The record of the first Bell measurement. -/
  mx : ι → F2
  /-- The record of the first Bell measurement. -/
  mz : ι → F2
  /-- The data of the teleported Clifford correction. -/
  corr : VerTeleRec ι

/-- **A Kraus branch of the gadget of `U`** (Theorem 13.3, Protocol 13.1), for any gate `U` of the
third level of the Clifford hierarchy: the preparation of the magic ancilla by Lemma 13.5, the
teleportation through it, and the teleported Clifford correction `U P U†` with an ancilla prepared
from verified cat states. -/
abbrev ECUBranch (𝔈 : ECFamily t) (B : AncFrame F z) (hd : S.DistGE (2 * t + 1))
    (hU : U ∈ Clifford.hierarchy lam 3) :=
  Σ r : ECURec 𝔈 B hd hU, KBranch (verMagic F z hU (Subtype.val : S.hat → Symp ι F2)
    (minWeightSympDecoder Subtype.val) (StateBranch.state r.prep) t r.corr.r r.mx r.mz
    r.corr.mx r.corr.mz)

/-- The faults of a branch of the gadget of `U`: those of the preparation of the magic ancilla,
those of the teleportations, and those of the cat verifications of the correction ancilla. -/
noncomputable def ECUBranch.faults {𝔈 : ECFamily t} {B : AncFrame F z}
    {hd : S.DistGE (2 * t + 1)} {hU : U ∈ Clifford.hierarchy lam 3} (b : ECUBranch 𝔈 B hd hU) :
    ℕ :=
  StateBranch.faults b.1.prep + b.2.Φ.card + b.1.corr.r.catFaults
    (stateStab (corrAnc F z hU (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) b.1.mx b.1.mz)) t

/-- **The gadget of `U` is fault-tolerant** (Theorem 13.3, Definitions 10.10 and 10.11), for every
gate `U` of the third level of the Clifford hierarchy and whatever the fault-tolerant family of
error-correction gadgets in the preparation of its magic ancilla. -/
theorem ECUBranch.isFTGate (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) {𝔈 : ECFamily t}
    {B : AncFrame F z} {hU : U ∈ Clifford.hierarchy lam 3} (b : ECUBranch 𝔈 B hd hU) :
    (F.toIdealDecoder z hMin hd).IsFTGate (U : Matrix (lam → F2) (lam → F2) ℂ) b.2.op
      (ECUBranch.faults b) := by
  by_cases h : StateBranch.faults b.1.prep ≤ t
  · exact (Gadget.isGa_iff_isFTGate F z hMin hd).mp
      (verMagic_hilbert_isGa S hd F z hMin hU (Γ := StateBranch.state b.1.prep)
        (s := StateBranch.faults b.1.prep)
        (state_gateMagic_mem_nearSpace (hd := hd) hU b.1.prep h) b.1.corr.r b.1.mx b.1.mz
        b.1.corr.mx b.1.corr.mz (A := fun _ => Unit) (fun _ => b.2.isFault) _)
  · have hgt : t < ECUBranch.faults b := by unfold ECUBranch.faults; omega
    exact ⟨fun _ hr => absurd hr (by omega), fun _ hr => absurd hr (by omega)⟩

end Gadget

end StabProtocol.Multi.Magic133.Det
