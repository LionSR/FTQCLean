/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CliffordMeasurement.QuditVerifiedCat
import FTQCLean.FT.Gadget.Hilbert.CliffordTeleport
import FTQCLean.FT.Gadget.TeleportedClifford.MuxRound
import FTQCLean.FT.Gadget.TeleportedClifford.CtrlTeleport

/-!
# The data of the teleported measurement of a logical Clifford operator

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3) for a
stabilizer code without a transversal implementation of the measured Clifford operator. A round
of the measurement of a logical Clifford involution `U_L` consists of a verified cat state with
one qubit for each selected location; the selection of the ancilla
(`FTQCLean.FT.Gadget.TeleportedClifford.Selection`,
`FTQCLean.FT.Gadget.TeleportedClifford.TieSelect`), the teleportation and the selected correction
(`FTQCLean.FT.Gadget.TeleportedClifford.CtrlTeleport`), every selected location controlled by its
own cat qubit; and the readout of the cat qubits in the `X` basis. This file has the data of such a
round (`TeleData`: the frame, the measured operator and the phase of the selected correction) and
the lemmas on the fault-free circuit shared by the rounds. The rounds themselves, with both ancilla
pairs Kraus branches of the Shor preparation with verified cat states (Theorem 13.1,
`PauliFrame.Ancilla.verShorPrep`) and their faults counted at its locations and in its cat
verifications, are `FoldRound` (`FTQCLean.FT.Gadget.TeleportedClifford.ShorRound`), `StairRound`
(`FTQCLean.FT.Gadget.TeleportedClifford.StairRound`) and `TieRound`
(`FTQCLean.FT.Gadget.TeleportedClifford.TieRound`). The book prepares the ancillas of Theorem 13.2
by the Shor preparation of §13.1.1 (L11559–11561, L11580–11581), which satisfies Theorem 13.1
(L11216–11226).

Unit `g13.td_ctrl`.
-/

open Finset Matrix QCode

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- A state within no Pauli error of `ζ` is a multiple of `ζ`: the Pauli operators of weight zero
are phases. -/
theorem exists_eq_smul_of_mem_nearSpace_zero {Q : Type*} [Fintype Q] [DecidableEq Q]
    {ζ Γ : (Q → F2) → ℂ} (h : Γ ∈ nearSpace ζ 0) : ∃ α : ℂ, Γ = α • ζ := by
  have hle : nearSpace ζ 0 ≤ Submodule.span ℂ {ζ} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨E, hE, rfl⟩
    rw [GenPauli.weight_eq_zero.1 (Nat.le_zero.1 hE), Pauli.toMatrix_scalar, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ζ)
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 (hle h)
  exact ⟨α, hα.symm⟩

/-- Rescaling the two ancilla pairs rescales the selected ancilla by the product of the
factors. -/
theorem selLin_smul_smul (α β : ℂ) (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) (b : Fin 2 × ι → F2)
    (N : Op4 ι) : selLin (α • Γ₀) (β • Γ₁) b N = (α * β) • selLin Γ₀ Γ₁ b N := by
  have h : pairVec (α • Γ₀) (β • Γ₁) = (α * β) • pairVec Γ₀ Γ₁ := by
    funext u
    simp only [pairVec, Pi.smul_apply, smul_eq_mul]
    ring
  change takePair b (N *ᵥ pairVec _ _) = (α * β) • takePair b (N *ᵥ pairVec _ _)
  rw [h, Matrix.mulVec_smul, map_smul]

/-- Without faults in the body, the teleportation is a multiple of the teleportation with the
identity at every location of the body. -/
theorem exists_teleBil_eq_smul {Nb : TeleLoc ι → Op3 ι} (h : IsBodyFault ∅ Nb) :
    ∃ c : ℂ, ∀ (mx mz : ι → F2) (Γ : (Fin 2 × ι → F2) → ℂ) (R : Op3 ι),
      teleBil mx mz Nb Γ R = c • teleBil mx mz (fun _ => 1) Γ R := by
  choose c hc using fun l => h.2 l (Finset.notMem_empty l)
  set g : ι ⊕ (ι ⊕ (ι ⊕ ι)) → ℂ := Sum.elim (fun i => c (Sum.inl i))
    (Sum.elim (fun i => c (Sum.inr (Sum.inl i))) (Sum.elim (fun i => c (Sum.inr (Sum.inr i)))
      fun _ => 1))
  have hb : bodyOp Nb = (∏ j, g j) • bodyOp (ι := ι) fun _ => 1 := by
    have h1 := (knillBody (ι := ι) 1).map_smul_univ g (Sum.elim (fun _ => (1 : Op3 ι))
      (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => 1)))
    simp only [RingHom.id_apply] at h1
    rw [bodyOp, bodyOp, ← h1]
    refine congrArg _ (funext fun j => ?_)
    rcases j with i | i | i | i <;> simp [g, hc]
  refine ⟨∏ j, g j, fun mx mz Γ R => ?_⟩
  rw [teleBil_apply, teleBil_apply, hb, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- For a cat value `a ∈ ℤ/2` the power `U^a` is `1` for `a = 0` and `U` for `a = 1`. -/
theorem zpowMod_two {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (a : ZMod 2) :
    CliffordMeasurement.zpowMod U a = if a = 0 then 1 else U := by
  fin_cases a
  · exact pow_zero U
  · exact pow_one U

/-- **The data of the teleported measurement of a logical Clifford operator** `C` of a
stabilizer code of distance at least `2 t + 1`: a frame of least weight and a unitary of the
ancilla pair mapping the encoded Bell pair to the ancilla of `C` (which exists by
`exists_resetGate`), from which the readout gates of the spare pair are chosen. -/
structure TeleData (S : StabCode ι) (lam κ : Type) [Fintype lam] [DecidableEq lam] [Fintype κ]
    [DecidableEq κ] (t : ℕ) where
  /-- The frame of the code. -/
  F : S.Frame lam κ
  /-- The encoded zero state. -/
  z : F.toLogicalFrame.ZeroState
  /-- The frame has least weight. -/
  hMin : F.IsMinWeight
  /-- The code corrects `t` errors. -/
  hd : S.DistGE (2 * t + 1)
  /-- The measured logical Clifford operator. -/
  C : Clifford lam
  /-- An operator on the ancilla pair. -/
  V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ
  /-- The operator `V` is unitary. -/
  hVu : V ∈ Matrix.unitaryGroup (Fin 2 × ι → F2) ℂ
  /-- `V` maps the encoded Bell pair to the ancilla of the measured operator. -/
  hV : V *ᵥ bellState S = cliffordAncState S (encodedGate F z
    ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ))

namespace TeleData

variable {S : StabCode ι} {t : ℕ} (d : TeleData S lam κ t)

/-- The measured logical operator, as a matrix. -/
def UL : Matrix (lam → F2) (lam → F2) ℂ := ((d.C : Matrix.unitaryGroup (lam → F2) ℂ) : _)

/-- The encoded gate of the measured operator. -/
noncomputable def Ubar : Matrix (ι → F2) (ι → F2) ℂ := encodedGate d.F d.z d.UL

/-- The frame action of the measured operator. -/
noncomputable def w : Symp ι F2 →+ Symp ι F2 := cliffordAction d.F.toLogicalFrame d.C

/-- The ideal decoder of the code. -/
noncomputable def dec : IdealDecoder S.codeSpace t (lam → F2) :=
  d.F.toIdealDecoder d.z d.hMin d.hd

/-- The phase of the selected correction for the Bell record `(mx | mz)`: a phase with which the
two fault-free circuits agree (`exists_corrPhase`). -/
noncomputable def corrPhase (mx mz : ι → F2) : ℂ :=
  Classical.epsilon fun φ : ℂ => ‖φ‖ = 1 ∧ ∃ c : ℂ, ∀ a : ZMod 2,
    teleBil mx mz (fun _ => 1) (selAnc S d.Ubar a)
        (prodML (CorrLoc ι) (Op3 ι) fun p =>
          corrGate (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) d.w φ
            mx mz p a) *
      d.F.encoderMatrix d.z = c • (d.F.encoderMatrix d.z * if a = 0 then 1 else d.UL)

/-- The selected correction gates of the round with Bell record `(mx | mz)`. -/
noncomputable def corr (mx mz : ι → F2) (p : CorrLoc ι) (a : ZMod 2) : Op3 ι :=
  corrGate (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) d.w
    (d.corrPhase mx mz) mx mz p a

/-- The phase of the selected correction is a phase with which the two fault-free circuits act
on the code as the same multiple of the identity and of the measured operator. -/
theorem corrPhase_spec (mx mz : ι → F2) :
    ‖d.corrPhase mx mz‖ = 1 ∧ ∃ c : ℂ, ∀ a : ZMod 2,
      teleBil mx mz (fun _ => 1) (selAnc S d.Ubar a)
          (prodML (CorrLoc ι) (Op3 ι) fun p => d.corr mx mz p a) *
        d.F.encoderMatrix d.z = c • (d.F.encoderMatrix d.z * if a = 0 then 1 else d.UL) :=
  Classical.epsilon_spec (exists_corrPhase (span_range_subtype_val S.hat) d.hd
    (isSympDecoder_minWeightSympDecoder _ t) (implementsAction_encodedGate d.F d.z d.C)
    (isFrameAction_cliffordAction _ d.C) d.F d.z (encodedGate_mul_encoderMatrix d.F d.z _)
    (d.C : Matrix.unitaryGroup (lam → F2) ℂ).property mx mz)

end TeleData

end Magic133Det
