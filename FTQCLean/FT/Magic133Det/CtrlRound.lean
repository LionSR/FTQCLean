/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135.QuditVerifiedCat
import FTQCLean.FT.HilbertCliffordTeleport
import FTQCLean.FT.Magic133Det.MuxRound
import FTQCLean.FT.Magic133Det.CtrlTeleport

/-!
# One round of the measurement of a logical Clifford involution by a teleported gadget (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3) for a
stabilizer code without a transversal implementation of the measured Clifford operator. One
round of the measurement of a logical Clifford involution `U_L`: a verified cat state with one
qubit for each selected location; the selection of the ancilla
(`FTQCLean.FT.Magic133Det.Selection`), the teleportation and the selected correction
(`FTQCLean.FT.Magic133Det.CtrlTeleport`), every selected location controlled by its own cat
qubit; and the readout of the cat qubits in the `X` basis. The round is an instance of
`MuxRound.round₂`, so it is a round of the measurement of `U_L`
(`QCode.IdealDecoder.IsMeasRound`) and the deterministic Lemma 13.5
(`Lemma135Derived.lemma135_deterministic_of_isMeasRound`) applies to it.

**Scope restriction (ancillas given by their distance):** in the rounds `TeleRound`, with
`TeleRound.op`, `TeleRound.outcome`, `TeleRound.faults` and `TeleRound.isMeasRound`, the two
ancilla pairs of a round are any states within `s₀` and `s₁` Pauli errors of the ideal ancillas
whenever these numbers are at most `t`, charged `s₀ + s₁` faults. The data `TeleData` and the
other lemmas of this file carry no such restriction; the rounds `FoldRound` of
`FTQCLean.FT.Magic133Det.ShorRound` prepare both pairs by verified preparations, and Theorem 13.3
(`StabProtocol.Multi.Magic133.Det.exists_protocol_only_gate`) is proved with those rounds.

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
stabilizer code of distance at least `2 t + 1`: a frame of least weight and a reset gate of the
spare ancilla pair (which exists by `exists_resetGate`). -/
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
  /-- The reset gate of the spare pair. -/
  V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ
  /-- The reset gate is unitary. -/
  hVu : V ∈ Matrix.unitaryGroup (Fin 2 × ι → F2) ℂ
  /-- The reset gate maps the encoded Bell pair to the ancilla of the measured operator. -/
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

/-- **The teleported gadget with selected gates is fault-tolerant**: with ancilla pairs within
`s₀` and `s₁` Pauli errors of the ideal ones and faults of the body on `Φ`, the selection and
the correction form a gadget with selected gates for the measured operator
(`MuxRound.IsMuxFT`) with `s₀ + s₁ + #Φ` faults before any fault of a selected location. -/
theorem isMuxFT {Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ} {s₀ s₁ : ℕ}
    (hΓ₀ : Γ₀ ∈ nearSpace (bellState S) s₀) (hΓ₁ : Γ₁ ∈ nearSpace (cliffordAncState S d.Ubar) s₁)
    (b : Fin 2 × ι → F2) (mx mz : ι → F2) {Φ : Finset (TeleLoc ι)} {Nb : TeleLoc ι → Op3 ι}
    (hNb : IsBodyFault Φ Nb) :
    MuxRound.IsMuxFT (r := 2) d.dec d.UL (teleBil mx mz Nb)
      ((selLin Γ₀ Γ₁ b).compMultilinearMap (selML ι)) (prodML (CorrLoc ι) (Op3 ι))
      (selGate d.V) (d.corr mx mz) selLoc corrLoc (s₀ + s₁ + Φ.card) := by
  refine ⟨selGate_mem_selLoc d.V, fun p a => corrGate_mem_corrLoc _ _ _ _ _ _ p a,
    fun h0 => ?_, fun As Ac a Rs Rc hRs hRsA hRc hRcA => ?_⟩
  · obtain rfl : s₀ = 0 := by omega
    obtain rfl : s₁ = 0 := by omega
    obtain rfl : Φ = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨α, rfl⟩ := exists_eq_smul_of_mem_nearSpace_zero hΓ₀
    obtain ⟨β, rfl⟩ := exists_eq_smul_of_mem_nearSpace_zero hΓ₁
    obtain ⟨μ, hμ⟩ := exists_teleBil_eq_smul hNb
    obtain ⟨-, c, hc⟩ := d.corrPhase_spec mx mz
    refine ⟨μ * (α * β * cliffordAncState S d.Ubar b) * c, fun a => ?_⟩
    rw [show d.dec.enc.toMatrix = d.F.encoderMatrix d.z from rfl,
      LinearMap.compMultilinearMap_apply, selLin_smul_smul,
      selLin_selGate (Ubar := d.Ubar) d.hV, hμ, smul_smul, map_smul, LinearMap.smul_apply,
      smul_smul, Matrix.smul_mul, hc a, smul_smul, zpowMod_two]
  · have key := teleBil_isGa (span_range_subtype_val S.hat) d.hd
      (isSympDecoder_minWeightSympDecoder _ t) (implementsAction_encodedGate d.F d.z d.C)
      (isFrameAction_cliffordAction _ d.C) d.F d.z d.hMin
      (encodedGate_mul_encoderMatrix d.F d.z _) (d.corrPhase mx mz) mx mz a
      (selLin_mem_nearSpace d.V hΓ₀ hΓ₁ b a hRs hRsA) hNb hRc hRcA
    rw [zpowMod_two]
    have h := (Gadget.isGa_iff_isFTGate d.F d.z d.hMin d.hd).1 key
    rwa [show s₀ + s₁ + As.card + Φ.card + Ac.card = s₀ + s₁ + Φ.card + As.card + Ac.card by
      ring] at h

end TeleData

/-- **A branch of one round of the teleported measurement**: the two ancilla pairs with their
numbers of Pauli errors, the readout of the spare pair, the Bell record, the faults of the body
of the teleportation, the branch of the verified cat state, the faulty selected locations with
their operators, and the readout of the cat qubits. -/
structure TeleRound {S : StabCode ι} {t : ℕ} (d : TeleData S lam κ t) (n : ℕ) where
  /-- The ancilla pair prepared as the encoded Bell pair. -/
  Γ₀ : (Fin 2 × ι → F2) → ℂ
  /-- The ancilla pair prepared as the ancilla of the measured operator. -/
  Γ₁ : (Fin 2 × ι → F2) → ℂ
  /-- The number of faults of the first preparation. -/
  s₀ : ℕ
  /-- The number of faults of the second preparation. -/
  s₁ : ℕ
  /-- The first pair is within `s₀` Pauli errors of the encoded Bell pair. -/
  hΓ₀ : s₀ ≤ t → Γ₀ ∈ nearSpace (bellState S) s₀
  /-- The second pair is within `s₁` Pauli errors of the ancilla of the measured operator. -/
  hΓ₁ : s₁ ≤ t → Γ₁ ∈ nearSpace (cliffordAncState S d.Ubar) s₁
  /-- The readout of the spare pair. -/
  b : Fin 2 × ι → F2
  /-- The record of the Bell measurement. -/
  mx : ι → F2
  /-- The record of the Bell measurement. -/
  mz : ι → F2
  /-- The fault path of the body of the teleportation. -/
  Φ : Finset (TeleLoc ι)
  /-- The operators of the body of the teleportation. -/
  Nb : TeleLoc ι → Op3 ι
  /-- The operators of the body are faults on the fault path. -/
  hNb : IsBodyFault Φ Nb
  /-- The branch of the verified cat state. -/
  cat : QuditVerifiedCat.QVerCat 2 n
  /-- The faulty selected locations. -/
  T : Finset (SelLoc ι ⊕ CorrLoc ι)
  /-- The operators of the selection locations, by the values of the cat qubit. -/
  Λs : SelLoc ι → ZMod 2 → ZMod 2 → Op4 ι
  /-- The operators of the correction locations, by the values of the cat qubit. -/
  Λc : CorrLoc ι → ZMod 2 → ZMod 2 → Op3 ι
  /-- A fault-free selection location carries its selected gate. -/
  hΛs : ∀ p, Sum.inl p ∉ T → MuxRound.IsCleanAt (selGate d.V p) (Λs p)
  /-- A faulty selection location carries operators of the location. -/
  hΛsT : ∀ p, Sum.inl p ∈ T → ∀ x y, Λs p x y ∈ selLoc p
  /-- A fault-free correction location carries its selected gate. -/
  hΛc : ∀ p, Sum.inr p ∉ T → MuxRound.IsCleanAt (d.corr mx mz p) (Λc p)
  /-- A faulty correction location carries operators of the location. -/
  hΛcT : ∀ p, Sum.inr p ∈ T → ∀ x y, Λc p x y ∈ corrLoc p
  /-- The readout of the cat qubits. -/
  m : SelLoc ι ⊕ CorrLoc ι → ZMod 2

namespace TeleRound

variable {S : StabCode ι} {t n : ℕ} {d : TeleData S lam κ t}

/-- The Kraus operator of the round, the cat qubits placed at the selected locations by `e`,
with `tv` rounds of verification of the cat state. -/
noncomputable def op (e : Fin (n + 1) ≃ SelLoc ι ⊕ CorrLoc ι) (tv : ℕ) (b : TeleRound d n) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  MuxRound.round₂ (teleBil b.mx b.mz b.Nb)
    ((selLin b.Γ₀ b.Γ₁ b.b).compMultilinearMap (selML ι)) (prodML (CorrLoc ι) (Op3 ι))
    b.Λs b.Λc (QuditVerifiedCat.reindex e (b.cat.state tv)) b.m

/-- The reported value: the parity of the readout of the cat qubits. -/
def outcome (b : TeleRound d n) : ZMod 2 := ∑ p, b.m p

/-- The faults of the round: those of the two ancilla preparations, of the body of the
teleportation, of the cat state, and the faulty selected locations. -/
def faults (tv : ℕ) (b : TeleRound d n) : ℕ :=
  b.s₀ + b.s₁ + b.Φ.card + b.cat.faults tv + b.T.card

/-- **A round of the teleported measurement is a round of the measurement of the logical
Clifford involution** (Lemma 13.5): whatever the code, with as many faults as the branch has. -/
theorem isMeasRound (hpow : d.UL ^ 2 = 1) (e : Fin (n + 1) ≃ SelLoc ι ⊕ CorrLoc ι) (tv : ℕ)
    (b : TeleRound d n) : d.dec.IsMeasRound d.UL (b.faults tv) b.outcome (b.op e tv) := by
  by_cases h : b.s₀ ≤ t ∧ b.s₁ ≤ t
  · exact (d.isMuxFT (b.hΓ₀ h.1) (b.hΓ₁ h.2) b.b b.mx b.mz b.hNb).round₂_isMeasRound hpow b.m
      (QuditVerifiedCat.reindex_mem_filterSpace e (b.cat.mem_filterSpace tv)) b.hΛs b.hΛsT
      b.hΛc b.hΛcT
  · refine ⟨fun w hw => ?_, fun hs => ?_⟩ <;> simp only [faults] at * <;> omega

end TeleRound

end Magic133Det
