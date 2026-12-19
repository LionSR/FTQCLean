/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic133.VerGadgets
import FTQCLean.FT.Magic133Det.CtrlRound
import FTQCSkel.FT.Magic133Det.TieFlat
import FTQCSkel.FT.Magic133Det.TieSelect

/-!
# The teleported measurement of a logical Clifford involution from prepared ancillas (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3) for a
stabilizer code without transversal Clifford gates, with Theorems 13.1 and 13.2. One round of
the measurement of a logical Clifford involution `U_L`, as in
`FTQCLean.FT.Magic133Det.CtrlRound`, with two changes.

* The two ancilla pairs `|Φ̄⟩` and `(I ⊗ Ū)|Φ̄⟩` are Kraus branches of the Shor preparation
  with verified cat states (`PauliFrame.Ancilla.verShorPrep`, Theorem 13.1), with arbitrary
  faults at their locations; their faults are the faulty locations and the faults of the cat
  verifications.
* The pair that is not teleported through is not reset by a gate on the whole pair: each of its
  qubits receives a one-qubit gate selected by the cat value and is read out
  (`FTQCSkel.FT.Magic133Det.TieSelect`), and the phase between the two amplitudes of the record
  is put into the phase location of the correction.

Unit `g13.tt_round`.
-/

open Finset Matrix QCode

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla StabProtocol.Multi.ShorPrepared

/-- **A Kraus branch of the Shor preparation with verified cat states is near the prepared
state** (Theorem 13.1): with at most `t` faults, counting those of the cat verifications, its
output is within as many Pauli errors of the state. -/
theorem verShorPrep_op_mem_nearSpace {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat) {t : ℕ}
    (r : VerShorRec Q) (p : KBranch (verShorPrep ζ t r))
    (h : p.Φ.card + r.catFaults (stateStab ζ) t ≤ t) :
    p.op ∈ nearSpace ζ (p.Φ.card + r.catFaults (stateStab ζ) t) :=
  (verShorPrep ζ t r).krausOp_mem_of_forall_pauli
    (fun _ hPf => verShorPrep_pauliBranch_mem_nearSpace hζ hT t r hPf h) (A := fun _ => Unit)
    (fun _ => p.isFault) _

/-- **A Kraus branch of the Shor preparation of the state `ζ` with verified cat states**
(Theorem 13.1): the data of the preparation and the faults at its locations. -/
abbrev VerAncBranch {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (ζ : (Q → F2) → ℂ)
    (t : ℕ) :=
  Σ r : VerShorRec Q, KBranch (verShorPrep ζ t r)

/-- The faults of a branch of the Shor preparation: its faulty locations and the faults of its
cat verifications. -/
noncomputable def VerAncBranch.faults {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {ζ : (Q → F2) → ℂ} {t : ℕ} (p : VerAncBranch ζ t) : ℕ :=
  p.2.Φ.card + p.1.catFaults (stateStab ζ) t

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- **The readout gates of the spare ancilla pair**: one-qubit unitaries `W a q` for the two cat
values `a` and phases `θ b` such that, for every record `b`, the amplitude of `b` in the Bell
pair after the gates `W 1` is `θ b` times its amplitude in the ancilla of `Ū` after the gates
`W 0`. -/
structure ResetData (S : StabCode ι) (Ubar : Matrix (ι → F2) (ι → F2) ℂ) where
  /-- The one-qubit gates on the spare pair, by the cat value. -/
  W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ
  /-- The gates are unitary. -/
  hW : ∀ a q, W a q ∈ Matrix.unitaryGroup F2 ℂ
  /-- The phase between the two amplitudes of a record. -/
  θ : (Fin 2 × ι → F2) → ℂ
  /-- The phases have modulus one. -/
  hθ : ∀ b, ‖θ b‖ = 1
  /-- The two amplitudes of a record differ by its phase. -/
  hWθ : ∀ b, (Matrix.piKron (W 1) *ᵥ bellState S) b =
    θ b * (Matrix.piKron (W 0) *ᵥ cliffordAncState S Ubar) b

/-- A unitary matrix keeps the sum of the squared moduli of the amplitudes of a vector. -/
theorem sum_norm_sq_mulVec_of_mem_unitaryGroup {n : Type} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) (v : n → ℂ) :
    ∑ x, ‖(V *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have h : ∀ w : n → ℂ, ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply,
      ← Complex.conj_mul']
    rfl
  apply Complex.ofReal_injective
  rw [h, h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.1 hV, one_mulVec]

namespace TeleData

variable {S : StabCode ι} {t : ℕ} (d : TeleData S lam κ t)

/-- **Readout gates exist** for the ancilla of every logical Clifford involution: the Bell pair
and the ancilla are stabilizer states of the same norm. -/
theorem nonempty_resetData : Nonempty (ResetData S d.Ubar) := by
  have hζ₀ : cliffordAncState S d.Ubar ≠ 0 :=
    cliffordAncState_encodedGate_ne_zero d.F d.z (d.C : Matrix.unitaryGroup (lam → F2) ℂ).property
  have hnorm : ∑ x, ‖cliffordAncState S d.Ubar x‖ ^ 2 = ∑ x, ‖bellState S x‖ ^ 2 := by
    rw [Ubar, UL, ← d.hV]
    exact sum_norm_sq_mulVec_of_mem_unitaryGroup d.hVu _
  obtain ⟨W₀, W₁, θ, hW₀, hW₁, hθ, hWθ⟩ := exists_readoutBasis hζ₀ (bellState_ne_zero S)
    (isStateHat_stateStab_cliffordAncState (implementsAction_encodedGate d.F d.z d.C) hζ₀)
    (isStateHat_stateStab_bellState S) hnorm
  refine ⟨⟨fun a => if a = 0 then W₀ else W₁, fun a q => ?_, θ, hθ, fun b => ?_⟩⟩
  · split_ifs
    exacts [hW₀ q, hW₁ q]
  · simpa using hWθ b

/-- The selected correction gates of the round with record `b` of the spare pair and Bell
record `(mx | mz)`: those of `TeleData.corr` with the phase divided by the phase of `b`. -/
noncomputable def rcorr (rd : ResetData S d.Ubar) (b : Fin 2 × ι → F2) (mx mz : ι → F2)
    (p : CorrLoc ι) (a : ZMod 2) : Op3 ι :=
  corrGate (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) d.w
    (d.corrPhase mx mz * (rd.θ b)⁻¹) mx mz p a

/-- **The teleported gadget with selected gates and one-qubit readout gates is
fault-tolerant**: with ancilla pairs within `s₀` and `s₁` Pauli errors of the ideal ones and
faults of the body on `Φ`, the selection and the correction form a gadget with selected gates
for the measured operator with `s₀ + s₁ + #Φ` faults before any fault of a selected location. -/
theorem isMuxFT_reset (rd : ResetData S d.Ubar) {Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ} {s₀ s₁ : ℕ}
    (hΓ₀ : Γ₀ ∈ nearSpace (bellState S) s₀) (hΓ₁ : Γ₁ ∈ nearSpace (cliffordAncState S d.Ubar) s₁)
    (b : Fin 2 × ι → F2) (mx mz : ι → F2) {Φ : Finset (TeleLoc ι)} {Nb : TeleLoc ι → Op3 ι}
    (hNb : IsBodyFault Φ Nb) :
    MuxRound.IsMuxFT (r := 2) d.dec d.UL (teleBil mx mz Nb)
      ((selLin Γ₀ Γ₁ b).compMultilinearMap (rselML ι)) (prodML (CorrLoc ι) (Op3 ι))
      (rselGate rd.W) (d.rcorr rd b mx mz) rselLoc corrLoc (s₀ + s₁ + Φ.card) := by
  have hU2 : d.UL ^ 2 = 1 := by
    simpa [UL, sq] using congrArg
      (fun g : Clifford lam => ((g : Matrix.unitaryGroup (lam → F2) ℂ) :
        Matrix (lam → F2) (lam → F2) ℂ)) d.hCC
  refine ⟨hU2, rselGate_mem_rselLoc rd.W, fun p a => corrGate_mem_corrLoc _ _ _ _ _ _ p a,
    fun h0 => ?_, fun As Ac a Rs Rc hRs hRsA hRc hRcA => ?_⟩
  · obtain rfl : s₀ = 0 := by omega
    obtain rfl : s₁ = 0 := by omega
    obtain rfl : Φ = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨α, rfl⟩ := exists_eq_smul_of_mem_nearSpace_zero hΓ₀
    obtain ⟨β, rfl⟩ := exists_eq_smul_of_mem_nearSpace_zero hΓ₁
    obtain ⟨μ, hμ⟩ := exists_teleBil_eq_smul hNb
    obtain ⟨-, c, hc⟩ := d.corrPhase_spec mx mz
    have hθ : rd.θ b ≠ 0 := fun h => by simpa [h] using rd.hθ b
    -- the correction with the divided phase is a multiple of the correction of `TeleData.corr`
    have hcorr : ∀ a : ZMod 2, prodML (CorrLoc ι) (Op3 ι) (fun p => d.rcorr rd b mx mz p a) =
        (if a = 0 then 1 else (rd.θ b)⁻¹) •
          prodML (CorrLoc ι) (Op3 ι) (fun p => d.corr mx mz p a) := fun a => by
      simp only [rcorr, corr, prodML_corrGate, smul_smul]
      split_ifs
      · rw [one_mul]
      · rw [mul_comm]
    -- the amplitude of the record, divided by its phase for `a = 1`, does not depend on `a`
    have hamp : ∀ a : ZMod 2,
        (if a = 0 then (Matrix.piKron (rd.W 0) *ᵥ cliffordAncState S d.Ubar) b
          else (Matrix.piKron (rd.W 1) *ᵥ bellState S) b) * (if a = 0 then 1 else (rd.θ b)⁻¹) =
        (Matrix.piKron (rd.W 0) *ᵥ cliffordAncState S d.Ubar) b := fun a => by
      split_ifs
      · rw [mul_one]
      · rw [rd.hWθ, mul_comm (rd.θ b), mul_assoc, mul_inv_cancel₀ hθ, mul_one]
    refine ⟨μ * (α * β * (Matrix.piKron (rd.W 0) *ᵥ cliffordAncState S d.Ubar) b) * c,
      fun a => ?_⟩
    rw [show d.dec.enc.toMatrix = d.F.encoderMatrix d.z from rfl,
      LinearMap.compMultilinearMap_apply, selLin_smul_smul, selLin_rselGate, hμ, smul_smul,
      map_smul, LinearMap.smul_apply, hcorr a, map_smul, smul_smul, smul_smul, Matrix.smul_mul,
      hc a, smul_smul, zpowMod_two]
    refine congrArg (· • _) ?_
    conv_rhs => rw [← hamp a]
    ring
  · have key := teleBil_isGa (span_range_subtype_val S.hat) d.hd
      (isSympDecoder_minWeightSympDecoder _ t) (implementsAction_encodedGate d.F d.z d.C)
      (isFrameAction_cliffordAction _ d.C) d.F d.z d.hMin
      (encodedGate_mul_encoderMatrix d.F d.z _) (d.corrPhase mx mz * (rd.θ b)⁻¹) mx mz a
      (selLin_rsel_mem_nearSpace rd.W hΓ₀ hΓ₁ b a hRs hRsA) hNb hRc hRcA
    rw [zpowMod_two]
    have h := (Gadget.isGa_iff_isFTGate d.F d.z d.hMin d.hd).1 key
    rwa [show s₀ + s₁ + As.card + Φ.card + Ac.card = s₀ + s₁ + Φ.card + As.card + Ac.card by
      ring] at h

end TeleData

variable [Nonempty ι]

/-- **A branch of one round of the teleported measurement with prepared ancillas**: the Kraus
branches of the Shor preparations of the two ancilla pairs with verified cat states, the record
of the spare pair, the Bell record, the faults of the body of the teleportation, the branch of
the verified cat state, the faulty selected locations with their operators, and the readout of
the cat qubits. -/
structure TieRound {S : StabCode ι} {t : ℕ} (d : TeleData S lam κ t) (rd : ResetData S d.Ubar)
    (n : ℕ) where
  /-- The branch of the preparation of the encoded Bell pair. -/
  p₀ : VerAncBranch (bellState S) t
  /-- The branch of the preparation of the ancilla of the measured operator. -/
  p₁ : VerAncBranch (cliffordAncState S d.Ubar) t
  /-- The record of the spare pair. -/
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
  T : Finset (RSelLoc ι ⊕ CorrLoc ι)
  /-- The operators of the selection locations, by the values of the cat qubit. -/
  Λs : RSelLoc ι → ZMod 2 → ZMod 2 → Op4 ι
  /-- The operators of the correction locations, by the values of the cat qubit. -/
  Λc : CorrLoc ι → ZMod 2 → ZMod 2 → Op3 ι
  /-- A fault-free selection location carries its selected gate. -/
  hΛs : ∀ p, Sum.inl p ∉ T → MuxRound.IsCleanAt (rselGate rd.W p) (Λs p)
  /-- A faulty selection location carries operators of the location. -/
  hΛsT : ∀ p, Sum.inl p ∈ T → ∀ x y, Λs p x y ∈ rselLoc p
  /-- A fault-free correction location carries its selected gate. -/
  hΛc : ∀ p, Sum.inr p ∉ T → MuxRound.IsCleanAt (d.rcorr rd b mx mz p) (Λc p)
  /-- A faulty correction location carries operators of the location. -/
  hΛcT : ∀ p, Sum.inr p ∈ T → ∀ x y, Λc p x y ∈ corrLoc p
  /-- The readout of the cat qubits. -/
  m : RSelLoc ι ⊕ CorrLoc ι → ZMod 2

namespace TieRound

variable {S : StabCode ι} {t n : ℕ} {d : TeleData S lam κ t} {rd : ResetData S d.Ubar}

/-- The Kraus operator of the round, the cat qubits placed at the selected locations by `e`,
with `tv` rounds of verification of the cat state. -/
noncomputable def op (e : Fin (n + 1) ≃ RSelLoc ι ⊕ CorrLoc ι) (tv : ℕ) (b : TieRound d rd n) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  MuxRound.round₂ (teleBil b.mx b.mz b.Nb)
    ((selLin b.p₀.2.op b.p₁.2.op b.b).compMultilinearMap (rselML ι)) (prodML (CorrLoc ι) (Op3 ι))
    b.Λs b.Λc (QuditVerifiedCat.reindex e (b.cat.state tv)) b.m

/-- The reported value: the parity of the readout of the cat qubits. -/
def outcome (b : TieRound d rd n) : ZMod 2 := ∑ p, b.m p

/-- The faults of the round: those of the two ancilla preparations, of the body of the
teleportation, of the cat state, and the faulty selected locations. -/
noncomputable def faults (tv : ℕ) (b : TieRound d rd n) : ℕ :=
  b.p₀.faults + b.p₁.faults + b.Φ.card + b.cat.faults tv + b.T.card

/-- **A round of the teleported measurement with prepared ancillas is a round of the
measurement of the logical Clifford involution** (Lemma 13.5): whatever the code, with as many
faults as the branch has. -/
theorem isMeasRound (e : Fin (n + 1) ≃ RSelLoc ι ⊕ CorrLoc ι) (tv : ℕ) (b : TieRound d rd n) :
    d.dec.IsMeasRound d.UL (b.faults tv) b.outcome (b.op e tv) := by
  by_cases h : b.p₀.faults ≤ t ∧ b.p₁.faults ≤ t
  · have hΓ₀ := verShorPrep_op_mem_nearSpace (bellState_ne_zero S)
      (isStateHat_stateStab_bellState S) b.p₀.1 b.p₀.2 h.1
    have hΓ₁ := verShorPrep_op_mem_nearSpace
      (cliffordAncState_encodedGate_ne_zero d.F d.z
        (d.C : Matrix.unitaryGroup (lam → F2) ℂ).property)
      (isStateHat_stateStab_cliffordAncState (implementsAction_encodedGate d.F d.z d.C)
        (cliffordAncState_encodedGate_ne_zero d.F d.z
          (d.C : Matrix.unitaryGroup (lam → F2) ℂ).property)) b.p₁.1 b.p₁.2 h.2
    exact (d.isMuxFT_reset rd hΓ₀ hΓ₁ b.b b.mx b.mz b.hNb).round₂_isMeasRound b.m
      (QuditVerifiedCat.reindex_mem_filterSpace e (b.cat.mem_filterSpace tv)) b.hΛs b.hΛsT
      b.hΛc b.hΛcT
  · refine ⟨fun w hw => ?_, fun hs => ?_⟩ <;> simp only [faults] at * <;> omega

end TieRound

end Magic133Det
