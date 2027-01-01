/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Hilbert.CliffordTeleport
import FTQCLean.FT.ExRec.Hilbert.Steane.TInjection

/-!
# Gate teleportation of a `C_3` gate on any stabilizer code, as a Hilbert-space circuit

The non-Clifford part of Gottesman's Theorem 13.3: a gate `U ∈ C_3` (such as `T`) is performed on
the encoded qubits of a stabilizer code by Protocol 13.1, teleporting the data through the
ancilla `(I ⊗ Ū)|Φ̄⟩` and then performing the Clifford correction `U P U†` for the decoded Bell
outcome `P` with a fault-tolerant Clifford gadget (Theorem 13.2). The library has this only in
the Pauli-frame model in two parts (`PauliFrame.magicTeleport` and the exact logical identity
`HierarchyTeleportation.clifford_correction_of_mem_three`) and, in Hilbert space, only for the
Steane code with a transversal-gate correction (`FTQCLean.FT.ExRec.Hilbert.Steane.TInjection`). This
file builds the whole gadget as a circuit with locations for **every** stabilizer code and every
`U ∈ C_3`, and proves the Hilbert GPP and GCP under arbitrary CP faults.

## The model

* **Injection** (`magicCircuit`, first part): the teleportation circuit of
  `FTQCLean.FT.Gadget.Hilbert.CliffordTeleport` with the ancilla `(I ⊗ Ū)|Φ̄⟩`, `Ū = enc U enc†`,
  from its ideal preparation followed by a fault location on each qubit, and no correction (frame
  action `0`); record `(mx | mz)`.
* **Correction** (second part): the Clifford teleportation gadget for the logical Clifford
  `U P U†` (`magicCorr`), where `P` is the logical Pauli operator of the decoded Bell record
  `m + δ (syn M m)` (`recordPauli`); record `(mx' | mz')`. The choice of the correction gadget
  depends on the record of the injection (classical control); its locations do not.
* **Semantics.** A misdecoded record applies a wrong Clifford correction, after which the state is
  no longer a Pauli frame on `Ū χ`; the property proved is therefore the realization up to Pauli
  errors on the low-weight inputs (`TInjection.RealizesGatePauli`), which gives the Hilbert GPP
  and GCP (`TInjection.RealizesGatePauli.isGa`).

## Main statements

* `PauliFrame.ECCircuit.magicCircuit_realizesGatePauli`: on every input Pauli error `E` with
  `wt E + #Φ ≤ t`, a Pauli branch on the fault path `Φ` maps `E χ` to a multiple of `E' Ū χ` with
  `wt E' ≤ #Φ` (in fact at most the faults of the correction gadget): the injection teleports the
  data with the Bell record decoded to the right logical class, and the correction gadget undoes
  the logical Pauli up to its own faults.
* `PauliFrame.ECCircuit.magicCircuit_isFTGate` (**Protocol 13.1 for `C_3` gates in Hilbert space,
  every stabilizer code**): for every stabilizer code of distance at least `2 t + 1`, every frame
  of least weight and every logical `U ∈ C_3`, the Kraus operators of the noisy injection circuit
  with arbitrary CP maps on a fault path `Φ` satisfy GPP and GCP for `U` with `#Φ` faults.
* `PauliFrame.ECCircuit.magicCircuit_tGate_isFTGate`: the same for the logical `T` gate on any
  logical qubit.

## Left out

The magic ancilla `(I ⊗ Ū)|Φ̄⟩` comes from its ideal preparation followed by arbitrary faults on its
qubits, as for the Steane `T` gadget of `FTQCLean.FT.ExRec.Hilbert.Steane.TInjection`; its
fault-tolerant preparation by Lemma 13.5 (measurement of Clifford operators with cat states) or by
distillation is not built here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Protocol 13.1, Theorems 13.2 and 13.3 and their proofs, Definition 13.1, Definitions 10.10 and
10.11, Corollary 10.2.
-/

open Finset Matrix

namespace PauliFrame

namespace ECCircuit

open AncCircuit TInjection HierarchyTeleportation

/-! ### Logical Pauli operators of records and the Clifford corrections -/

section Corr

variable {ι lam κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι}

/-- The logical Pauli operator of the decoded Bell record `m + δ (syn M m)`, `m = (mx | mz)`, in
the logical frame `L` (its logical coordinates). -/
noncomputable def recordPauli (L : S.LogicalFrame lam) (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) (mx mz : ι → F2) : Pauli lam :=
  GenPauli.ofSymp (logCoords L (Symp.mk mx mz + δ (syn M (Symp.mk mx mz))))

/-- **The Clifford correction of gate teleportation** `U P U†` for a gate `U ∈ C_3` and the Bell
outcome `P` (Definition 13.1, Protocol 13.1). -/
noncomputable def magicCorr {U : Matrix.unitaryGroup (lam → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy lam 3) (P : Pauli lam) : Clifford lam :=
  ⟨teleportCorr U P, teleportCorr_mem_clifford hU P⟩

theorem coe_magicCorr {U : Matrix.unitaryGroup (lam → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy lam 3) (P : Pauli lam) :
    ((magicCorr hU P : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ) =
      (U : Matrix (lam → F2) (lam → F2) ℂ) * Pauli.toMatrix P *
        (U : Matrix (lam → F2) (lam → F2) ℂ)ᴴ :=
  coe_teleportCorr U P

omit [DecidableEq ι] in
/-- The logical operator of a normalizer element has the logical coordinates of its frame. -/
theorem toSymp_logicalHom_ofSymp (L : S.LogicalFrame lam) {v : Symp ι F2}
    (hN : (GenPauli.ofSymp v : Pauli ι) ∈ S.normalizer) :
    (L.logicalHom ⟨GenPauli.ofSymp v, hN⟩).toSymp = logCoords L v := by
  have hmem : v + (L.toHom (L.logicalHom ⟨GenPauli.ofSymp v, hN⟩)).toSymp ∈ S.hat := by
    have := StabCode.toSymp_mem_hat (L.toHom_logicalHom_inv_mul_mem ⟨GenPauli.ofSymp v, hN⟩)
    rwa [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp, f2_neg,
      add_comm] at this
  have h0 := logCoords_eq_zero L hmem
  rw [map_add, toSymp_toHom, logCoords_logLift] at h0
  rw [← neg_eq_of_add_eq_zero_left h0, f2_neg]

omit [Fintype ι] [DecidableEq ι] in
/-- The square of a Pauli matrix is a multiple of the identity. -/
theorem exists_toMatrix_mul_self (P : Pauli lam) :
    ∃ c : ℂ, Pauli.toMatrix P * Pauli.toMatrix P = c • 1 := by
  have h : (P * P).toSymp = (1 : Pauli lam).toSymp := by
    rw [GenPauli.toSymp_mul, ZModModule.add_self, GenPauli.toSymp_one]
  obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq h
  refine ⟨Complex.I ^ a.val, ?_⟩
  rw [← map_mul, ha, mul_one, Pauli.toMatrix_scalar]

/-- The encoded gate of any logical operator maps every state into the code space. -/
theorem encodedGate_mulVec_mem {κ : Type*} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (C : Matrix (lam → F2) (lam → F2) ℂ) (χ : (ι → F2) → ℂ) :
    encodedGate F z C *ᵥ χ ∈ S.codeSpace := by
  rw [encodedGate, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact F.encoderMatrix_mulVec_mem_codeSpace z _

end Corr

/-! ### The injection circuit -/

section Circuit

variable {ι lam κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι}

/-- **The `C_3` gate-teleportation circuit** (Gottesman, Protocol 13.1 at the encoded level and
the proof of Theorem 13.3) for the logical gate `U ∈ C_3` of the frame `F`. First the data is
teleported through the ancilla `(I ⊗ Ū)|Φ̄⟩`, `Ū = enc U enc†` (ideal preparation followed by a
fault location on each qubit), with Knill's transversal Bell measurement (record `(mx | mz)`) and
no correction; then the Clifford gadget by teleportation of Theorem 13.2 performs the correction
`U P U†` for the logical Pauli operator `P` of the decoded record (record `(mx' | mz')`). The
value is the Kraus operator of the noisy gadget for the two records. -/
noncomputable def magicCircuit (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    {U : Matrix.unitaryGroup (lam → F2) ℂ} (hU : U ∈ Clifford.hierarchy lam 3)
    (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2) (mx mz mx' mz' : ι → F2) :
    LocGadget (Fin 3 × ι) (KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι))
      (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget
    (teleCircuit M δ 0 (idealPrep (cliffordAncState S
      (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ)))) mx mz)
    (teleCircuit M δ (cliffordAction F.toLogicalFrame
        (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz)))
      (idealPrep (cliffordAncState S (encodedGate F z
        ((magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz) :
          Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)))) mx' mz')

/-- The Pauli branch of a circuit followed by another is the product of their Pauli branches. -/
theorem thenGadget_pauliBranch {Q L₁ L₂ : Type*} [Fintype Q] [DecidableEq Q]
    (A : LocGadget Q L₁ (Matrix (ι → F2) (ι → F2) ℂ))
    (B : LocGadget Q L₂ (Matrix (ι → F2) (ι → F2) ℂ)) (Pf : L₁ ⊕ L₂ → Pauli Q) :
    (thenGadget A B).pauliBranch Pf =
      B.pauliBranch (fun l => Pf (Sum.inr l)) * A.pauliBranch (fun l => Pf (Sum.inl l)) :=
  rfl

/-- **The Pauli branches of the `C_3` gate-teleportation circuit realize `Ū` up to Pauli errors
on the low-weight inputs.** Let the generators `M` span the stabilizer space of a code of distance
at least `2 t + 1` and `δ` be a syndrome decoder. For every Pauli branch of the circuit on a fault
path `Φ` and every input Pauli error `E` with `wt E + #Φ ≤ t`, there are a Pauli error `E'` of
weight at most `#Φ` and a scalar `c` such that the branch maps `E χ` to `c E' Ū χ` for every
codeword `χ`: the decoded Bell record has the logical class of the teleported Pauli operator, so
the Clifford correction undoes it, and only the faults of the correction gadget and of the second
ancilla block remain. -/
theorem magicCircuit_realizesGatePauli {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {U : Matrix.unitaryGroup (lam → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy lam 3) (mx mz mx' mz' : ι → F2)
    {Φ : Finset (KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι))}
    {Pf : KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι) → Pauli (Fin 3 × ι)}
    (hPf : (magicCircuit F z hU M δ mx mz mx' mz').IsPauliFault Φ Pf) :
    RealizesGatePauli S (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ)) t Φ.card
      ((magicCircuit F z hU M δ mx mz mx' mz').pauliBranch Pf) := by
  have hV := StabCode.distGE_iff_frame.1 hd
  have hMm := generators_mem hM
  have h1 : (teleCircuit M δ 0 (idealPrep (cliffordAncState S
      (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ)))) mx mz).IsPauliFault Φ.toLeft
        fun l => Pf (Sum.inl l) :=
    ⟨fun l hl => hPf.1 (Sum.inl l) (Finset.mem_toLeft.1 hl),
      fun l hl => hPf.2 (Sum.inl l) fun h' => hl (Finset.mem_toLeft.2 h')⟩
  have h2 : (teleCircuit M δ (cliffordAction F.toLogicalFrame
      (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz)))
      (idealPrep (cliffordAncState S (encodedGate F z
        ((magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz) :
          Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)))) mx'
            mz').IsPauliFault Φ.toRight fun l => Pf (Sum.inr l) :=
    ⟨fun l hl => hPf.1 (Sum.inr l) (Finset.mem_toRight.1 hl),
      fun l hl => hPf.2 (Sum.inr l) fun h' => hl (Finset.mem_toRight.2 h')⟩
  have hcard : Φ.toLeft.card + Φ.toRight.card = Φ.card := Finset.card_toLeft_add_card_toRight
  obtain ⟨φb, G, Mx, Mz, Cf, cb, hcount, hG, hMx, hMz, hCf, hbranch⟩ :=
    teleCircuit_branch S M δ 0 (Gb := TwoPrepGadget.idealWithError ι)
      (fun _ _ h => idealPrep_realizesTwoPrep _ h) mx mz h1
  have hcorr := teleCircuit_realizesGate S M δ (implementsAction_encodedGate F z
      (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz)))
    (isFrameAction_cliffordAction _ _) hMm (hδ.zero_mem hM hV)
    (Gb := TwoPrepGadget.idealWithError ι) (fun _ _ h => idealPrep_realizesTwoPrep _ h) mx' mz'
    h2
  intro E hE
  -- the weights of the injection branch
  have hc := hcount 0
  change Symp.weight φb.1 + Symp.weight φb.2 +
      BellFaults.count ⟨blkSymp 0 G, blkSymp 1 G, fun i => Mz.x (1, i), fun i => Mx.z (0, i)⟩ +
      Symp.weight (blkSymp 2 Cf) ≤ Φ.toLeft.card at hc
  have hgw := weight_bellFaults_le
    (⟨blkSymp 0 G, blkSymp 1 G, fun i => Mz.x (1, i), fun i => Mx.z (0, i)⟩ : BellFaults ι)
  set T := knillTotal G Mx Mz Cf (teleCorr M δ 0 mx mz) E
    ((TwoPrepGadget.idealWithError ι).out φb).1 ((TwoPrepGadget.idealWithError ι).out φb).2
    with hTdef
  have hT2 : blkSymp 2 T = blkSymp 2 Cf + φb.2 := by
    rw [hTdef, blkSymp_two_teleTotal M δ 0 G Mx Mz Cf E _ _ mx mz hG hMx hMz,
      AddMonoidHom.zero_apply, add_zero]
    rfl
  have hT2w : Symp.weight (blkSymp 2 T) ≤ Φ.toLeft.card := by
    rw [hT2]
    have := Symp.weight_add_le (blkSymp 2 Cf) φb.2
    omega
  set g : Symp ι F2 := Symp.mk (Symp.x (blkSymp 1 G) + fun i => Mz.x (1, i))
    (Symp.z (blkSymp 0 G) + fun i => Mx.z (0, i)) with hg
  have hx : knillRecord mx mz T = Symp.mk mx mz + (E.toSymp + φb.1 + g) :=
    knillRecord_teleTotal M δ 0 G Mx Mz Cf E _ _ mx mz hMx hMz hCf
  have hbr := hbranch E
  by_cases hρ : knillRecord mx mz T ∈ Symp.dual S.hat
  · -- the decoded record has the logical class of the teleported Pauli operator
    have hwx : Symp.weight (E.toSymp + φb.1 + g) ≤ t := by
      have e1 := Symp.weight_add_le (E.toSymp + φb.1) g
      have e2 := Symp.weight_add_le E.toSymp φb.1
      change E.weight + Φ.card ≤ t at hE
      change Symp.weight E.toSymp + Φ.card ≤ t at hE
      omega
    have hsyn : syn M (Symp.mk mx mz) = syn M (E.toSymp + φb.1 + g) := by
      have : Symp.mk mx mz = knillRecord mx mz T + (E.toSymp + φb.1 + g) := by
        rw [hx]
        f2_abel
      rw [this, syn_add, syn_eq_zero_of_mem_dual hMm hρ, zero_add]
    have hdec : Symp.mk mx mz + δ (syn M (Symp.mk mx mz)) + knillRecord mx mz T ∈ S.hat := by
      have := hδ.add_mem hM hV hwx
      rw [hsyn, hx]
      convert this using 1
      f2_abel
    have hlog : logCoords F.toLogicalFrame (Symp.mk mx mz + δ (syn M (Symp.mk mx mz))) =
        logCoords F.toLogicalFrame (knillRecord mx mz T) := by
      have h0 := logCoords_eq_zero F.toLogicalFrame hdec
      rw [map_add] at h0
      rw [← neg_eq_of_add_eq_zero_left h0, f2_neg]
    have hN : (GenPauli.ofSymp (knillRecord mx mz T) : Pauli ι) ∈ S.normalizer := by
      rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
      exact hρ
    set ℓ := F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp (knillRecord mx mz T), hN⟩ with hℓ
    have hPm : recordPauli F.toLogicalFrame M δ mx mz = GenPauli.ofSymp ℓ.toSymp := by
      rw [recordPauli, hlog, hℓ, toSymp_logicalHom_ofSymp]
    obtain ⟨cℓ, hcℓ⟩ := toMatrix_eq_smul_ofSymp ℓ
    obtain ⟨cP, hcP⟩ := exists_toMatrix_mul_self (GenPauli.ofSymp ℓ.toSymp : Pauli lam)
    -- the correction gadget on the output of the injection
    obtain ⟨φ₂, hφ₂, c₂, hc₂⟩ := hcorr (GenPauli.ofSymp (blkSymp 2 T))
    -- the output of the correction decodes to the trivial frame
    have hdec₂ := cliffordTeleport_decodes S.hat_le_dual hM hV hδ
      (isFrameAction_cliffordAction F.toLogicalFrame
        (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz)))
      (TwoPrepGadget.idealWithError_isPPP _ t)
      (TwoPrepGadget.idealWithError_isPCP_of_zero_mem _ t) φ₂ (Symp.dual S.hat).zero_mem
      (decodes_of_weight_le (e := (GenPauli.ofSymp (blkSymp 2 T) : Pauli ι).toSymp) le_rfl)
      (by
        rw [GenPauli.toSymp_ofSymp]
        omega)
    rw [map_zero, ← GenPauli.toSymp_ofSymp (φ := F2.toPhase)
      ((cliffordTeleport S.hat M δ (cliffordAction F.toLogicalFrame
        (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz))) _).out
          (GenPauli.ofSymp (blkSymp 2 T) : Pauli ι).toSymp φ₂)] at hdec₂
    obtain ⟨E', c', hE', hPE'⟩ := exists_toMatrix_mulVec_eq_of_decodes hdec₂
    have hwE' : E'.weight ≤ Φ.toRight.card := by
      refine hE'.trans (le_trans ?_ hφ₂)
      change Symp.weight φ₂.bell.1 + Symp.weight φ₂.bell.2 + Symp.weight φ₂.corr ≤
        Symp.weight φ₂.bell.1 + Symp.weight φ₂.bell.2 + φ₂.meas.count + Symp.weight φ₂.corr
      omega
    refine ⟨E', by omega, cb * knillAmp mx mz T * c₂ * cℓ * cP * c', fun χ hχ => ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, χ = F.encoderMatrix z *ᵥ y :=
      ⟨(F.encoderMatrix z)ᴴ *ᵥ χ, by
        rw [Matrix.mulVec_mulVec]
        exact (F.toLogicalFrame.encoderMatrix_mul_conjTranspose_mulVec z hχ).symm⟩
    have hEE : (F.encoderMatrix z)ᴴ * F.encoderMatrix z = 1 :=
      F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z
    have hUU : (U : Matrix (lam → F2) (lam → F2) ℂ)ᴴ * (U : Matrix (lam → F2) (lam → F2) ℂ) =
        1 := Matrix.mem_unitaryGroup_iff'.1 U.property
    -- the injection leaves `U ℓ y` encoded, with the Pauli frame of the output block
    have key1 : encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ) *
        Pauli.toMatrix (GenPauli.ofSymp (knillRecord mx mz T)) * F.encoderMatrix z =
        F.encoderMatrix z * (U : Matrix (lam → F2) (lam → F2) ℂ) * Pauli.toMatrix ℓ := by
      rw [Matrix.mul_assoc, F.toLogicalFrame.toMatrix_mul_encoderMatrix z ⟨_, hN⟩, encodedGate,
        Matrix.mul_assoc (F.encoderMatrix z * _), ← Matrix.mul_assoc (F.encoderMatrix z)ᴴ, hEE,
        Matrix.one_mul]
    have hinj : encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
        (S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (knillRecord mx mz T)) *ᵥ
          (F.encoderMatrix z *ᵥ y))) =
        F.encoderMatrix z *ᵥ ((U : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
          (Pauli.toMatrix ℓ *ᵥ y)) := by
      rw [projector_mulVec_toMatrix_of_mem S hχ hρ]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [key1]
    have hmem : F.encoderMatrix z *ᵥ ((U : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
        (Pauli.toMatrix ℓ *ᵥ y)) ∈ S.codeSpace := F.encoderMatrix_mulVec_mem_codeSpace z _
    -- the correction undoes the logical Pauli operator
    have key2 : encodedGate F z ((magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz) :
        Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ) *
        F.encoderMatrix z * (U : Matrix (lam → F2) (lam → F2) ℂ) * Pauli.toMatrix ℓ =
        (cℓ * cP) • (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ) *
          F.encoderMatrix z) := by
      rw [encodedGate_mul_encoderMatrix, encodedGate_mul_encoderMatrix, coe_magicCorr, hPm, hcℓ]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix (lam → F2) (lam → F2) ℂ)ᴴ, hUU, Matrix.one_mul, hcP,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have hcorrect : encodedGate F z ((magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz) :
        Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
        (F.encoderMatrix z *ᵥ ((U : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
          (Pauli.toMatrix ℓ *ᵥ y))) =
        (cℓ * cP) • (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
          (F.encoderMatrix z *ᵥ y)) := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [key2, Matrix.smul_mulVec]
    rw [magicCircuit, thenGadget_pauliBranch, ← Matrix.mulVec_mulVec, hbr, hinj,
      Matrix.mulVec_smul, hc₂ _ hmem, hcorrect, frameState, Matrix.mulVec_smul,
      hPE' _ (encodedGate_mulVec_mem F z _ _), smul_smul, smul_smul, smul_smul]
    exact congrArg (· • _) (by ring)
  · refine ⟨1, by simp, 0, fun χ hχ => ?_⟩
    rw [magicCircuit, thenGadget_pauliBranch, ← Matrix.mulVec_mulVec, hbr,
      projector_mulVec_toMatrix_of_notMem S hχ hρ, Matrix.mulVec_zero, Matrix.mulVec_zero,
      smul_zero, Matrix.mulVec_zero, zero_smul]

end Circuit

/-! ### Protocol 13.1 for `C_3` gates in Hilbert space -/

section Hilbert

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- **Gate teleportation of a `C_3` gate in Hilbert space, every stabilizer code** (Gottesman,
Protocol 13.1 and the proof of Theorem 13.3, with the Clifford corrections by the gadget of
Theorem 13.2). For every stabilizer code of distance at least `2 t + 1`, every frame of least
weight and every logical gate `U ∈ C_3`, the circuit `magicCircuit` with the minimum-weight
decoder (the ancilla `(I ⊗ Ū)|Φ̄⟩` from its ideal preparation followed by a fault location on each
qubit, the transversal Bell measurement, and the Clifford gadget by teleportation for `U P U†`)
is a fault-tolerant gate gadget for `U` in the sense of the general definitions: for all records,
every fault path `Φ` and every choice of Kraus operators of arbitrary CP maps at the locations of
`Φ`, its Kraus operator satisfies GPP and GCP with `#Φ` faults. -/
theorem magicCircuit_isFTGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {U : Matrix.unitaryGroup (lam → F2) ℂ} (hU : U ∈ Clifford.hierarchy lam 3)
    (mx mz mx' mz' : ι → F2) {Φ : Finset (KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι))}
    {A : KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (magicCircuit F z hU (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) mx mz mx' mz').IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTGate (U : Matrix (lam → F2) (lam → F2) ℂ)
      ((magicCircuit F z hU (Subtype.val : S.hat → Symp ι F2)
        (minWeightSympDecoder Subtype.val) mx mz mx' mz').krausOp K a) Φ.card :=
  (Gadget.isGa_iff_isFTGate F z hMin hd).mp
    (isGa_of_realizesGatePauli _ F z hMin hd (encodedGate_mul_encoderMatrix F z _)
      (fun _ hP => magicCircuit_realizesGatePauli (span_range_subtype_val S.hat) hd
        (isSympDecoder_minWeightSympDecoder _ t) F z hU mx mz mx' mz' hP) (hK a))

/-- **The logical `T` gate on every stabilizer code in Hilbert space** (Theorem 13.3, the
non-Clifford gate): the `C_3` gate-teleportation circuit for `T` on any logical qubit `j` is a
fault-tolerant gate gadget under arbitrary CP faults. -/
theorem magicCircuit_tGate_isFTGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (j : lam)
    (mx mz mx' mz' : ι → F2) {Φ : Finset (KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι))}
    {A : KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (magicCircuit F z (Clifford.tGate_mem_hierarchy_three j)
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz mx'
        mz').IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j)
      ((magicCircuit F z (Clifford.tGate_mem_hierarchy_three j)
        (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz mx'
          mz').krausOp K a) Φ.card :=
  magicCircuit_isFTGate S hd F z hMin (Clifford.tGate_mem_hierarchy_three j) mx mz mx' mz' hK a

end Hilbert

end ECCircuit

end PauliFrame
