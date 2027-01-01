/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CliffordMeasurement.VerShorState
import FTQCLean.FT.Gadget.PreparedAncillaProtocol
import FTQCLean.FT.Gadget.StabilizerCode.CSSMagicTGadget

/-!
# Gadgets of a stabilizer code with ancillas prepared from verified cat states

The gadgets of `FTQCLean.FT.Gadget.PreparedAncillaGadgets` and `PreparedProtocol` with every Shor
preparation replaced by the Shor preparation with verified cat states (`verShorPrep`), and the
measurement gadgets of Lemma 13.5 with verified cat states and Knill error correction through a
prepared Bell pair. No ancilla of these gadgets is an ideal state: every ancilla is the output of a
branch of a preparation circuit with arbitrary faults at its locations.

## Main definitions

* `PauliFrame.Ancilla.verTele`, `verCliff`, `verKnill`, `verMagic`: the teleportation gadgets.
* `StabProtocol.Multi.VerPrepared.VerZeroBranch`, `VerCliffBranch`, `VerKnillBranch`,
  `VerCXBranch`, `VerMeas1Branch`, `VerMeasBranch`: their Kraus branches, with their faults.

## Main statements

* `verTele_hilbert_isGa`, `verTele_hilbert_isFTECH`, `verMagic_hilbert_isGa`: Theorem 13.2,
  Knill error correction and Protocol 13.1 with these ancillas.
* `VerZeroBranch.isFTPrep`, `VerCliffBranch.isFTGate`, `VerKnillBranch.isFTEC`,
  `VerCXBranch.isFTBlockGate`, `VerMeas1Branch.isFTMeas`, `VerMeasBranch.isFTMeas`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.1.3, Theorems 13.1 and 13.2, Lemma 13.5, Protocol 13.1, Figure 13.5.
-/

open Finset Matrix

namespace PauliFrame.Ancilla

open QCode PauliFrame.ECCircuit PauliFrame.AncCircuit

section Gadget

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {κ' lam κ : Type}
  [Fintype lam] [DecidableEq lam]

/-- **The teleportation gadget with an ancilla prepared from verified cat states** (Theorems 13.1
and 13.2, Section 12.1.3): the two-block state `ζ` is prepared on the blocks `1` and `2` by the
Shor preparation with verified cat states for the branch data `r`, then the body of the
teleportation circuit is applied with the Bell record `(mx | mz)`. -/
noncomputable def verTele (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (ζ : (Fin 2 × ι → F2) → ℂ) (t : ℕ)
    (r : VerShorRec (Fin 2 × ι)) (mx mz : ι → F2) :
    LocGadget (PrepReg ι) (VecShorLoc (stateStab ζ) t ⊕ BodyLoc ι) (Matrix (ι → F2) (ι → F2) ℂ) :=
  ancGadget (verShorPrep ζ t r) ancEmb (teleBody M δ w mx mz) Sum.inl
    (contract (knillEquiv ι) mz mx)

/-- **The teleported logical Clifford gate `C` with an ancilla from verified cat states**. -/
noncomputable abbrev verCliff {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (C : Clifford lam) (t : ℕ) (r : VerShorRec (Fin 2 × ι))
    (mx mz : ι → F2) :=
  verTele (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (cliffordAction F.toLogicalFrame C) (cliffordAncState S (encodedGate F z
      ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ))) t r mx mz

/-- **Knill error correction with a Bell pair prepared from verified cat states.** -/
noncomputable abbrev verKnill (S : StabCode ι) (t : ℕ) (r : VerShorRec (Fin 2 × ι))
    (mx mz : ι → F2) :=
  verTele (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (AddMonoidHom.id _) (bellState S) t r mx mz

/-- **Protocol 13.1 with a given magic ancilla `Γ` and a correction ancilla prepared from
verified cat states**: the data is teleported through `Γ` (record `(mx | mz)`), then the Clifford
correction of the decoded record is teleported through its ancilla (record `(mx' | mz')`). -/
noncomputable def verMagic {S : StabCode ι} [Fintype κ] [DecidableEq κ] (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {U : Matrix.unitaryGroup (lam → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy lam 3) (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (Γ : (Fin 2 × ι → F2) → ℂ) (t : ℕ) (r : VerShorRec (Fin 2 × ι))
    (mx mz mx' mz' : ι → F2) :
    LocGadget (PrepReg ι)
      (BodyLoc ι ⊕ (VecShorLoc (stateStab (corrAnc F z hU M δ mx mz)) t ⊕ BodyLoc ι))
      (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (vecGadget Γ (teleBody M δ 0 mx mz) Sum.inl (contract (knillEquiv ι) mz mx))
    (verTele M δ (cliffordAction F.toLogicalFrame
      (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz))) (corrAnc F z hU M δ mx mz)
      t r mx' mz')

variable [Fintype κ] [DecidableEq κ]

/-- **Theorem 13.2 with an ancilla prepared from verified cat states, in Hilbert space.** With the
hypotheses of `shorTele_hilbert_isGa`, every Kraus operator of the gadget with arbitrary CP faults
on a fault path `Φ` of preparation and teleportation locations satisfies GPP and GCP for `U_L`
with `#Φ` plus the faults of the cat verifications. -/
theorem verTele_hilbert_isGa {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat) (hd : S.DistGE (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    (hΓ : cliffordAncState S Ubar ≠ 0) (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (r : VerShorRec (Fin 2 × ι)) (mx mz : ι → F2)
    {Φ : Finset (VecShorLoc (stateStab (cliffordAncState S Ubar)) t ⊕ BodyLoc ι)}
    {A : VecShorLoc (stateStab (cliffordAncState S Ubar)) t ⊕ BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (verTele M δ w (cliffordAncState S Ubar) t r mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsGa F z t U_L ((verTele M δ w (cliffordAncState S Ubar) t r mx mz).krausOp K a)
      (Φ.card + r.catFaults (stateStab (cliffordAncState S Ubar)) t) := by
  unfold verTele at hK ⊢
  set c := r.catFaults (stateStab (cliffordAncState S Ubar)) t
  refine Gadget.mem_gaSpace.1 (ancGadget_krausOp_mem ancEmb_injective Sum.inl_injective
    (N := fun s => if s + c ≤ t then nearSpace (cliffordAncState S Ubar) (s + c) else ⊤)
    (V := fun s => Gadget.gaSpace F z t U_L (s + c)) (fun Ψ Pf hPf => ?_)
    (fun s Γ hΓ' Ψ Pf hPf => ?_) hK a)
  · split_ifs with h
    · exact verShorPrep_pauliBranch_mem_nearSpace hΓ
        (isStateHat_stateStab_cliffordAncState hU hΓ) t r hPf h
    · exact Submodule.mem_top
  · by_cases hs : s + c ≤ t
    · simp only [hs, ↓reduceIte] at hΓ'
      rw [add_right_comm]
      refine teleBody_branch_mem hΓ' (fun _ _ h _ hx => Gadget.mem_gaSpace.2
        (isGa_mono' (Gadget.mem_gaSpace.1 hx) h)) (fun Ψ' Pf' hPf' => ?_) hPf
      exact Gadget.mem_gaSpace.2 (teleCircuit_hilbert_isGa hM hd hδ hU hw
        (TwoPrepGadget.idealWithError_isPPP _ t)
        (TwoPrepGadget.idealWithError_isPCP_of_zero_mem _ t)
        (fun _ _ hPf => idealPrep_realizesTwoPrep _ hPf) F z hMin hUL mx mz
        (K := fun l (_ : Unit) => Pauli.toMatrix (Pf' l)) (fun _ => hPf'.isFaultFamily)
        fun _ => ())
    · exact Gadget.mem_gaSpace.2 ⟨fun r hr => absurd hr (by omega),
        fun r hr => absurd hr (by omega)⟩

/-- **Knill error correction with a Bell pair prepared from verified cat states, in Hilbert
space**: ECRP and ECCP with `#Φ` plus the faults of the cat verifications. -/
theorem verTele_hilbert_isFTECH {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (r : VerShorRec (Fin 2 × ι))
    (mx mz : ι → F2) {Φ : Finset (VecShorLoc (stateStab (bellState S)) t ⊕ BodyLoc ι)}
    {A : VecShorLoc (stateStab (bellState S)) t ⊕ BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (verTele M δ (AddMonoidHom.id _) (bellState S) t r mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((verTele M δ (AddMonoidHom.id _) (bellState S) t r mx mz).krausOp K a)
      (Φ.card + r.catFaults (stateStab (bellState S)) t) := by
  unfold verTele at hK ⊢
  set c := r.catFaults (stateStab (bellState S)) t
  refine Gadget.mem_ftecSpace.1 (ancGadget_krausOp_mem ancEmb_injective Sum.inl_injective
    (N := fun s => if s + c ≤ t then nearSpace (bellState S) (s + c) else ⊤)
    (V := fun s => Gadget.ftecSpace F z t (s + c)) (fun Ψ Pf hPf => ?_)
    (fun s Γ hΓ' Ψ Pf hPf => ?_) hK a)
  · split_ifs with h
    · exact verShorPrep_pauliBranch_mem_nearSpace (bellState_ne_zero S)
        (isStateHat_stateStab_bellState S) t r hPf h
    · exact Submodule.mem_top
  · by_cases hs : s + c ≤ t
    · simp only [hs, ↓reduceIte] at hΓ'
      rw [add_right_comm]
      refine teleBody_branch_mem hΓ' (fun _ _ h _ hx => Gadget.mem_ftecSpace.2
        (isFTECH_mono' (Gadget.mem_ftecSpace.1 hx) h)) (fun Ψ' Pf' hPf' => ?_) hPf
      exact Gadget.mem_ftecSpace.2 (knillCircuit_hilbert_isFTECH hM hd hδ
        (TwoPrepGadget.idealWithError_isPPP _ t) (TwoPrepGadget.idealWithError_isPCP _ t)
        (fun _ _ hPf => idealPrep_realizesTwoPrep _ hPf) F z hMin mx mz
        (K := fun l (_ : Unit) => Pauli.toMatrix (Pf' l)) (fun _ => hPf'.isFaultFamily)
        fun _ => ())
    · exact Gadget.mem_ftecSpace.2 ⟨fun h => absurd h (by omega),
        fun r hr => absurd hr (by omega)⟩

/-- **Protocol 13.1 with a magic ancilla within `s` Pauli errors of `(I ⊗ Ū)|Φ̄⟩` and a correction
ancilla prepared from verified cat states**: GPP and GCP for `U` with `s + #Φ` plus the faults of
the cat verifications of the correction ancilla. -/
theorem verMagic_hilbert_isGa (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {U : Matrix.unitaryGroup (lam → F2) ℂ} (hU : U ∈ Clifford.hierarchy lam 3)
    {Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ}
    (hΓ : Γ ∈ nearSpace (cliffordAncState S
      (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ))) s)
    (r : VerShorRec (Fin 2 × ι)) (mx mz mx' mz' : ι → F2)
    {Φ : Finset (BodyLoc ι ⊕ (VecShorLoc (stateStab (corrAnc F z hU
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz)) t ⊕
        BodyLoc ι))}
    {A : BodyLoc ι ⊕ (VecShorLoc (stateStab (corrAnc F z hU
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz)) t ⊕
        BodyLoc ι) → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (verMagic F z hU (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) Γ t r mx mz mx' mz').IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsGa F z t (U : Matrix (lam → F2) (lam → F2) ℂ)
      ((verMagic F z hU (Subtype.val : S.hat → Symp ι F2)
        (minWeightSympDecoder Subtype.val) Γ t r mx mz mx' mz').krausOp K a)
      (s + Φ.card + r.catFaults (stateStab (corrAnc F z hU (Subtype.val : S.hat → Symp ι F2)
        (minWeightSympDecoder Subtype.val) mx mz)) t) := by
  set c := r.catFaults (stateStab (corrAnc F z hU (Subtype.val : S.hat → Symp ι F2)
    (minWeightSympDecoder Subtype.val) mx mz)) t
  refine Gadget.mem_gaSpace.1 ((verMagic F z hU (Subtype.val : S.hat → Symp ι F2)
    (minWeightSympDecoder Subtype.val) Γ t r mx mz mx' mz').krausOp_mem_of_forall_pauli
      (fun Pf hPf => ?_) hK a)
  by_cases hc : s + Φ.card + c ≤ t
  swap
  · exact Gadget.mem_gaSpace.2 ⟨fun r hr => absurd hr (by omega),
      fun r hr => absurd hr (by omega)⟩
  have hL : (vecGadget Γ (teleBody (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) 0 mx mz) Sum.inl
        (contract (knillEquiv ι) mz mx)).IsPauliFault Φ.toLeft fun l => Pf (Sum.inl l) :=
    ⟨fun l hl => hPf.1 (Sum.inl l) (Finset.mem_toLeft.1 hl),
      fun l hl => hPf.2 (Sum.inl l) fun h' => hl (Finset.mem_toLeft.2 h')⟩
  have hR : (verTele (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      (cliffordAction F.toLogicalFrame (magicCorr hU (recordPauli F.toLogicalFrame
        (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz)))
      (corrAnc F z hU (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
        mx mz) t r mx' mz').IsPauliFault Φ.toRight fun l => Pf (Sum.inr l) :=
    ⟨fun l hl => hPf.1 (Sum.inr l) (Finset.mem_toRight.1 hl),
      fun l hl => hPf.2 (Sum.inr l) fun h' => hl (Finset.mem_toRight.2 h')⟩
  obtain ⟨h1, e1⟩ := vecGadget_pauliBranch_eq Sum.inl_injective hL
  obtain ⟨h3, h2, e2⟩ := ancGadget_pauliBranch_eq ancEmb_injective Sum.inl_injective hR
  have hcard := Finset.card_toLeft_add_card_toRight (u := Φ)
  have hcard' := Finset.card_toLeft_add_card_toRight (u := Φ.toRight)
  have hne := cliffordAncState_encodedGate_ne_zero F z (magicCorr hU (recordPauli
    F.toLogicalFrame (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz) :
      Matrix.unitaryGroup (lam → F2) ℂ).property
  have hΓ' := verShorPrep_pauliBranch_mem_nearSpace (ζ := corrAnc F z hU
    (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz) hne
    (isStateHat_stateStab_cliffordAncState (implementsAction_encodedGate F z _) hne) t r h3
    (by omega)
  obtain ⟨hq1, f1⟩ := teleVec_pauliBranch_of_body (Γ := Γ) h1
  obtain ⟨hq2, f2⟩ := teleVec_pauliBranch_of_body
    (Γ := (verShorPrep _ t r).pauliBranch fun l => pullP ancEmb (Pf (Sum.inr (Sum.inl l)))) h2
  have hQ := thenGadget_isPauliFault_disjSum hq1 hq2
  have hG := magicVec_hilbert_isGa S hd F z hMin hU mx mz mx' mz' hΓ hΓ' (A := fun _ => Unit)
    (K := fun l _ => Pauli.toMatrix (Sum.elim _ _ l)) (fun _ => hQ.isFaultFamily) fun _ => ()
  rw [LocGadget.krausOp, magicVec, ← LocGadget.pauliBranch, thenGadget_pauliBranch] at hG
  simp only [Sum.elim_inl, Sum.elim_inr] at hG
  rw [f1, f2] at hG
  rw [verMagic, thenGadget_pauliBranch, e1, verTele, e2]
  refine Gadget.mem_gaSpace.2 (isGa_mono' hG ?_)
  rw [Finset.card_disjSum]
  omega

/-- **Theorem 13.2 with an ancilla prepared from verified cat states** (Definitions 10.10 and
10.11): the teleported Clifford gate `C` satisfies GPP and GCP for `C` with `#Φ` plus the faults
of the cat verifications. -/
theorem verTele_clifford_isFTGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (C : Clifford lam) (r : VerShorRec (Fin 2 × ι)) (mx mz : ι → F2) {Φ : Finset _}
    {A : _ → Type*} {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (verCliff F z C t r mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTGate
      ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)
      ((verCliff F z C t r mx mz).krausOp K a)
      (Φ.card + r.catFaults (stateStab (cliffordAncState S (encodedGate F z
        ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)))) t) :=
  (Gadget.isGa_iff_isFTGate F z hMin hd).mp
    (verTele_hilbert_isGa (span_range_subtype_val S.hat) hd
      (isSympDecoder_minWeightSympDecoder _ t) (implementsAction_encodedGate F z C)
      (isFrameAction_cliffordAction _ C)
      (cliffordAncState_encodedGate_ne_zero F z (C : Matrix.unitaryGroup (lam → F2) ℂ).property)
      F z hMin (encodedGate_mul_encoderMatrix F z _) r mx mz hK a)

/-- **Knill error correction with a Bell pair prepared from verified cat states**
(Definitions 10.17 and 10.18). -/
theorem verKnill_isFTEC (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (r : VerShorRec (Fin 2 × ι)) (mx mz : ι → F2) {Φ : Finset _} {A : _ → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (verKnill S t r mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTEC ((verKnill S t r mx mz).krausOp K a)
      (Φ.card + r.catFaults (stateStab (bellState S)) t) :=
  (Gadget.isFTECH_iff_isFTEC F z hMin hd).mp
    (verTele_hilbert_isFTECH (span_range_subtype_val S.hat) hd
      (isSympDecoder_minWeightSympDecoder _ t) F z hMin r mx mz hK a)

/-- **Theorem 13.2 across `m` blocks with an ancilla prepared from verified cat states**
(Figure 13.5, eqs. (10.12) and (10.14)), relative to the ideal decoder of `F₀` on every block. -/
theorem verTele_blocks_isFTBlockGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (m : ℕ) [NeZero m] [Finite κ'] (F₀ : S.Frame lam κ) (z₀ : F₀.toLogicalFrame.ZeroState)
    (hMin₀ : F₀.IsMinWeight) (F : (S.blockPower (Fin m)).Frame (Fin m × lam) κ')
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hF : F.toLogicalFrame = F₀.toLogicalFrame.blockPower (Fin m))
    (C : Clifford (Fin m × lam)) (r : VerShorRec (Fin 2 × (Fin m × ι)))
    (mx mz : Fin m × ι → F2) {Φ : Finset _} {A : _ → Type*}
    {K : ∀ l, A l → Matrix (PrepReg (Fin m × ι) → F2) (PrepReg (Fin m × ι) → F2) ℂ}
    (hK : (verCliff F z C t r mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F₀.toIdealDecoder z₀ hMin₀ hd).IsFTBlockGate (B := Fin m)
      (((C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ) :
          Matrix (Fin m × lam → F2) (Fin m × lam → F2) ℂ).submatrix
        (qubitBlocks (Fin m) lam).symm (qubitBlocks (Fin m) lam).symm)
      (((verCliff F z C t r mx mz).krausOp K a).submatrix
        (qubitBlocks (Fin m) ι).symm (qubitBlocks (Fin m) ι).symm)
      (Φ.card + r.catFaults (stateStab (cliffordAncState (S.blockPower (Fin m))
        (encodedGate F z ((C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ) :
          Matrix (Fin m × lam → F2) (Fin m × lam → F2) ℂ)))) t) := by
  cases nonempty_fintype κ'
  classical
  obtain ⟨c, hc, henc⟩ := StabCode.LogicalFrame.exists_encoderMatrix_eq_smul_blockPowerEnc z₀
    F.toLogicalFrame (fun p => by rw [hF]; rfl) (fun p => by rw [hF]; rfl) z
  exact (F₀.toIdealDecoder z₀ hMin₀ hd).isFTBlockGate_of_isFTGate
    (F.toIdealDecoder z hMin (distGE_blockPower hd m)) hc henc
    (C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ).property
    (verTele_clifford_isFTGate (S.blockPower (Fin m)) (distGE_blockPower hd m) F z hMin C r mx
      mz hK a)

end Gadget

end PauliFrame.Ancilla

namespace StabProtocol.Multi

namespace VerPrepared

open QCode PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla ShorPrepared VerifiedCatChain
open PauliFrame.CatMeasCircuit (repProd)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The data of a teleportation gadget with an ancilla prepared from verified cat states: the data
of the preparation and the Bell record. -/
structure VerTeleRec (ι : Type) [Fintype ι] where
  /-- The data of the Shor preparation with verified cat states. -/
  r : VerShorRec (Fin 2 × ι)
  /-- The record of the transversal Bell measurement. -/
  mx : ι → F2
  /-- The record of the transversal Bell measurement. -/
  mz : ι → F2

/-- **A Kraus branch of the preparation of `|0̄ ⋯ 0̄⟩` with verified cat states.** -/
abbrev VerZeroBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ) :=
  Σ r : VerShorRec ι, KBranch (verShorPrep (zeroBar F z) t r)

/-- The faults of a branch of the preparation of `|0̄ ⋯ 0̄⟩`. -/
noncomputable def VerZeroBranch.faults {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState}
    {t : ℕ} (b : VerZeroBranch F z t) : ℕ :=
  b.2.Φ.card + b.1.catFaults (stateStab (zeroBar F z)) t

/-- **A Kraus branch of the teleported logical Clifford gate `C` of one block.** -/
abbrev VerCliffBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (C : _root_.Clifford (Fin k)) (t : ℕ) :=
  Σ r : VerTeleRec ι, KBranch (verCliff F z C t r.r r.mx r.mz)

/-- The faults of a branch of a teleported Clifford gate. -/
noncomputable def VerCliffBranch.faults {F : S.Frame (Fin k) κ}
    {z : F.toLogicalFrame.ZeroState} {C : _root_.Clifford (Fin k)} {t : ℕ}
    (b : VerCliffBranch F z C t) : ℕ :=
  b.2.Φ.card + b.1.r.catFaults (stateStab (cliffordAncState S (encodedGate F z
    ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ)))) t

/-- **A Kraus branch of Knill error correction with a prepared Bell pair.** -/
abbrev VerKnillBranch (S : StabCode ι) (t : ℕ) :=
  Σ r : VerTeleRec ι, KBranch (verKnill S t r.r r.mx r.mz)

/-- The faults of a branch of Knill error correction. -/
noncomputable def VerKnillBranch.faults {t : ℕ} (b : VerKnillBranch S t) : ℕ :=
  b.2.Φ.card + b.1.r.catFaults (stateStab (bellState S)) t

variable {κ' : Type}

/-- **A Kraus branch of the teleported `CNOT_{j j'}` between two blocks** (Figure 13.5). -/
abbrev VerCXBranch (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ')
    (z₂ : F₂.toLogicalFrame.ZeroState) (j j' : Fin k) (t : ℕ) :=
  Σ r : VerTeleRec (Fin 2 × ι), KBranch (verCliff F₂ z₂ (crossCNOT j j') t r.r r.mx r.mz)

/-- The faults of a branch of the teleported `CNOT` between two blocks. -/
noncomputable def VerCXBranch.faults {F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ'}
    {z₂ : F₂.toLogicalFrame.ZeroState} {j j' : Fin k} {t : ℕ} (b : VerCXBranch F₂ z₂ j j' t) :
    ℕ :=
  b.2.Φ.card + b.1.r.catFaults (stateStab (cliffordAncState (S.blockPower (Fin 2))
    (encodedGate F₂ z₂ (((crossCNOT j j' : _root_.Clifford (Fin 2 × Fin k)) :
      Matrix.unitaryGroup (Fin 2 × Fin k → F2) ℂ) :
        Matrix (Fin 2 × Fin k → F2) (Fin 2 × Fin k → F2) ℂ)))) t

/-- **A round of the cat-state measurement of Lemma 13.5 with a verified cat state** as a round
with a cat state passing the filter of the cat code (the hypothesis `hγ` holds for every branch of
the verification, `VerCat.mem_filterSpace`). -/
noncomputable def toCatRound (t : ℕ) (c : CSSMagicT.VerRound ι (catDeg ι)) :
    StabProtocol.CatRound ι where
  γ := reindexVec (catEquiv ι) (c.cat.state t)
  sc := c.cat.faults t
  hγ := reindexVec_mem_filterSpace (catEquiv ι) (c.cat.mem_filterSpace t)
  T := c.T
  G := c.G
  hG := c.hG
  T' := c.T'
  M := c.M
  hM := c.hM
  m := c.mm

/-- **A Kraus branch of the repeated measurement of `Z̄` of a code with one logical qubit**
(Lemma 13.5): `2 t + 1` rounds with verified cat states, interleaved with Knill error correction
with prepared Bell pairs. -/
structure VerMeas1Branch (S : StabCode ι) (t : ℕ) where
  /-- The rounds. -/
  rounds : ℕ → CSSMagicT.VerRound ι (catDeg ι)
  /-- The EC branches between the rounds. -/
  ecs : ℕ → VerKnillBranch S t

/-- The Kraus operator of a branch of the repeated measurement of `⨂ W_i`. -/
noncomputable def VerMeas1Branch.op {t : ℕ} (W : ι → Matrix F2 F2 ℂ) (b : VerMeas1Branch S t) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  repProd (fun i => CliffordCat.round W (toCatRound t (b.rounds i)).γ (b.rounds i).G
    (b.rounds i).M (b.rounds i).mm) (fun j => (b.ecs j).2.op) (2 * t)

/-- The outcome of a branch: the majority of the reported bits, flipped by the sign `f`. -/
noncomputable def VerMeas1Branch.outcome {t : ℕ} (f : F2) (b : VerMeas1Branch S t) : F2 :=
  majority (2 * t + 1) (fun i => (toCatRound t (b.rounds i)).bit) + f

/-- The faults of a branch: those of the rounds (verifications included) and of the EC
branches. -/
noncomputable def VerMeas1Branch.faults {t : ℕ} (b : VerMeas1Branch S t) : ℕ :=
  ∑ i ∈ range (2 * t + 1), (toCatRound t (b.rounds i)).faults +
    ∑ j ∈ range (2 * t), (b.ecs j).faults

/-- **A Kraus branch of the sequential measurement of `Z̄_0, …, Z̄_{k-1}`** (Lemma 13.5 for each
logical qubit in turn) with verified cat states and prepared Bell pairs. -/
structure VerMeasBranch (S : StabCode ι) (t : ℕ) where
  /-- The rounds of each step. -/
  rounds : ℕ → ℕ → CSSMagicT.VerRound ι (catDeg ι)
  /-- The EC branches between the rounds of each step. -/
  ecs : ℕ → ℕ → VerKnillBranch S t

/-- The Kraus operator of the step `m`: `2 t + 1` rounds measuring `⨂ W m`. -/
noncomputable def VerMeasBranch.step {t : ℕ} (W : ℕ → ι → Matrix F2 F2 ℂ)
    (b : VerMeasBranch S t) (m : ℕ) : Matrix (ι → F2) (ι → F2) ℂ :=
  repProd (fun i => CliffordCat.round (W m) (toCatRound t (b.rounds m i)).γ (b.rounds m i).G
    (b.rounds m i).M (b.rounds m i).mm) (fun j => (b.ecs m j).2.op) (2 * t)

/-- The Kraus operator of a branch: the `k` steps in sequence. -/
noncomputable def VerMeasBranch.op {t : ℕ} (k : ℕ) (W : ℕ → ι → Matrix F2 F2 ℂ)
    (b : VerMeasBranch S t) : Matrix (ι → F2) (ι → F2) ℂ :=
  QCode.IdealDecoder.seqProd (b.step W) k

/-- The outcome of a branch: the majority of the rounds of each step, flipped by `f`. -/
noncomputable def VerMeasBranch.outcome {t : ℕ} (f : Fin k → F2) (b : VerMeasBranch S t) :
    Fin k → F2 :=
  fun j => majority (2 * t + 1) (fun i => (toCatRound t (b.rounds j.val i)).bit) + f j

/-- The faults of a branch. -/
noncomputable def VerMeasBranch.faults {t : ℕ} (k : ℕ) (b : VerMeasBranch S t) : ℕ :=
  ∑ m ∈ range k, (∑ i ∈ range (2 * t + 1), (toCatRound t (b.rounds m i)).faults +
    ∑ j ∈ range (2 * t), (b.ecs m j).faults)

variable (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
  {t : ℕ} (hd : S.DistGE (2 * t + 1))

/-- **The preparation of `|0̄ ⋯ 0̄⟩` with verified cat states is fault-tolerant** (Theorem 13.1,
Definition 10.12). -/
theorem VerZeroBranch.isFTPrep (b : VerZeroBranch F z t) :
    (F.toIdealDecoder z hMin hd).IsFTPrep (Pi.single 0 1) b.2.op b.faults :=
  (Gadget.isPrep_iff_isFTPrep F z hMin hd).mp
    (verShorPrep_krausOp_isPrep F z hMin hd rfl (zeroBar_ne_zero F z)
      (isStateHat_stateStab_zeroBar F z) b.1 (A := fun _ => Unit) (fun _ => b.2.isFault) _)

/-- **A teleported Clifford gate with an ancilla from verified cat states is fault-tolerant**
(Theorem 13.2). -/
theorem VerCliffBranch.isFTGate {C : _root_.Clifford (Fin k)} (b : VerCliffBranch F z C t) :
    (F.toIdealDecoder z hMin hd).IsFTGate
      ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ)
      b.2.op b.faults :=
  verTele_clifford_isFTGate S hd F z hMin C b.1.r b.1.mx b.1.mz (A := fun _ => Unit)
    (fun _ => b.2.isFault) _

/-- **Knill error correction with a Bell pair from verified cat states is fault-tolerant.** -/
theorem VerKnillBranch.isFTEC (b : VerKnillBranch S t) :
    (F.toIdealDecoder z hMin hd).IsFTEC b.2.op b.faults :=
  verKnill_isFTEC S hd F z hMin b.1.r b.1.mx b.1.mz (A := fun _ => Unit)
    (fun _ => b.2.isFault) _

/-- **The teleported `CNOT` between two blocks with an ancilla from verified cat states is a
fault-tolerant two-block gate** (Figure 13.5). -/
theorem VerCXBranch.isFTBlockGate [Finite κ'] (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ')
    (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight)
    (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2)) {j j' : Fin k}
    (b : VerCXBranch F₂ z₂ j j' t) :
    (F.toIdealDecoder z hMin hd).IsFTBlockGate (B := Fin 2) (crossCNOTBlocks j j')
      (b.2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm)
      b.faults :=
  verTele_blocks_isFTBlockGate S hd 2 F z hMin F₂ z₂ hMin₂ hF₂ (crossCNOT j j') b.1.r b.1.mx
    b.1.mz (A := fun _ => Unit) (fun _ => b.2.isFault) _

/-- **Lemma 13.5 for the logical `Z̄` of a code with one logical qubit, with verified cat states
and prepared Bell pairs**: the MCP for the measurement of `Z̄` with the faults of the branch. -/
theorem VerMeas1Branch.isFTMeas (F : S.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) {f : F2}
    (hf : Pauli.toMatrix (F.zbar 0) = sgn f • Matrix.piKron (StabProtocol.zWj F 0))
    (b : VerMeas1Branch S t) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      (Matrix.single (fun _ => b.outcome f) (fun _ => b.outcome f) 1)
      (b.op (StabProtocol.zWj F 0)) b.faults := by
  unfold VerMeas1Branch.outcome VerMeas1Branch.op VerMeas1Branch.faults
    StabProtocol.CatRound.faults StabProtocol.CatRound.bit
  have hs : Matrix.single (fun _ : Fin 1 =>
        majority (2 * t + 1) (fun i => ∑ j, (toCatRound t (b.rounds i)).m j) + f)
      (fun _ => majority (2 * t + 1) (fun i => ∑ j, (toCatRound t (b.rounds i)).m j) + f)
      (1 : ℂ) = logProj (Pauli.toMatrix (Pauli.Z (0 : Fin 1)))
        (majority (2 * t + 1) (fun i => ∑ j, (toCatRound t (b.rounds i)).m j) + f) := by
    rw [StabProtocol.logProj_toMatrix_Z]
    ext x y
    simp only [Matrix.single, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp [funext_iff, Fin.forall_fin_one, eq_comm]
    · simp only [h, ↓reduceIte, funext_iff, Fin.forall_fin_one]
      split_ifs with hx
      · exact absurd (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hx.1.symm.trans hx.2) h
      · rfl
  rw [hs, ← logProj_sgn_smul]
  exact F.catRounds_isFTMeas z hMin hd (fun _ => siteHerm_mul_self _ _)
    (StabProtocol.piKron_mul_encoderMatrix F.toLogicalFrame z 0 hf)
    (fun i => (toCatRound t (b.rounds i)).hγ) (fun i => (b.rounds i).hG)
    (fun i => (b.rounds i).hM) (fun i => (b.rounds i).mm)
    (fun j _ => (b.ecs j).isFTEC F z hMin hd)

/-- **Each step of the sequential measurement with verified cat states acts on corrupted
encoders** as the ideal measurement of `Z̄_{m mod k}` onto the majority of its rounds flipped by
the sign, with the output error bounded by the input weight plus the faults of the step. -/
theorem VerMeasBranch.step_mul_enc [NeZero k] {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (b : VerMeasBranch S t) (m r : ℕ)
    (hr : r + (∑ i ∈ range (2 * t + 1), (toCatRound t (b.rounds m i)).faults +
      ∑ j ∈ range (2 * t), (b.ecs m j).faults) ≤ t)
    (E : Matrix (ι → F2) (ι → F2) ℂ) (hE : E ∈ siteErrors (fun _ : ι => F2) r) :
    ∃ G ∈ siteErrors (fun _ : ι => F2) (r + (∑ i ∈ range (2 * t + 1),
        (toCatRound t (b.rounds m i)).faults + ∑ j ∈ range (2 * t), (b.ecs m j).faults)),
      b.step (zWs F) m * E * (F.toIdealDecoder z hMin hd).enc.toMatrix =
        G * (F.toIdealDecoder z hMin hd).enc.toMatrix *
          logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k)))
            (majority (2 * t + 1) (fun i => (toCatRound t (b.rounds m i)).bit) +
              f (qIdx k m)) := by
  have hU := F.piKron_isLogicalInvolution z hMin hd (W := zWj F (qIdx k m))
    (fun _ => siteHerm_mul_self _ _)
    (piKron_mul_encoderMatrix F.toLogicalFrame z (qIdx k m) (hf (qIdx k m)))
  obtain ⟨G, hG, hY⟩ := hU.repProd_mul_enc_le
    (sA := fun i => (toCatRound t (b.rounds m i)).faults) (sB := fun j => (b.ecs m j).faults)
    (oA := fun i => (toCatRound t (b.rounds m i)).bit)
    (fun i _ => CliffordCat.round_isCliffRound (fun _ => siteHerm_mul_self _ _)
      (b.rounds m i).mm (toCatRound t (b.rounds m i)).hγ (b.rounds m i).hG (b.rounds m i).hM)
    (fun j _ => (b.ecs m j).isFTEC F z hMin hd) hr hE
  refine ⟨G, hG, ?_⟩
  rw [← logProj_sgn_smul]
  exact hY

/-- **Lemma 13.5 for all the logical `Z̄_j`, in sequence, with verified cat states and prepared
Bell pairs**: the MCP for the measurement in the logical basis with the faults of the branch. -/
theorem VerMeasBranch.isFTMeas [NeZero k] {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (b : VerMeasBranch S t) :
    (F.toIdealDecoder z hMin hd).IsFTMeas (Matrix.single (b.outcome f) (b.outcome f) 1)
      (b.op k (zWs F)) (b.faults k) := by
  have h := (F.toIdealDecoder z hMin hd).seqProd_isFTMeas (M := b.step (zWs F))
    (P := fun m => logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k)))
      (majority (2 * t + 1) (fun i => (toCatRound t (b.rounds m i)).bit) + f (qIdx k m)))
    (s := fun m => ∑ i ∈ range (2 * t + 1), (toCatRound t (b.rounds m i)).faults +
      ∑ j ∈ range (2 * t), (b.ecs m j).faults) (n := k)
    (fun m _ r hr E hE => b.step_mul_enc F z hMin hd hf m r hr E hE)
    (by rw [seqProd_logProj_eq_single, Matrix.single_mul_single_same, mul_one])
  have hout : (fun i : Fin k => majority (2 * t + 1)
      (fun j => (toCatRound t (b.rounds i.val j)).bit) + f (qIdx k i.val)) = b.outcome f := by
    funext i
    rw [qIdx_val]
    rfl
  rwa [seqProd_logProj_eq_single, hout] at h

end VerPrepared

end StabProtocol.Multi
