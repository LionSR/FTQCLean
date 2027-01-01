/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.VectorAncilla
import FTQCLean.FT.Gadget.StabilizerCode.BlockBridge

/-!
# Theorem 13.2 and Knill error correction with the ancilla prepared by the Shor circuit

The teleportation gadget of a logical Clifford gate needs the two-block ancilla `(I ⊗ Ū)|Φ̄⟩`,
and Knill error correction needs the encoded Bell pair `|Φ̄⟩`. Both are stabilizer states, and
here they are produced inside the gadget by the Shor preparation circuit of Theorem 13.1
(`PauliFrame.Ancilla.shorStatePrep`) from an arbitrary initial state. The gadget `shorTele` is one
circuit with locations: those of the preparation and those of the teleportation. A fault path
is a set of locations of both, and every theorem below counts its cardinality: the faults of
the preparation and of the teleportation are added.

* `shorTele_hilbert_isGa`, `shorTele_clifford_isFTGate`: **Theorem 13.2** for every stabilizer
  code of distance at least `2 t + 1` and every logical Clifford gate of one block.
* `shorTele_blocks_isFTGate`, `shorTele_blocks_isFTBlockGate`: Theorem 13.2 for every logical
  Clifford gate of `m` blocks, with the filters of the product code and with separate filters and
  decoders on the blocks.
* `shorTele_hilbert_isFTECH`, `shorKnill_isFTEC`: **Knill error correction** of every stabilizer
  code with the Bell pair prepared by the Shor circuit (end of Section 13.1.3).
* `shorMagic_hilbert_isGa`: the gate teleportation of a gate of the third level whose magic
  ancilla is a given vector and whose Clifford correction uses a Shor-prepared ancilla.

## Restrictions

The cat states of the Shor preparation circuit are ideal cat states followed by a fault location
on each cat qubit, as in `FTQCLean.FT.Gadget.Hilbert.ShorEC`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.1.2 (Theorem 13.1), Section 13.1.3 (Theorem 13.2, Figures 13.4 and 13.5),
Section 12.4.1, Section 13.2 (Protocol 13.1), Definitions 10.9–10.11.
-/

open Matrix

namespace PauliFrame

namespace Ancilla

open PauliFrame.ECCircuit PauliFrame.AncCircuit QCode

/-! ### The gadget -/

section Gadget

variable {ι κ' lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- The register of a gadget with a Shor-prepared two-block ancilla on the qubits `ι`: the three
blocks and the cat qubits of the preparation. -/
abbrev PrepReg (ι : Type*) := (Fin 3 × ι) ⊕ (Fin 2 × ι)

/-- The place of the register of the Shor preparation in the register of the gadget: the two
ancilla blocks are the blocks `1` and `2`, and the cat qubits are kept. -/
def ancEmb : (Fin 2 × ι) ⊕ (Fin 2 × ι) → PrepReg ι :=
  Sum.map (fun p => (p.1.succ, p.2)) id

omit [Fintype ι] [DecidableEq ι] in
theorem ancEmb_injective : Function.Injective (ancEmb (ι := ι)) :=
  Function.Injective.sumMap (fun p q h => by
    have h1 := Fin.succ_injective _ (congrArg Prod.fst h)
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 h2) Function.injective_id

/-- **The teleportation gadget with a Shor-prepared ancilla** (Theorems 13.1 and 13.2). The
two-block state `ζ` is prepared on the blocks `1` and `2` by the Shor preparation circuit of its
stabilizer from the initial state `ψ₀`, with the cat records `ρ`; then the body of the
teleportation circuit is applied to the data and the prepared ancilla, with the Bell record
`(mx | mz)`. The locations are those of the preparation and those of the body; the value is
the Kraus operator from the data block to the output block for the records. -/
noncomputable def shorTele (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (ζ : (Fin 2 × ι → F2) → ℂ) (t : ℕ)
    (ρ : ℕ → ℕ → Fin 2 × ι → F2) (ψ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2) :
    LocGadget (PrepReg ι) (ShorLoc (stateStab ζ) t ⊕ BodyLoc ι) (Matrix (ι → F2) (ι → F2) ℂ) :=
  ancGadget (shorStatePrep ζ t ρ ψ₀) ancEmb (teleBody M δ w mx mz) Sum.inl
    (contract (knillEquiv ι) mz mx)

/-- **The teleportation gadget of a logical Clifford gate `C` with a Shor-prepared ancilla**, for
a frame `F` of the code: generators and decoder of least weight of the code, the action of `C`
on the Pauli frame, and the ancilla `(I ⊗ C̄)|Φ̄⟩`. -/
noncomputable abbrev shorCliff {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (C : Clifford lam) (t : ℕ) (ρ : ℕ → ℕ → Fin 2 × ι → F2)
    (ψ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2) :=
  shorTele (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (cliffordAction F.toLogicalFrame C) (cliffordAncState S (encodedGate F z
      ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ))) t ρ ψ₀ mx mz

/-- **Knill error correction with a Shor-prepared Bell pair**, for the generators and the decoder
of least weight of the code. -/
noncomputable abbrev shorKnill (S : StabCode ι) (t : ℕ) (ρ : ℕ → ℕ → Fin 2 × ι → F2)
    (ψ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2) :=
  shorTele (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (AddMonoidHom.id _) (bellState S) t ρ ψ₀ mx mz

/-- The encoded Bell pair of a stabilizer code is nonzero. -/
theorem bellState_ne_zero (S : StabCode ι) : bellState S ≠ 0 := by
  intro h
  obtain ⟨χ, hχ, hχ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot S.codeSpace_ne_bot
  have h0 : S.projector = 0 := by
    refine vecState_injective ?_
    rw [show vecState S.projector = bellState S from rfl, h]
    funext u
    rfl
  apply hχ0
  rw [← Submodule.projMatrix_mulVec_of_mem _ hχ, ← StabCode.projector_eq_projMatrix, h0,
    Matrix.zero_mulVec]

variable [Fintype κ] [DecidableEq κ]

/-- **Theorem 13.2 with the ancilla prepared by the Shor circuit, in Hilbert space.** Let `S` be
a stabilizer code of distance at least `2 t + 1` with generators `M`, a decoder `δ` correcting
`t` errors and a frame of least weight, and let `Ū` implement the logical gate `U_L` and act on
the Pauli frame by `w`, with `(I ⊗ Ū)|Φ̄⟩` nonzero. For all records, every initial state of the
ancilla, every fault path `Φ` of preparation and teleportation locations and arbitrary Kraus
operators at its locations, the Kraus operator of the gadget satisfies the gate properties GPP
and GCP for `U_L` with `#Φ` faults. -/
theorem shorTele_hilbert_isGa {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat) (hd : S.DistGE (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    (hΓ : cliffordAncState S Ubar ≠ 0) (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (ρ : ℕ → ℕ → Fin 2 × ι → F2) (ψ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2)
    {Φ : Finset (ShorLoc (stateStab (cliffordAncState S Ubar)) t ⊕ BodyLoc ι)}
    {A : ShorLoc (stateStab (cliffordAncState S Ubar)) t ⊕ BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (shorTele M δ w (cliffordAncState S Ubar) t ρ ψ₀ mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsGa F z t U_L
      ((shorTele M δ w (cliffordAncState S Ubar) t ρ ψ₀ mx mz).krausOp K a) Φ.card := by
  unfold shorTele at hK ⊢
  refine Gadget.mem_gaSpace.1 (ancGadget_krausOp_mem ancEmb_injective Sum.inl_injective
    (N := fun s => if s ≤ t then nearSpace (cliffordAncState S Ubar) s else ⊤)
    (V := Gadget.gaSpace F z t U_L) (fun Ψ Pf hPf => ?_) (fun s Γ hΓ' Ψ Pf hPf => ?_) hK a)
  · split_ifs with h
    · exact shorStatePrep_pauliBranch_mem_nearSpace hΓ
        (isStateHat_stateStab_cliffordAncState hU hΓ) t ρ ψ₀ hPf h
    · exact Submodule.mem_top
  · by_cases hs : s ≤ t
    · simp only [hs, ↓reduceIte] at hΓ'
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

/-- **Knill error correction with the Bell pair prepared by the Shor circuit, in Hilbert space**
(end of Section 13.1.3). Let `S` be a stabilizer code of distance at least `2 t + 1` with
generators `M`, a decoder `δ` correcting `t` errors and a frame of least weight. For all
records, every initial state of the ancilla, every fault path `Φ` of preparation and
error-correction locations and arbitrary Kraus operators at its locations, the Kraus operator
of the gadget satisfies the error-correction properties ECRP and ECCP with `#Φ` faults. -/
theorem shorTele_hilbert_isFTECH {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (ρ : ℕ → ℕ → Fin 2 × ι → F2)
    (ψ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2)
    {Φ : Finset (ShorLoc (stateStab (bellState S)) t ⊕ BodyLoc ι)}
    {A : ShorLoc (stateStab (bellState S)) t ⊕ BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (shorTele M δ (AddMonoidHom.id _) (bellState S) t ρ ψ₀ mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z t
      ((shorTele M δ (AddMonoidHom.id _) (bellState S) t ρ ψ₀ mx mz).krausOp K a) Φ.card := by
  unfold shorTele at hK ⊢
  refine Gadget.mem_ftecSpace.1 (ancGadget_krausOp_mem ancEmb_injective Sum.inl_injective
    (N := fun s => if s ≤ t then nearSpace (bellState S) s else ⊤)
    (V := Gadget.ftecSpace F z t) (fun Ψ Pf hPf => ?_) (fun s Γ hΓ' Ψ Pf hPf => ?_) hK a)
  · split_ifs with h
    · exact shorStatePrep_pauliBranch_mem_nearSpace (bellState_ne_zero S)
        (isStateHat_stateStab_bellState S) t ρ ψ₀ hPf h
    · exact Submodule.mem_top
  · by_cases hs : s ≤ t
    · simp only [hs, ↓reduceIte] at hΓ'
      refine teleBody_branch_mem hΓ' (fun _ _ h _ hx => Gadget.mem_ftecSpace.2
        (isFTECH_mono' (Gadget.mem_ftecSpace.1 hx) h)) (fun Ψ' Pf' hPf' => ?_) hPf
      exact Gadget.mem_ftecSpace.2 (knillCircuit_hilbert_isFTECH hM hd hδ
        (TwoPrepGadget.idealWithError_isPPP _ t) (TwoPrepGadget.idealWithError_isPCP _ t)
        (fun _ _ hPf => idealPrep_realizesTwoPrep _ hPf) F z hMin mx mz
        (K := fun l (_ : Unit) => Pauli.toMatrix (Pf' l)) (fun _ => hPf'.isFaultFamily)
        fun _ => ())
    · exact Gadget.mem_ftecSpace.2 ⟨fun h => absurd h (by omega),
        fun r hr => absurd hr (by omega)⟩

/-- The ancilla of the Clifford correction of the gate teleportation of `U` for the Bell record
`(mx | mz)`: the state `(I ⊗ C̄)|Φ̄⟩` for the Clifford gate `C = U P U†`, where `P` is the logical
Pauli operator of the decoded record. -/
noncomputable abbrev corrAnc {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {U : Matrix.unitaryGroup (lam → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy lam 3) (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (mx mz : ι → F2) : (Fin 2 × ι → F2) → ℂ :=
  cliffordAncState S (encodedGate F z
    ((magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz) :
      Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ))

/-- **The gate teleportation of a gate of the third level with a given magic ancilla and a
Shor-prepared correction ancilla** (Protocol 13.1 at the encoded level). The data is teleported
through the given vector `Γ` with no correction (record `(mx | mz)`); then the Clifford
correction for the decoded record is teleported through its ancilla, prepared by the Shor
circuit (record `(mx' | mz')`). -/
noncomputable def shorMagic {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {U : Matrix.unitaryGroup (lam → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy lam 3) (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (Γ : (Fin 2 × ι → F2) → ℂ) (t : ℕ) (ρ : ℕ → ℕ → Fin 2 × ι → F2)
    (ψ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz mx' mz' : ι → F2) :
    LocGadget (PrepReg ι)
      (BodyLoc ι ⊕ (ShorLoc (stateStab (corrAnc F z hU M δ mx mz)) t ⊕ BodyLoc ι))
      (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (vecGadget Γ (teleBody M δ 0 mx mz) Sum.inl (contract (knillEquiv ι) mz mx))
    (shorTele M δ (cliffordAction F.toLogicalFrame
      (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz))) (corrAnc F z hU M δ mx mz)
      t ρ ψ₀ mx' mz')

/-- A Pauli branch of a gadget with a given ancilla is the body on a Pauli branch with the same
fault path, applied to the data and the ancilla, followed by the measurements. -/
theorem vecGadget_pauliBranch_eq {Q Lb : Type*} [Fintype Q] [DecidableEq Q]
    {Γ : (Fin 2 × ι → F2) → ℂ}
    {B : LocGadget (Fin 3 × ι) Lb (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)}
    {eb : Fin 3 × ι → Q} (heb : Function.Injective eb) {K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ}
    {Φ : Finset Lb} {Pf : Lb → Pauli Q} (hPf : (vecGadget Γ B eb K).IsPauliFault Φ Pf) :
    B.IsPauliFault Φ (fun l => pullP eb (Pf l)) ∧
      (vecGadget Γ B eb K).pauliBranch Pf =
        K * B.pauliBranch (fun l => pullP eb (Pf l)) * embedLin Γ := by
  obtain ⟨h1, h2⟩ := restrict_pauli B heb hPf.1 hPf.2
  refine ⟨h1, ?_⟩
  change K * B.eval (fun l => restrictLin eb (Pauli.toMatrix (Pf l))) * embedLin Γ = _
  rw [h2]
  rfl

/-- A Pauli branch of a gadget with a prepared ancilla is the body on a Pauli branch, applied to
the data and to the Pauli branch of the preparation, followed by the measurements; the two
branches are on the preparation and body parts of the fault path. -/
theorem ancGadget_pauliBranch_eq {Q Qp Lp Lb : Type*} [Fintype Q] [DecidableEq Q] [Fintype Qp]
    [DecidableEq Qp] {P : LocGadget Qp Lp ((Fin 2 × ι → F2) → ℂ)} {ep : Qp → Q}
    (hep : Function.Injective ep)
    {B : LocGadget (Fin 3 × ι) Lb (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)}
    {eb : Fin 3 × ι → Q} (heb : Function.Injective eb) {K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ}
    {Φ : Finset (Lp ⊕ Lb)} {Pf : Lp ⊕ Lb → Pauli Q}
    (hPf : (ancGadget P ep B eb K).IsPauliFault Φ Pf) :
    P.IsPauliFault Φ.toLeft (fun l => pullP ep (Pf (Sum.inl l))) ∧
      B.IsPauliFault Φ.toRight (fun l => pullP eb (Pf (Sum.inr l))) ∧
      (ancGadget P ep B eb K).pauliBranch Pf =
        K * B.pauliBranch (fun l => pullP eb (Pf (Sum.inr l))) *
          embedLin (P.pauliBranch fun l => pullP ep (Pf (Sum.inl l))) := by
  obtain ⟨h1, h2⟩ := restrict_pauli P hep (Φ' := Φ.toLeft) (Pf := fun l => Pf (Sum.inl l))
    (fun l hl => hPf.1 (Sum.inl l) (Finset.mem_toLeft.1 hl))
    (fun l hl => hPf.2 (Sum.inl l) fun h => hl (Finset.mem_toLeft.2 h))
  obtain ⟨h3, h4⟩ := restrict_pauli B heb (Φ' := Φ.toRight) (Pf := fun l => Pf (Sum.inr l))
    (fun l hl => hPf.1 (Sum.inr l) (Finset.mem_toRight.1 hl))
    (fun l hl => hPf.2 (Sum.inr l) fun h => hl (Finset.mem_toRight.2 h))
  refine ⟨h1, h3, ?_⟩
  change K * B.eval (fun l => restrictLin eb (Pauli.toMatrix (Pf (Sum.inr l)))) *
    embedLin (P.eval fun l => restrictLin ep (Pauli.toMatrix (Pf (Sum.inl l)))) = _
  rw [h2, h4]
  rfl

/-- A Pauli branch of the body of the teleportation circuit is a Pauli branch of the
teleportation gadget with a given ancilla, with the same operator applied to the data and the
ancilla, followed by the measurements. -/
theorem teleVec_pauliBranch_of_body {M : κ' → Symp ι F2} {δ : (κ' → F2) → Symp ι F2}
    {w : Symp ι F2 →+ Symp ι F2} {Γ : (Fin 2 × ι → F2) → ℂ} {mx mz : ι → F2}
    {Ψ : Finset (BodyLoc ι)} {P : BodyLoc ι → Pauli (Fin 3 × ι)}
    (hP : (teleBody M δ w mx mz).IsPauliFault Ψ P) :
    (teleVec M δ w Γ mx mz).IsPauliFault Ψ P ∧
      (teleVec M δ w Γ mx mz).pauliBranch P =
        contract (knillEquiv ι) mz mx * (teleBody M δ w mx mz).pauliBranch P * embedLin Γ := by
  have hP' : (teleVec M δ w Γ mx mz).IsPauliFault Ψ P :=
    ⟨fun l hl => by simpa [teleVec, vecGadget] using hP.1 l hl, hP.2⟩
  exact ⟨hP', (vecGadget_pauliBranch_eq Function.injective_id hP').2⟩

/-- **Protocol 13.1 with a given magic ancilla and a Shor-prepared correction ancilla** (the
non-Clifford gate of Theorem 13.3). Let `S` be a stabilizer code of distance at least `2 t + 1`
with a frame of least weight and `U` a logical gate of the third level of the Clifford
hierarchy. If `Γ` is within `s` Pauli errors of the magic ancilla `(I ⊗ Ū)|Φ̄⟩`, then for all
records, every initial state of the correction ancilla, every fault path `Φ` and arbitrary
Kraus operators at its locations, the Kraus operator of the gadget satisfies the gate
properties GPP and GCP for `U` with `s + #Φ` faults. -/
theorem shorMagic_hilbert_isGa (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {U : Matrix.unitaryGroup (lam → F2) ℂ} (hU : U ∈ Clifford.hierarchy lam 3)
    {Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ}
    (hΓ : Γ ∈ nearSpace (cliffordAncState S
      (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ))) s)
    (ρ : ℕ → ℕ → Fin 2 × ι → F2) (ψ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz mx' mz' : ι → F2)
    {Φ : Finset (BodyLoc ι ⊕ (ShorLoc (stateStab (corrAnc F z hU
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz)) t ⊕
        BodyLoc ι))}
    {A : BodyLoc ι ⊕ (ShorLoc (stateStab (corrAnc F z hU
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz)) t ⊕
        BodyLoc ι) → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (shorMagic F z hU (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) Γ t ρ ψ₀ mx mz mx' mz').IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsGa F z t (U : Matrix (lam → F2) (lam → F2) ℂ)
      ((shorMagic F z hU (Subtype.val : S.hat → Symp ι F2)
        (minWeightSympDecoder Subtype.val) Γ t ρ ψ₀ mx mz mx' mz').krausOp K a)
      (s + Φ.card) := by
  refine Gadget.mem_gaSpace.1 ((shorMagic F z hU (Subtype.val : S.hat → Symp ι F2)
    (minWeightSympDecoder Subtype.val) Γ t ρ ψ₀ mx mz mx' mz').krausOp_mem_of_forall_pauli
      (fun Pf hPf => ?_) hK a)
  by_cases hc : s + Φ.card ≤ t
  swap
  · exact Gadget.mem_gaSpace.2 ⟨fun r hr => absurd hr (by omega),
      fun r hr => absurd hr (by omega)⟩
  have hL : (vecGadget Γ (teleBody (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) 0 mx mz) Sum.inl
        (contract (knillEquiv ι) mz mx)).IsPauliFault Φ.toLeft fun l => Pf (Sum.inl l) :=
    ⟨fun l hl => hPf.1 (Sum.inl l) (Finset.mem_toLeft.1 hl),
      fun l hl => hPf.2 (Sum.inl l) fun h' => hl (Finset.mem_toLeft.2 h')⟩
  have hR : (shorTele (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      (cliffordAction F.toLogicalFrame (magicCorr hU (recordPauli F.toLogicalFrame
        (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz)))
      (corrAnc F z hU (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
        mx mz) t ρ ψ₀ mx' mz').IsPauliFault Φ.toRight fun l => Pf (Sum.inr l) :=
    ⟨fun l hl => hPf.1 (Sum.inr l) (Finset.mem_toRight.1 hl),
      fun l hl => hPf.2 (Sum.inr l) fun h' => hl (Finset.mem_toRight.2 h')⟩
  obtain ⟨h1, e1⟩ := vecGadget_pauliBranch_eq Sum.inl_injective hL
  obtain ⟨h3, h2, e2⟩ := ancGadget_pauliBranch_eq ancEmb_injective Sum.inl_injective hR
  have hcard := Finset.card_toLeft_add_card_toRight (u := Φ)
  have hcard' := Finset.card_toLeft_add_card_toRight (u := Φ.toRight)
  have hne := cliffordAncState_encodedGate_ne_zero F z (magicCorr hU (recordPauli
    F.toLogicalFrame (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz) :
      Matrix.unitaryGroup (lam → F2) ℂ).property
  have hΓ' := shorStatePrep_pauliBranch_mem_nearSpace hne
    (isStateHat_stateStab_cliffordAncState (implementsAction_encodedGate F z _) hne) t ρ ψ₀ h3
    (by omega)
  obtain ⟨hq1, f1⟩ := teleVec_pauliBranch_of_body (Γ := Γ) h1
  obtain ⟨hq2, f2⟩ := teleVec_pauliBranch_of_body
    (Γ := (shorStatePrep _ t ρ ψ₀).pauliBranch fun l => pullP ancEmb (Pf (Sum.inr (Sum.inl l))))
    h2
  have hQ := thenGadget_isPauliFault_disjSum hq1 hq2
  have hG := magicVec_hilbert_isGa S hd F z hMin hU mx mz mx' mz' hΓ hΓ' (A := fun _ => Unit)
    (K := fun l _ => Pauli.toMatrix (Sum.elim _ _ l)) (fun _ => hQ.isFaultFamily) fun _ => ()
  rw [LocGadget.krausOp, magicVec, ← LocGadget.pauliBranch, thenGadget_pauliBranch] at hG
  simp only [Sum.elim_inl, Sum.elim_inr] at hG
  rw [f1, f2] at hG
  rw [shorMagic, thenGadget_pauliBranch, e1, shorTele, e2]
  refine Gadget.mem_gaSpace.2 (isGa_mono' hG ?_)
  rw [Finset.card_disjSum]
  omega

end Gadget

/-! ### Theorem 13.2 and Knill error correction for every stabilizer code -/

section Unconditional

variable {ι lam κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] [Finite κ']

/-- **Theorem 13.2 for every stabilizer code and every logical Clifford gate, with the ancilla
prepared by the Shor circuit.** Let `S` be a stabilizer code of distance at least `2 t + 1` with
a frame of least weight, and `C` a logical Clifford unitary. For all records, every initial
state of the ancilla, every fault path `Φ` of preparation and teleportation locations and
arbitrary Kraus operators at its locations, the Kraus operator of `shorCliff` satisfies the GPP
and the GCP of Definitions 10.10 and 10.11 for `C` with `#Φ` faults, the number of faults of the
preparation plus the number of faults of the teleportation. -/
theorem shorTele_clifford_isFTGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (C : Clifford lam) (ρ : ℕ → ℕ → Fin 2 × ι → F2) (ψ₀ : (Fin 2 × ι → F2) → ℂ)
    (mx mz : ι → F2) {Φ : Finset _} {A : _ → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (shorCliff F z C t ρ ψ₀ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTGate
      ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)
      ((shorCliff F z C t ρ ψ₀ mx mz).krausOp K a) Φ.card :=
  (Gadget.isGa_iff_isFTGate F z hMin hd).mp
    (shorTele_hilbert_isGa (span_range_subtype_val S.hat) hd
      (isSympDecoder_minWeightSympDecoder _ t) (implementsAction_encodedGate F z C)
      (isFrameAction_cliffordAction _ C)
      (cliffordAncState_encodedGate_ne_zero F z (C : Matrix.unitaryGroup (lam → F2) ℂ).property)
      F z hMin (encodedGate_mul_encoderMatrix F z _) ρ ψ₀ mx mz hK a)

/-- **Theorem 13.2 across `m` blocks with the ancilla prepared by the Shor circuit, with the
filters of the product code.** The `m` blocks of `S` are one block of the code
`S.blockPower (Fin m)`; the ancilla of `2 m` blocks is prepared by the Shor circuit of its
stabilizer. For every logical Clifford unitary `C` of the `m` blocks the gadget satisfies the
GPP and the GCP for `C` with `#Φ` faults, the filters counting the errors of all blocks. -/
theorem shorTele_blocks_isFTGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1)) (m : ℕ)
    (F : (S.blockPower (Fin m)).Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (C : Clifford lam) (ρ : ℕ → ℕ → Fin 2 × (Fin m × ι) → F2)
    (ψ₀ : (Fin 2 × (Fin m × ι) → F2) → ℂ) (mx mz : Fin m × ι → F2) {Φ : Finset _}
    {A : _ → Type*}
    {K : ∀ l, A l → Matrix (PrepReg (Fin m × ι) → F2) (PrepReg (Fin m × ι) → F2) ℂ}
    (hK : (shorCliff F z C t ρ ψ₀ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin (distGE_blockPower hd m)).IsFTGate
      ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)
      ((shorCliff F z C t ρ ψ₀ mx mz).krausOp K a) Φ.card :=
  shorTele_clifford_isFTGate (S.blockPower (Fin m)) (distGE_blockPower hd m) F z hMin C ρ ψ₀
    mx mz hK a

/-- **Theorem 13.2 across `m` blocks with the ancilla prepared by the Shor circuit, with
separate filters and decoders on the blocks** (Definitions 10.10–10.11, eqs. (10.12) and
(10.14), Figure 13.5). Let `F₀` be a frame of least weight of `S` and `F` a frame of least
weight of the `m` blocks whose logical frame is that of `F₀` on every block. For every logical
Clifford unitary `C` of the logical qubits of the `m` blocks, the Kraus operator of `shorCliff`,
read on the `m` blocks, satisfies the multi-block GPP and GCP with `#Φ` faults for `C`, relative
to the ideal decoder of `F₀` on every block. -/
theorem shorTele_blocks_isFTBlockGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (m : ℕ) (F₀ : S.Frame lam κ) (z₀ : F₀.toLogicalFrame.ZeroState) (hMin₀ : F₀.IsMinWeight)
    (F : (S.blockPower (Fin m)).Frame (Fin m × lam) κ') (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hF : F.toLogicalFrame = F₀.toLogicalFrame.blockPower (Fin m))
    (C : Clifford (Fin m × lam)) (ρ : ℕ → ℕ → Fin 2 × (Fin m × ι) → F2)
    (ψ₀ : (Fin 2 × (Fin m × ι) → F2) → ℂ) (mx mz : Fin m × ι → F2) {Φ : Finset _}
    {A : _ → Type*}
    {K : ∀ l, A l → Matrix (PrepReg (Fin m × ι) → F2) (PrepReg (Fin m × ι) → F2) ℂ}
    (hK : (shorCliff F z C t ρ ψ₀ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F₀.toIdealDecoder z₀ hMin₀ hd).IsFTBlockGate (B := Fin m)
      (((C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ) :
          Matrix (Fin m × lam → F2) (Fin m × lam → F2) ℂ).submatrix
        (qubitBlocks (Fin m) lam).symm (qubitBlocks (Fin m) lam).symm)
      (((shorCliff F z C t ρ ψ₀ mx mz).krausOp K a).submatrix
        (qubitBlocks (Fin m) ι).symm (qubitBlocks (Fin m) ι).symm) Φ.card := by
  cases nonempty_fintype κ'
  classical
  obtain ⟨c, hc, henc⟩ := StabCode.LogicalFrame.exists_encoderMatrix_eq_smul_blockPowerEnc z₀
    F.toLogicalFrame (fun p => by rw [hF]; rfl) (fun p => by rw [hF]; rfl) z
  exact (F₀.toIdealDecoder z₀ hMin₀ hd).isFTBlockGate_of_isFTGate
    (F.toIdealDecoder z hMin (distGE_blockPower hd m)) hc henc
    (C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ).property
    (shorTele_blocks_isFTGate S hd m F z hMin C ρ ψ₀ mx mz hK a)

/-- **Knill error correction of every stabilizer code with the Bell pair prepared by the Shor
circuit** (end of Section 13.1.3). Let `S` be a stabilizer code of distance at least `2 t + 1`
with a frame of least weight. For all records, every initial state of the ancilla, every fault
path `Φ` of preparation and error-correction locations and arbitrary Kraus operators at its
locations, the Kraus operator of `shorKnill` satisfies the ECRP and the ECCP of
Definitions 10.17 and 10.18 with `#Φ` faults. -/
theorem shorKnill_isFTEC (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (ρ : ℕ → ℕ → Fin 2 × ι → F2) (ψ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2)
    {Φ : Finset _} {A : _ → Type*}
    {K : ∀ l, A l → Matrix (PrepReg ι → F2) (PrepReg ι → F2) ℂ}
    (hK : (shorKnill S t ρ ψ₀ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTEC ((shorKnill S t ρ ψ₀ mx mz).krausOp K a) Φ.card :=
  (Gadget.isFTECH_iff_isFTEC F z hMin hd).mp
    (shorTele_hilbert_isFTECH (span_range_subtype_val S.hat) hd
      (isSympDecoder_minWeightSympDecoder _ t) F z hMin ρ ψ₀ mx mz hK a)

end Unconditional

end Ancilla

end PauliFrame
