/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Ancilla.ShorState
import FTQCLean.FT.HilbertMagicInjection

/-!
# Teleportation gadgets whose ancilla is a given vector

The teleportation gadget of a logical Clifford gate (Theorem 13.2), Knill error correction
(Section 12.4.1) and the gate teleportation of a gate of the third level of the Clifford
hierarchy (Protocol 13.1) are proved in `FTQCLean.FT.HilbertCliffordTeleport`,
`FTQCLean.FT.HilbertKnillCircuit` and `FTQCLean.FT.HilbertMagicInjection` for an ancilla that is
the ideal encoded state followed by a fault location on each qubit. Here the ancilla is any
vector within `s` Pauli errors of the ideal state (`PauliFrame.Ancilla.nearSpace`), whatever
produced it, and the gadget with `r` faults in its body has the properties of a gadget with
`s + r` faults.

* `teleBody`: the body of the teleportation circuit, a circuit with locations on three blocks.
* `teleVec`: the teleportation gadget with a given ancilla vector.
* `teleVec_hilbert_isGa`: Theorem 13.2 with a given ancilla.
* `teleVec_hilbert_isFTECH`: Knill error correction with a given Bell pair.
* `magicVec`, `magicVec_hilbert_isGa`: the gate teleportation of a gate of the third level with
  the two ancillas given.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 12.4.1 (Figure 12.13), Section 13.1.3 (Theorem 13.2, Figure 13.4), Section 13.2
(Protocol 13.1, Theorem 13.3), Definitions 10.9–10.11.
-/

open Matrix

namespace PauliFrame

namespace Ancilla

open PauliFrame.ECCircuit PauliFrame.AncCircuit

variable {ι κ' lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- The locations of the body of a teleportation circuit on the qubits `ι`: a transversal `CNOT`
from the data to the first ancilla block, the wait locations of the two measured blocks and the
correction of the output block. -/
abbrev BodyLoc (ι : Type*) := ι ⊕ (ι ⊕ (ι ⊕ ι))

/-- The qubits of the locations of the body of a teleportation circuit: the data is block `0`,
the ancilla the blocks `1` and `2`, and block `2` is the output. -/
def bodySupp : BodyLoc ι → Finset (Fin 3 × ι)
  | Sum.inl i => {(0, i), (1, i)}
  | Sum.inr (Sum.inl i) => {(0, i)}
  | Sum.inr (Sum.inr (Sum.inl i)) => {(1, i)}
  | Sum.inr (Sum.inr (Sum.inr i)) => {(2, i)}

/-- **The body of the teleportation circuit** of Theorem 13.2 for the Bell record `(mx | mz)`:
the transversal `CNOT` from the data to the first ancilla block and the Pauli correction
`teleCorr M δ w mx mz` of the output block, with their fault locations. Its value is an operator
on the three blocks. For `w` the identity it is the body of Knill error correction. -/
noncomputable def teleBody (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (mx mz : ι → F2) :
    LocGadget (Fin 3 × ι) (BodyLoc ι) (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) where
  supp := bodySupp
  eval := knillBody (Pauli.toMatrix (teleCorr M δ w mx mz))

/-- The Pauli branch of the teleportation circuit with a preparation circuit `Pb` is the body
applied to the data and the Pauli branch of the preparation, followed by the transversal
measurements. -/
theorem teleCircuit_pauliBranch {Lb : Type*} (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ))
    (mx mz : ι → F2) (Pf : KnillLoc ι Lb → Pauli (Fin 3 × ι)) :
    (teleCircuit M δ w Pb mx mz).pauliBranch Pf =
      contract (knillEquiv ι) mz mx *
        (teleBody M δ w mx mz).pauliBranch (fun l => Pf (Sum.inr l)) *
        embedLin (knillAnc Pb fun l => Pauli.toMatrix (Pf (Sum.inl l))) :=
  rfl

/-- **The teleportation gadget with a given ancilla** `Γ` on the blocks `1` and `2`, for the Bell
record `(mx | mz)`: the Kraus operator from the data block to the output block. -/
noncomputable def teleVec (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (Γ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2) :
    LocGadget (Fin 3 × ι) (BodyLoc ι) (Matrix (ι → F2) (ι → F2) ℂ) :=
  vecGadget Γ (teleBody M δ w mx mz) id (contract (knillEquiv ι) mz mx)

section Hilbert

variable [Fintype κ] [DecidableEq κ]

-- SKEL unit=g13.vector_ancilla size=M route=linear in Γ, faults of idealPrep, main teleCircuit
/-- **Theorem 13.2 with a given ancilla** (Section 13.1.3, Figure 13.4). Let `S` be a stabilizer
code of distance at least `2 t + 1` with generators `M`, a decoder `δ` correcting `t` errors and
a frame of least weight, and let `Ū` implement the logical gate `U_L` and act on the Pauli frame
by `w`. If the ancilla `Γ` is within `s` Pauli errors of `(I ⊗ Ū)|Φ̄⟩`, then for every Bell
record, every fault path `Φ` of the body and arbitrary Kraus operators at its locations, the
Kraus operator of the teleportation gadget satisfies the gate properties GPP and GCP for `U_L`
with `s + #Φ` faults. -/
theorem teleVec_hilbert_isGa {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat) (hd : S.DistGE (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    {Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ} (hΓ : Γ ∈ nearSpace (cliffordAncState S Ubar) s)
    (mx mz : ι → F2) {Φ : Finset (BodyLoc ι)} {A : BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (teleVec M δ w Γ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsGa F z t U_L ((teleVec M δ w Γ mx mz).krausOp K a) (s + Φ.card) := by
  sorry

-- SKEL unit=g13.vector_ancilla size=M route=same reduction with knillCircuit_hilbert_isFTECH
/-- **Knill error correction with a given Bell pair** (Section 12.4.1, Figure 12.13). Let `S` be
a stabilizer code of distance at least `2 t + 1` with generators `M`, a decoder `δ` correcting
`t` errors and a frame of least weight. If the ancilla `Γ` is within `s` Pauli errors of the
encoded Bell pair `|Φ̄⟩`, then for every Bell record, every fault path `Φ` of the body and
arbitrary Kraus operators at its locations, the Kraus operator of the Knill circuit satisfies
the error-correction properties ECRP and ECCP with `s + #Φ` faults. -/
theorem teleVec_hilbert_isFTECH {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ}
    (hΓ : Γ ∈ nearSpace (bellState S) s) (mx mz : ι → F2) {Φ : Finset (BodyLoc ι)}
    {A : BodyLoc ι → Type*} {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (teleVec M δ (AddMonoidHom.id _) Γ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((teleVec M δ (AddMonoidHom.id _) Γ mx mz).krausOp K a)
      (s + Φ.card) := by
  sorry

/-- **The gate teleportation of a gate of the third level with given ancillas** (Protocol 13.1
at the encoded level). The data is teleported through the ancilla `Γ` with no correction (record
`(mx | mz)`); then the Clifford correction `U P U†` for the logical Pauli operator `P` of the
decoded record is teleported through the ancilla `Γ'` (record `(mx' | mz')`). -/
noncomputable def magicVec {S : StabCode ι} (F : S.Frame lam κ)
    {U : Matrix.unitaryGroup (lam → F2) ℂ} (hU : U ∈ Clifford.hierarchy lam 3)
    (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2) (Γ Γ' : (Fin 2 × ι → F2) → ℂ)
    (mx mz mx' mz' : ι → F2) :
    LocGadget (Fin 3 × ι) (BodyLoc ι ⊕ BodyLoc ι) (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (teleVec M δ 0 Γ mx mz)
    (teleVec M δ (cliffordAction F.toLogicalFrame
      (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz))) Γ' mx' mz')

-- SKEL unit=g13.vector_ancilla size=L route=bilinear in Γ, Γ'; faults on idealPrep; magicCircuit
/-- **Protocol 13.1 with given ancillas** (the non-Clifford gate of Theorem 13.3). Let `S` be a
stabilizer code of distance at least `2 t + 1` with a frame of least weight and `U` a logical
gate of the third level of the Clifford hierarchy. If `Γ` is within `s` Pauli errors of the
magic ancilla `(I ⊗ Ū)|Φ̄⟩` and `Γ'` is within `s'` Pauli errors of the ancilla of the Clifford
correction for the first record, then for all records, every fault path `Φ` of the two bodies
and arbitrary Kraus operators at its locations, the Kraus operator of the gadget satisfies the
gate properties GPP and GCP for `U` with `s + s' + #Φ` faults. -/
theorem magicVec_hilbert_isGa (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {U : Matrix.unitaryGroup (lam → F2) ℂ} (hU : U ∈ Clifford.hierarchy lam 3)
    (mx mz mx' mz' : ι → F2) {Γ Γ' : (Fin 2 × ι → F2) → ℂ} {s s' : ℕ}
    (hΓ : Γ ∈ nearSpace (cliffordAncState S
      (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ))) s)
    (hΓ' : Γ' ∈ nearSpace (cliffordAncState S (encodedGate F z
      ((magicCorr hU (recordPauli F.toLogicalFrame (Subtype.val : S.hat → Symp ι F2)
        (minWeightSympDecoder Subtype.val) mx mz) : Matrix.unitaryGroup (lam → F2) ℂ) :
          Matrix (lam → F2) (lam → F2) ℂ))) s')
    {Φ : Finset (BodyLoc ι ⊕ BodyLoc ι)} {A : BodyLoc ι ⊕ BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (magicVec F hU (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      Γ Γ' mx mz mx' mz').IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsGa F z t (U : Matrix (lam → F2) (lam → F2) ℂ)
      ((magicVec F hU (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
        Γ Γ' mx mz mx' mz').krausOp K a) (s + s' + Φ.card) := by
  sorry

end Hilbert

end Ancilla

end PauliFrame
