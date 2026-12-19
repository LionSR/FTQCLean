import FTQCLean.FT.Ancilla.VectorAncilla
import FTQCLean.FT.Magic133.VerShorState
import FTQCSkel.FT.Magic133Det.Selection

/-!
# Teleportation with a correction selected by a cat state (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.1.3 (Protocol 13.1,
Theorem 13.2) and §13.3 (Lemma 13.5). The data is teleported through the ancilla selected in
`FTQCSkel.FT.Magic133Det.Selection` by the ordinary, uncontrolled circuit: transversal `CNOT`,
Bell measurement with record `(mx | mz)`, classical decoding. The record does not depend on the
cat value, so no coherent classical processing is needed. Only the Pauli correction depends on
the cat value `a`: at the qubit `i` of the output block, the factor at `i` of the decoded record
for `a = 0` and of its image under the frame action of `Ū` for `a = 1`; one more location
carries the phase `φ^a` that makes the two fault-free circuits agree up to `Ū^a`.

For each cat value the circuit is the teleportation circuit of `PauliFrame.Ancilla.teleVec`
for `Ū^a`, with faults at the faulty locations, so Theorem 13.2 with a given ancilla
(`PauliFrame.Ancilla.teleVec_hilbert_isGa`) applies to both.

Unit `g13.td_tele`.
-/

open Finset Matrix

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla

variable {ι κ' lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- The operators on the data block `0` and the two ancilla blocks `1` and `2`. -/
abbrev Op3 (ι : Type) [Fintype ι] [DecidableEq ι] : Type :=
  Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ

/-- The locations of the teleportation that do not depend on the cat value: the transversal
`CNOT` and the wait locations of the two measured blocks. -/
abbrev TeleLoc (ι : Type) : Type := ι ⊕ (ι ⊕ ι)

/-- The locations of the correction: one for each qubit of the output block, and the phase. -/
abbrev CorrLoc (ι : Type) : Type := ι ⊕ Unit

/-- A location of the teleportation as a location of the body of `teleVec`. -/
def teleLocEmb : TeleLoc ι → BodyLoc ι :=
  Sum.elim Sum.inl (Sum.elim (fun i => Sum.inr (Sum.inl i)) fun i => Sum.inr (Sum.inr (Sum.inl i)))

/-- The part of the teleportation before the correction, with the operators `Nb` at its
locations. -/
noncomputable def bodyOp (Nb : TeleLoc ι → Op3 ι) : Op3 ι :=
  knillBody 1 (Sum.elim (fun i => Nb (Sum.inl i)) (Sum.elim (fun i => Nb (Sum.inr (Sum.inl i)))
    (Sum.elim (fun i => Nb (Sum.inr (Sum.inr i))) fun _ => 1)))

/-- The frame action selected by the cat value: the identity for `a = 0`, `w` for `a = 1`. -/
def selAction (w : Symp ι F2 →+ Symp ι F2) (a : ZMod 2) : Symp ι F2 →+ Symp ι F2 :=
  if a = 0 then AddMonoidHom.id _ else w

/-- The gate of a correction location selected by the cat value `a`: the factor at the qubit
`i` of the output block of the Pauli correction for the action `selAction w a`, or the phase
`φ^a`. -/
noncomputable def corrGate (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (φ : ℂ) (mx mz : ι → F2) (p : CorrLoc ι) (a : ZMod 2) :
    Op3 ι :=
  Sum.elim (fun i => Pauli.toMatrix (siteP (teleCorr M δ (selAction w a) mx mz) (2, i)))
    (fun _ => if a = 0 then 1 else φ • 1) p

/-- The operators allowed at a faulty correction location: any operator on its qubit of the
output block; the phase location carries a scalar. -/
def corrLoc (p : CorrLoc ι) : Submodule ℂ (Op3 ι) :=
  Sum.elim (fun i => Subalgebra.toSubmodule
    (supportedOperators (fun _ : Fin 3 × ι => F2) {((2 : Fin 3), i)}).toSubalgebra)
    (fun _ => Submodule.span ℂ {1}) p

/-- **The teleportation as a bilinear function of the ancilla and of the correction**: the
ancilla, the body with the operators `Nb`, the correction `R`, and the Bell measurement with
record `(mx | mz)`. -/
noncomputable def teleBil (mx mz : ι → F2) (Nb : TeleLoc ι → Op3 ι) :
    ((Fin 2 × ι → F2) → ℂ) →ₗ[ℂ] Op3 ι →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ :=
  (circBil (contract (knillEquiv ι) mz mx)).compl₂ (LinearMap.mulRight ℂ (bodyOp Nb))

/-- The body operators `Nb` are faults on the fault path `Φ`: on `Φ` an operator of the qubits
of its location, off `Φ` a scalar. -/
def IsBodyFault (Φ : Finset (TeleLoc ι)) (Nb : TeleLoc ι → Op3 ι) : Prop :=
  (∀ l ∈ Φ, (Nb l).IsSupportedOn (bodySupp (teleLocEmb l))) ∧ ∀ l ∉ Φ, ∃ c : ℂ, Nb l = c • 1

theorem teleBil_apply (mx mz : ι → F2) (Nb : TeleLoc ι → Op3 ι) (Γ : (Fin 2 × ι → F2) → ℂ)
    (R : Op3 ι) :
    teleBil mx mz Nb Γ R = contract (knillEquiv ι) mz mx * (R * bodyOp Nb) * embedLin Γ :=
  rfl

-- SKEL unit=g13.td_tele size=S route=supportedOperators contains Paulis of that support; span
/-- Every selected correction gate is an operator of its location. -/
theorem corrGate_mem_corrLoc (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (φ : ℂ) (mx mz : ι → F2) (p : CorrLoc ι) (a : ZMod 2) :
    corrGate M δ w φ mx mz p a ∈ corrLoc p := by
  sorry

-- SKEL unit=g13.td_tele size=M route=exists_toMatrix_eq_smul_lprod_siteP; sites commute
/-- **The correction with faults is the Pauli correction with faults**: the product of the
operators of the correction locations, those of `A` arbitrary, is a multiple (the phase and the
phases of the factors) of a product of operators on the qubits of `A` of the output block times
the Pauli correction. -/
theorem exists_prodML_corr_eq (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (φ : ℂ) (mx mz : ι → F2) (a : ZMod 2)
    {A : Finset (CorrLoc ι)} {R : CorrLoc ι → Op3 ι}
    (hR : ∀ p ∉ A, R p = corrGate M δ w φ mx mz p a) (hRA : ∀ p ∈ A, R p ∈ corrLoc p) :
    ∃ (c : ℂ) (N : ι → Op3 ι),
      (∀ i, Sum.inl i ∈ A → (N i).IsSupportedOn {((2 : Fin 3), i)}) ∧
      (∀ i, Sum.inl i ∉ A → N i = 1) ∧
      prodML (CorrLoc ι) (Op3 ι) R =
        c • (prodML ι (Op3 ι) N * Pauli.toMatrix (teleCorr M δ (selAction w a) mx mz)) := by
  sorry

variable [Fintype κ] [DecidableEq κ]

-- SKEL unit=g13.td_tele size=M route=exists_prodML_corr_eq, then teleVec_hilbert_isGa per a
/-- **Theorem 13.2 for the teleportation with a selected correction.** Let `Ū` implement the
logical involution `U_L` and act on the Pauli frame by `w`. For the cat value `a`, with an
ancilla within `s` Pauli errors of the ancilla of `Ū^a`, faults of the body on `Φ` and arbitrary
operators of the correction locations `A` in place of the selected gates, the circuit satisfies
the gate properties for `U_L^a` with `s + #Φ + #A` faults. -/
theorem teleBil_isGa {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat) (hd : S.DistGE (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L) (φ : ℂ) (mx mz : ι → F2)
    (a : ZMod 2) {Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ} (hΓ : Γ ∈ nearSpace (selAnc S Ubar a) s)
    {Φ : Finset (TeleLoc ι)} {Nb : TeleLoc ι → Op3 ι} (hNb : IsBodyFault Φ Nb)
    {A : Finset (CorrLoc ι)} {R : CorrLoc ι → Op3 ι}
    (hR : ∀ p ∉ A, R p = corrGate M δ w φ mx mz p a) (hRA : ∀ p ∈ A, R p ∈ corrLoc p) :
    Gadget.IsGa F z t (if a = 0 then 1 else U_L)
      (teleBil mx mz Nb Γ (prodML (CorrLoc ι) (Op3 ι) R)) (s + Φ.card + A.card) := by
  sorry

omit [Fintype κ] [DecidableEq κ] in
-- SKEL unit=g13.td_tele size=L route=fault-free teleportation is a multiple of Ū^a on the code
/-- **The phase of the selected correction**: for every Bell record there is a phase `φ` with
which the two fault-free circuits act on the code as the same multiple of the identity and of
`U_L`. The multiple is the amplitude of the Bell record, which does not depend on the gate. -/
theorem exists_corrPhase {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (hUU : U_L ∈ Matrix.unitaryGroup (lam → F2) ℂ) (mx mz : ι → F2) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∃ c : ℂ, ∀ a : ZMod 2,
      teleBil mx mz (fun _ => 1) (selAnc S Ubar a)
          (prodML (CorrLoc ι) (Op3 ι) fun p => corrGate M δ w φ mx mz p a) *
        F.encoderMatrix z = c • (F.encoderMatrix z * if a = 0 then 1 else U_L) := by
  sorry

end Magic133Det
