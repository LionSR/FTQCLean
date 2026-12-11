/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertCliffordTeleport
import FTQCLean.FT.HilbertShorEC

/-!
# Knill error correction as code conversion, as a Hilbert-space circuit

The footnote of Gottesman's Section 12.4.1: "the second block doesn't need to be in the same
code. If it is encoded in a different code, then Knill EC combines error correction with a code
conversion gadget changing the way the data is encoded." `FTQCLean.FT.HilbertKnillCircuit`
proves this in the Pauli-frame model (`PauliFrame.knillConv_isFTConv`), and
`FTQCLean.FT.GeneralCode.Protocol` defines fault-tolerant code switching in Hilbert space
(`QCode.IdealDecoder.IsFTConv`) but only shows that the ideal switch has it. This file builds the
Knill conversion circuit across two stabilizer codes on different numbers of qubits as a concrete
circuit with locations in Hilbert space, proves that its Pauli branches realize the frame gadget
`PauliFrame.knillConv`, and deduces the Hilbert ECRP and ECCP of code switching under arbitrary
CP faults.

## The model

* **Register.** `ι ⊕ (ι ⊕ ι₂)`: the data block (`inl`, code `S` on the qubits `ι`), the first
  Bell block (`inr ∘ inl`, code `S`) and the second Bell block (`inr ∘ inr`, code `S₂` on the
  qubits `ι₂`), the output.
* **The ancilla** across the two codes is the vectorized operator `switchState A`,
  `Γ_A(a, c) = A(c, a)`, of an operator `A` from the first block to the second. For the
  operator `Ū = enc₂ enc₁†` of two frames with the same logical qubits it is the encoded Bell pair
  `∑_j |j̄⟩₁^* ⊗ |j̄⟩₂` (unnormalized) across the codes. `ImplementsMap S S₂ Ū L` says that `Ū`
  maps the code space of `S` into that of `S₂` and conjugates the Pauli operator of every
  normalizer element `v` of `S` into that of `L v` on the code space; the frames induce such a
  logical correspondence (`frameLogicalMap`, `implementsMap_switch`). A preparation circuit of
  the ancilla is a `LocGadget (ι ⊕ ι₂) Lb _` whose Pauli branches realize a frame preparation
  gadget of two codes (`RealizesTwoCodePrep`); the ideal preparation followed by a fault location
  on each qubit meets it (`idealPrep_realizesTwoCodePrep`).
* **The circuit** (`convCircuit`): the ancilla preparation, a transversal `CNOT` from the data to
  the first Bell block (`cnotM`), the transversal `X` measurement of the data (record `mz`) and
  `Z` measurement of the first Bell block (record `mx`) (`contr`), and the transversal Pauli
  correction `L (m + δ (syn M m))` of the output block. Every gate, measurement and correction,
  and every location of the ancilla preparation, carries an arbitrary fault operator.
* **Teleportation across codes** (`conv_contract_ideal`): the ideal circuit maps `ψ` to
  `2^{-n/2} A X^{mx} Z^{mz} ψ`.
* **The Hilbert properties.** A frame realization (`RealizesConv`) gives the ECRP into the second
  code and the ECCP of code switching (`RealizesConv.isFTConv`), through the decoders of two
  frames with the same logical qubits.

## Main statements

* `PauliFrame.ConvCircuit.cnotM_mulVec_toMatrix`, `contr_mulVec_toMatrix`,
  `conv_contract_ideal`, `conv_chain`: Pauli operators through the circuit.
* `PauliFrame.ConvCircuit.knillConv_out_convFaults`: the frame of a Pauli branch is the frame of
  the frame gadget, up to the stabilizer `L (δ 0)`.
* `PauliFrame.ConvCircuit.convCircuit_realizesConv`: the Pauli branches of the circuit realize
  `PauliFrame.knillConv` with as many faults as faulty locations.
* `PauliFrame.ConvCircuit.RealizesConv.isFTConv`: a realization of a frame code-conversion
  gadget with the frame ECRP and ECCP is a Hilbert code-switching branch
  (`QCode.IdealDecoder.IsFTConv`).
* `PauliFrame.ConvCircuit.convCircuit_isFTConv` (**Knill code conversion in Hilbert space**,
  arbitrary CP faults at every location of a fault path, any ancilla preparation realizing a frame
  gadget with PPP and PCP).
* `PauliFrame.ConvCircuit.convCircuit_ideal_isFTConv` (**unconditional**): for every two
  stabilizer codes of distance at least `2 t + 1` on any qubits and every two frames of least
  weight with the same logical qubits, the Knill circuit with the encoded Bell pair across the
  codes from its ideal preparation with a fault location on each qubit, the minimum-weight decoder
  of the first code and the correction mapped by the logical correspondence of the frames, is a
  fault-tolerant code switch from the first code to the second.
* `PauliFrame.ConvCircuit.knillSwitch`: the circuit as a `QCode.CodeSwitch` gadget of
  Definition 10.5.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 12.4.1 (Figure 12.13 and its footnote), Definition 10.5, Definitions 10.17 and 10.18,
Corollary 10.2.
-/

open Finset Matrix

namespace PauliFrame

namespace ConvCircuit

open ECCircuit AncCircuit

/-! ### The transversal `CNOT` from the data to the first Bell block -/

section Cnot

variable {ι ι₂ : Type*}

/-- The basis-state map of the transversal `CNOT` from the data block to the first Bell block of
the register `ι ⊕ (ι ⊕ ι₂)`: the bits of the first Bell block are increased by those of the
data. -/
def xcnot (t : ι ⊕ (ι ⊕ ι₂) → F2) : ι ⊕ (ι ⊕ ι₂) → F2 :=
  Sum.elim (fun i => t (Sum.inl i))
    (Sum.elim (fun i => t (Sum.inr (Sum.inl i)) + t (Sum.inl i)) fun j => t (Sum.inr (Sum.inr j)))

/-- The map of `Z` parts under the transversal `CNOT`: the `Z` parts of the data are increased by
those of the first Bell block. -/
def zcnot (z : ι ⊕ (ι ⊕ ι₂) → F2) : ι ⊕ (ι ⊕ ι₂) → F2 :=
  Sum.elim (fun i => z (Sum.inl i) + z (Sum.inr (Sum.inl i)))
    (Sum.elim (fun i => z (Sum.inr (Sum.inl i))) fun j => z (Sum.inr (Sum.inr j)))

theorem xcnot_add (s t : ι ⊕ (ι ⊕ ι₂) → F2) : xcnot (s + t) = xcnot s + xcnot t := by
  funext q
  rcases q with i | i | j <;> simp [xcnot, add_add_add_comm]

theorem xcnot_xcnot (t : ι ⊕ (ι ⊕ ι₂) → F2) : xcnot (xcnot t) = t := by
  funext q
  rcases q with i | i | j <;> simp [xcnot, add_assoc, f2_add_self]

theorem zcnot_dotProduct [Fintype ι] [Fintype ι₂] (z u : ι ⊕ (ι ⊕ ι₂) → F2) :
    zcnot z ⬝ᵥ u = z ⬝ᵥ xcnot u := by
  simp only [dotProduct, Fintype.sum_sum_type, zcnot, xcnot, Sum.elim_inl, Sum.elim_inr, add_mul,
    mul_add, Finset.sum_add_distrib]
  ring

variable [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]

/-- The matrix of the transversal `CNOT` from the data block to the first Bell block. -/
noncomputable def cnotM : Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ xcnot)

theorem cnotM_mulVec (f : (ι ⊕ (ι ⊕ ι₂) → F2) → ℂ) : cnotM *ᵥ f = f ∘ xcnot := by
  rw [cnotM, LinearMap.toMatrix'_mulVec]
  rfl

/-- The conjugate of a Pauli operator by the transversal `CNOT`. -/
def cnotC (P : Pauli (ι ⊕ (ι ⊕ ι₂))) : Pauli (ι ⊕ (ι ⊕ ι₂)) :=
  ⟨xcnot P.x, zcnot P.z, P.phase⟩

/-- **Pushing a Pauli operator through the transversal `CNOT`**: `U P = (U P U†) U`. -/
theorem cnotM_mulVec_toMatrix (P : Pauli (ι ⊕ (ι ⊕ ι₂))) (f : (ι ⊕ (ι ⊕ ι₂) → F2) → ℂ) :
    cnotM *ᵥ (Pauli.toMatrix P *ᵥ f) = Pauli.toMatrix (cnotC P) *ᵥ (cnotM *ᵥ f) := by
  funext s
  rw [cnotM_mulVec, cnotM_mulVec, Function.comp_apply, toMatrix_mulVec_apply,
    toMatrix_mulVec_apply, Function.comp_apply]
  have h1 : xcnot (s + xcnot P.x) = xcnot s + P.x := by
    rw [xcnot_add, xcnot_xcnot]
  change _ = Pauli.phaseChar P.phase * sgn (zcnot P.z ⬝ᵥ (s + xcnot P.x)) *
    f (xcnot (s + xcnot P.x))
  rw [h1, zcnot_dotProduct, h1]

end Cnot

/-! ### The transversal Bell measurement, keeping the second Bell block -/

section Contract

variable {ι ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]

/-- **The transversal measurement of the data and the first Bell block**, as a linear map to the
states of the second Bell block: the data is measured in the `X` basis with the record `mX`, the
first Bell block in the `Z` basis with the record `mZ`. -/
noncomputable def contrLin (mX mZ : ι → F2) :
    ((ι ⊕ (ι ⊕ ι₂) → F2) → ℂ) →ₗ[ℂ] ((ι₂ → F2) → ℂ) where
  toFun Ψ d := ∑ a, hadRow mX a * Ψ (Sum.elim a (Sum.elim mZ d))
  map_add' Ψ Ψ' := by
    funext d
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Ψ := by
    funext d
    simp [Finset.mul_sum, mul_left_comm]

/-- The Kraus operator of the transversal measurement with the records `mX`, `mZ`. -/
noncomputable def contr (mX mZ : ι → F2) : Matrix (ι₂ → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ :=
  LinearMap.toMatrix' (contrLin mX mZ)

theorem contr_mulVec (mX mZ : ι → F2) (Ψ : (ι ⊕ (ι ⊕ ι₂) → F2) → ℂ) (d : ι₂ → F2) :
    (contr mX mZ *ᵥ Ψ) d = ∑ a, hadRow mX a * Ψ (Sum.elim a (Sum.elim mZ d)) := by
  rw [contr, LinearMap.toMatrix'_mulVec]
  rfl

/-- The output block of a Pauli operator of the register, as a symplectic vector. -/
def outSymp (P : Pauli (ι ⊕ (ι ⊕ ι₂))) : Symp ι₂ F2 :=
  Symp.mk (fun j => P.x (Sum.inr (Sum.inr j))) (fun j => P.z (Sum.inr (Sum.inr j)))

/-- **Pauli operators before the transversal measurement.** A Pauli operator `P` applied before
the measurement shifts the `X`-basis record by the `Z` part of `P` on the data and the `Z`-basis
record by the `X` part of `P` on the first Bell block, multiplies the amplitude by a sign
independent of the state, and acts on the output block by its part there (without phase). -/
theorem contr_mulVec_toMatrix (mX mZ : ι → F2) (P : Pauli (ι ⊕ (ι ⊕ ι₂)))
    (Ψ : (ι ⊕ (ι ⊕ ι₂) → F2) → ℂ) :
    contr mX mZ *ᵥ (Pauli.toMatrix P *ᵥ Ψ) =
      (Pauli.phaseChar P.phase * sgn (mX ⬝ᵥ fun i => P.x (Sum.inl i)) *
          sgn ((fun i => P.z (Sum.inr (Sum.inl i))) ⬝ᵥ
            (mZ + fun i => P.x (Sum.inr (Sum.inl i))))) •
        (Pauli.toMatrix (GenPauli.ofSymp (outSymp P)) *ᵥ
          (contr (mX + fun i => P.z (Sum.inl i)) (mZ + fun i => P.x (Sum.inr (Sum.inl i))) *ᵥ
            Ψ)) := by
  funext d
  set xD : ι → F2 := fun i => P.x (Sum.inl i)
  set x1 : ι → F2 := fun i => P.x (Sum.inr (Sum.inl i))
  set x2 : ι₂ → F2 := fun j => P.x (Sum.inr (Sum.inr j))
  set zD : ι → F2 := fun i => P.z (Sum.inl i)
  set z1 : ι → F2 := fun i => P.z (Sum.inr (Sum.inl i))
  set z2 : ι₂ → F2 := fun j => P.z (Sum.inr (Sum.inr j))
  have hx : P.x = Sum.elim xD (Sum.elim x1 x2) := by
    funext q
    rcases q with i | i | j <;> rfl
  have hz : P.z = Sum.elim zD (Sum.elim z1 z2) := by
    funext q
    rcases q with i | i | j <;> rfl
  have hsum : ∀ (a : ι → F2) (b : ι → F2) (c : ι₂ → F2) (a' : ι → F2) (b' : ι → F2)
      (c' : ι₂ → F2), Sum.elim a (Sum.elim b c) + Sum.elim a' (Sum.elim b' c') =
        Sum.elim (a + a') (Sum.elim (b + b') (c + c')) := by
    intro a b c a' b' c'
    funext q
    rcases q with i | i | j <;> rfl
  have hdot : ∀ (a : ι → F2) (b : ι → F2) (c : ι₂ → F2) (a' : ι → F2) (b' : ι → F2)
      (c' : ι₂ → F2), Sum.elim a (Sum.elim b c) ⬝ᵥ Sum.elim a' (Sum.elim b' c') =
        a ⬝ᵥ a' + b ⬝ᵥ b' + c ⬝ᵥ c' := by
    intro a b c a' b' c'
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rw [Pi.smul_apply, toMatrix_mulVec_apply, contr_mulVec, contr_mulVec, smul_eq_mul]
  simp only [toMatrix_mulVec_apply]
  rw [← Equiv.sum_comp (Equiv.addRight xD), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.coe_addRight, GenPauli.ofSymp_phase, GenPauli.ofSymp_x, GenPauli.ofSymp_z,
    AddChar.map_zero_eq_one, one_mul]
  rw [hx, hz, hsum, hdot, add_assoc a xD xD, f2_add_self, add_zero, sgn_add, sgn_add,
    hadRow_add_right, hadRow_add_left]
  have e1 : Symp.x (outSymp P) = x2 := rfl
  have e2 : Symp.z (outSymp P) = z2 := rfl
  rw [e1, e2]
  ring

end Contract

/-! ### Teleportation across two codes -/

section Ideal

variable {ι ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]

/-- **The vectorized operator** `Γ_A(a, c) = A(c, a)` of an operator `A` from the first block
(qubits `ι`) to the second (qubits `ι₂`), as a state of the two Bell blocks `ι ⊕ ι₂`. -/
noncomputable def switchState (A : Matrix (ι₂ → F2) (ι → F2) ℂ) : (ι ⊕ ι₂ → F2) → ℂ :=
  fun u => A (fun j => u (Sum.inr j)) (fun i => u (Sum.inl i))

/-- **Teleportation across two codes.** After the transversal `CNOT` from the data to the first
block of `Γ_A`, the transversal `X` measurement of the data with record `mz` and the transversal
`Z` measurement of the first Bell block with record `mx` leave the second block in the state
`2^{-n/2} A X^{mx} Z^{mz} ψ`. -/
theorem conv_contract_ideal (A : Matrix (ι₂ → F2) (ι → F2) ℂ) (mz mx : ι → F2)
    (ψ : (ι → F2) → ℂ) :
    contr mz mx *ᵥ (cnotM *ᵥ tensor (Equiv.refl (ι ⊕ (ι ⊕ ι₂))) ψ (switchState A)) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι) •
        (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk mx mz)) *ᵥ ψ)) := by
  funext c
  rw [contr_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight mx)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [cnotM_mulVec, Function.comp_apply, toMatrix_mulVec_apply]
  simp only [tensor, switchState, xcnot, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, hadRow,
    Equiv.coe_addRight, GenPauli.ofSymp_phase, GenPauli.ofSymp_x, GenPauli.ofSymp_z, Symp.x_mk,
    Symp.z_mk, AddChar.map_zero_eq_one, one_mul, add_assoc, f2_add_self, add_zero]
  have e : (fun i => mx i + d i) = d + mx := by
    funext i
    simp [add_comm]
  rw [e]
  ring

/-- The total Pauli operator of a Pauli branch of the conversion circuit, pushed through the
transversal `CNOT` to the final measurements. -/
def convTotal (G Mx Mz Cf R : Pauli (ι ⊕ (ι ⊕ ι₂))) (E : Pauli ι) (a₁ : Symp ι F2)
    (a₂ : Symp ι₂ F2) : Pauli (ι ⊕ (ι ⊕ ι₂)) :=
  Cf * (R * (Mz * (Mx * (G * cnotC (glueP (Equiv.refl (ι ⊕ (ι ⊕ ι₂))) E
    (glueP (Equiv.refl (ι ⊕ ι₂)) (GenPauli.ofSymp a₁) (GenPauli.ofSymp a₂)))))))

/-- The Bell record shifted by a total Pauli operator: the ideal record of the branch. -/
def convRecord (mx mz : ι → F2) (P : Pauli (ι ⊕ (ι ⊕ ι₂))) : Symp ι F2 :=
  Symp.mk (mx + fun i => P.x (Sum.inr (Sum.inl i))) (mz + fun i => P.z (Sum.inl i))

/-- The amplitude of a Pauli branch of the conversion circuit with total Pauli operator `P`. -/
noncomputable def convAmp (mx mz : ι → F2) (P : Pauli (ι ⊕ (ι ⊕ ι₂))) : ℂ :=
  Pauli.phaseChar P.phase * sgn (mz ⬝ᵥ fun i => P.x (Sum.inl i)) *
    sgn ((fun i => P.z (Sum.inr (Sum.inl i))) ⬝ᵥ (mx + fun i => P.x (Sum.inr (Sum.inl i)))) *
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι

/-- **The conversion circuit on a Pauli branch, in Hilbert space.** With the ancilla `Γ_A`
carrying the frames `a₁`, `a₂` and the layers of Pauli faults, the circuit maps `E χ` to an
amplitude times the output block part of the total Pauli operator applied to `A X^{ρx} Z^{ρz} χ`,
where `ρ = (ρx | ρz)` is the shifted Bell record. -/
theorem conv_chain (A : Matrix (ι₂ → F2) (ι → F2) ℂ) (mx mz : ι → F2)
    (G Mx Mz Cf R : Pauli (ι ⊕ (ι ⊕ ι₂))) (E : Pauli ι) (a₁ : Symp ι F2) (a₂ : Symp ι₂ F2)
    (χ : (ι → F2) → ℂ) :
    contr mz mx *ᵥ (Pauli.toMatrix Cf *ᵥ (Pauli.toMatrix R *ᵥ (Pauli.toMatrix Mz *ᵥ
      (Pauli.toMatrix Mx *ᵥ (Pauli.toMatrix G *ᵥ (cnotM *ᵥ
        tensor (Equiv.refl (ι ⊕ (ι ⊕ ι₂))) (Pauli.toMatrix E *ᵥ χ)
          (Pauli.toMatrix (glueP (Equiv.refl (ι ⊕ ι₂)) (GenPauli.ofSymp a₁)
            (GenPauli.ofSymp a₂)) *ᵥ switchState A))))))) =
      convAmp mx mz (convTotal G Mx Mz Cf R E a₁ a₂) •
        (Pauli.toMatrix (GenPauli.ofSymp (outSymp (convTotal G Mx Mz Cf R E a₁ a₂))) *ᵥ
          (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp
            (convRecord mx mz (convTotal G Mx Mz Cf R E a₁ a₂))) *ᵥ χ))) := by
  rw [toMatrix_glueP_mulVec_tensor (Equiv.refl (ι ⊕ (ι ⊕ ι₂))) _ (by simp [glueP])]
  simp only [cnotM_mulVec_toMatrix, toMatrix_mulVec_toMatrix]
  rw [contr_mulVec_toMatrix, conv_contract_ideal, Matrix.mulVec_smul, smul_smul]
  rfl

end Ideal

/-! ### The conversion circuit -/

section Circuit

variable {ι ι₂ Lb κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]

/-- The locations of the Knill conversion circuit: those of the preparation of the Bell pair
across the codes, then one location on each site for the transversal `CNOT`, the `X` measurement
of the data, the `Z` measurement of the first Bell block, and one location on each qubit of the
output block for the final correction. -/
abbrev ConvLoc (ι ι₂ Lb : Type*) := Lb ⊕ (ι ⊕ (ι ⊕ (ι ⊕ ι₂)))

/-- The qubits of the locations of the conversion circuit. -/
def convSupp (Pb : LocGadget (ι ⊕ ι₂) Lb ((ι ⊕ ι₂ → F2) → ℂ)) :
    ConvLoc ι ι₂ Lb → Finset (ι ⊕ (ι ⊕ ι₂))
  | Sum.inl l => (Pb.supp l).image Sum.inr
  | Sum.inr (Sum.inl i) => {Sum.inl i, Sum.inr (Sum.inl i)}
  | Sum.inr (Sum.inr (Sum.inl i)) => {Sum.inl i}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => {Sum.inr (Sum.inl i)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => {Sum.inr (Sum.inr j)}

/-- The ancilla of the conversion circuit: the output of the Bell-pair preparation circuit on the
two Bell blocks. -/
noncomputable def convAnc (Pb : LocGadget (ι ⊕ ι₂) Lb ((ι ⊕ ι₂ → F2) → ℂ)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Lb => Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ)
      ((ι ⊕ ι₂ → F2) → ℂ) :=
  Pb.eval.compLinearMap fun _ => restrictLin Sum.inr

/-- The operator of the conversion circuit between the Bell-pair preparation and the final
measurements: the transversal `CNOT`, its faults, the faults of the two measurements, the
correction `R` of the output block and its faults. -/
noncomputable def convBody (R : Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι ⊕ (ι ⊕ (ι ⊕ ι₂)) =>
      Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ)
      (Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ) :=
  mlSumElim seqBilQ (layerQ (L := ι) cnotM) (mlSumElim seqBilQ (layerQ (L := ι) 1)
    (mlSumElim seqBilQ (layerQ (L := ι) 1) (layerQ (L := ι₂) R)))

/-- **The input of the conversion circuit**: the matrix of `ψ ↦ ψ ⊗ Γ`, linear in `Γ`. -/
noncomputable def convEmbed :
    ((ι ⊕ ι₂ → F2) → ℂ) →ₗ[ℂ] Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι → F2) ℂ where
  toFun Γ := Matrix.of fun t d =>
    if (fun i => t (Sum.inl i)) = d then Γ (fun p => t (Sum.inr p)) else 0
  map_add' Γ Γ' := by
    ext t d
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c Γ := by
    ext t d
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype ι₂] [DecidableEq ι₂] in
theorem convEmbed_mulVec (Γ : (ι ⊕ ι₂ → F2) → ℂ) (ψ : (ι → F2) → ℂ) :
    convEmbed Γ *ᵥ ψ = tensor (Equiv.refl (ι ⊕ (ι ⊕ ι₂))) ψ Γ := by
  funext t
  simp only [Matrix.mulVec, dotProduct, convEmbed, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tensor,
    Equiv.refl_apply]
  ring

/-- The bilinear map `(Γ, M) ↦ K M (· ⊗ Γ)`. -/
noncomputable def convBil (K : Matrix (ι₂ → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ) :
    ((ι ⊕ ι₂ → F2) → ℂ) →ₗ[ℂ] Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ →ₗ[ℂ]
      Matrix (ι₂ → F2) (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun Γ M => K * M * convEmbed Γ)
    (fun Γ Γ' M => by rw [map_add, Matrix.mul_add])
    (fun c Γ M => by rw [map_smul, Matrix.mul_smul])
    (fun Γ M M' => by rw [Matrix.mul_add, Matrix.add_mul])
    (fun c Γ M => by rw [Matrix.mul_smul, Matrix.smul_mul])

/-- The Pauli operator with symplectic vector `v` on the output block (trivial phase). -/
def outPauli (v : Symp ι₂ F2) : Pauli (ι ⊕ (ι ⊕ ι₂)) :=
  ⟨Sum.elim 0 (Sum.elim 0 (Symp.x v)), Sum.elim 0 (Sum.elim 0 (Symp.z v)), 0⟩

/-- The Pauli correction of the conversion for the Bell record `m = (mx | mz)`, on the output
block: the decoded Bell record of the first code, mapped to the second code by `Lm`. -/
def convCorr (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (Lm : Symp ι F2 →ₗ[F2] Symp ι₂ F2) (mx mz : ι → F2) : Pauli (ι ⊕ (ι ⊕ ι₂)) :=
  outPauli (Lm (Symp.mk mx mz + δ (syn M (Symp.mk mx mz))))

/-- **The Knill conversion circuit in Hilbert space** for the Bell record `(mx | mz)` (Gottesman,
Section 12.4.1, Figure 12.13 and its footnote). The data, in the first code, is on the block
`inl`; the preparation circuit `Pb` produces the Bell pair across the codes on the blocks
`inr ∘ inl` (first code) and `inr ∘ inr` (second code); a transversal `CNOT` from the data to the
first Bell block, the transversal `X` measurement of the data (record `mz`) and the transversal
`Z` measurement of the first Bell block (record `mx`) form the transversal Bell measurement; the
Pauli correction `convCorr M δ Lm mx mz` is applied to the second Bell block, the output. The
value is the Kraus operator of the noisy gadget for the record, from the data block (qubits `ι`)
to the output block (qubits `ι₂`). -/
noncomputable def convCircuit (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (Lm : Symp ι F2 →ₗ[F2] Symp ι₂ F2) (Pb : LocGadget (ι ⊕ ι₂) Lb ((ι ⊕ ι₂ → F2) → ℂ))
    (mx mz : ι → F2) :
    LocGadget (ι ⊕ (ι ⊕ ι₂)) (ConvLoc ι ι₂ Lb) (Matrix (ι₂ → F2) (ι → F2) ℂ) where
  supp := convSupp Pb
  eval := mlSumElim (convBil (contr mz mx)) (convAnc Pb)
    (convBody (Pauli.toMatrix (convCorr M δ Lm mx mz)))

theorem convBody_pauli (R : Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ)
    (P : ι ⊕ (ι ⊕ (ι ⊕ ι₂)) → Pauli (ι ⊕ (ι ⊕ ι₂))) :
    convBody R (fun l => Pauli.toMatrix (P l)) =
      Pauli.toMatrix (lprod fun j => P (Sum.inr (Sum.inr (Sum.inr j)))) * R *
        (Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inr (Sum.inl i)))) * 1) *
        (Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inl i))) * 1) *
        (Pauli.toMatrix (lprod fun i => P (Sum.inl i)) * cnotM) := by
  simp only [convBody, mlSumElim_apply, seqBilQ, LinearMap.flip_apply, LinearMap.mul_apply',
    layerQ_pauli]

omit [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂] in
/-- The number of locations of a fault path of the conversion circuit is the sum over its five
kinds of locations. -/
theorem card_convLoc (Φ : Finset (ConvLoc ι ι₂ Lb)) :
    Φ.card = Φ.toLeft.card + Φ.toRight.toLeft.card + Φ.toRight.toRight.toLeft.card +
      Φ.toRight.toRight.toRight.toLeft.card + Φ.toRight.toRight.toRight.toRight.card := by
  have h1 := Φ.card_toLeft_add_card_toRight
  have h2 := Φ.toRight.card_toLeft_add_card_toRight
  have h3 := Φ.toRight.toRight.card_toLeft_add_card_toRight
  have h4 := Φ.toRight.toRight.toRight.card_toLeft_add_card_toRight
  omega

end Circuit

/-! ### Layers of faults -/

section Layers

variable {L Q : Type*} [Fintype L] [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- The product of a layer of Pauli faults vanishes on every qubit outside the qubits of the
faulty locations. -/
theorem lprod_eq_zero_of {P : L → Pauli Q} {Φ' : Finset L} {supp : L → Finset Q}
    (h1 : ∀ l ∈ Φ', (P l).support ⊆ supp l) (h2 : ∀ l ∉ Φ', P l = 1) {q : Q}
    (hq : ∀ l ∈ Φ', q ∉ supp l) : (lprod P).x q = 0 ∧ (lprod P).z q = 0 := by
  by_contra hne
  have hq' : q ∈ (lprod P).support := by
    rw [GenPauli.mem_support]
    tauto
  obtain ⟨l, hl, hql⟩ := mem_support_lprod h1 h2 hq'
  exact hq l hl hql

/-- A function of the sites nonzero only on a set has Hamming norm at most its size. -/
theorem hammingNorm_le_of {f : L → F2} {Φ' : Finset L} (h : ∀ l, f l ≠ 0 → l ∈ Φ') :
    hammingNorm f ≤ Φ'.card :=
  Finset.card_le_card fun l hl => h l (by simpa using hl)

/-- A symplectic vector nonzero only on a set has weight at most its size. -/
theorem weight_le_of {v : Symp L F2} {Φ' : Finset L}
    (h : ∀ l, v (Sum.inl l) ≠ 0 ∨ v (Sum.inr l) ≠ 0 → l ∈ Φ') : Symp.weight v ≤ Φ'.card :=
  Finset.card_le_card fun l hl => h l (Symp.mem_support.1 hl)

end Layers

/-! ### Realization of the frame conversion gadget -/

section Realize

variable {ι ι₂ Lb κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]

/-- **A two-block state across two codes realizes a frame preparation gadget with `s` faults**:
it is a multiple of the ideal state `Γ` carrying the two Pauli frames of one branch with at most
`s` faults. -/
def RealizesTwoCodePrep {Φb : Type*} (Gb : TwoCodePrepGadget ι ι₂ Φb) (s : ℕ)
    (Γ ψ : (ι ⊕ ι₂ → F2) → ℂ) : Prop :=
  ∃ φ : Φb, Gb.faults φ ≤ s ∧ ∃ c : ℂ, ψ = c • (Pauli.toMatrix (glueP (Equiv.refl (ι ⊕ ι₂))
    (GenPauli.ofSymp (Gb.out φ).1) (GenPauli.ofSymp (Gb.out φ).2)) *ᵥ Γ)

/-- **The operator `Ū` maps the code `S` to the code `S₂` along the frame map `Lm`**: it maps the
code space of `S` into that of `S₂` and conjugates the Pauli operator of every normalizer element
`v` of `S` into that of `Lm v`, up to a scalar, on the code space. -/
structure ImplementsMap (S : StabCode ι) (S₂ : StabCode ι₂)
    (Ubar : Matrix (ι₂ → F2) (ι → F2) ℂ) (Lm : Symp ι F2 →ₗ[F2] Symp ι₂ F2) : Prop where
  mapsTo : ∀ χ ∈ S.codeSpace, Ubar *ᵥ χ ∈ S₂.codeSpace
  conj : ∀ v ∈ Symp.dual S.hat, ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
    Ubar *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) =
      c • (Pauli.toMatrix (GenPauli.ofSymp (Lm v)) *ᵥ (Ubar *ᵥ χ))

/-- **An operator realizes a frame code-conversion gadget with `s` faults**: for every Pauli
error `E` on the input there is one branch `φ` with at most `s` faults such that, on every
codeword `χ` of the first code, the operator maps `E χ` to a multiple of the frame state
`out E φ` on the converted codeword `Ū χ`. -/
def RealizesConv {Φ : Type*} (S : StabCode ι) (G : ConvGadget ι ι₂ Φ)
    (Ubar : Matrix (ι₂ → F2) (ι → F2) ℂ) (s : ℕ) (op : Matrix (ι₂ → F2) (ι → F2) ℂ) : Prop :=
  ∀ E : Pauli ι, ∃ φ : Φ, G.faults φ ≤ s ∧ ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
    op *ᵥ (Pauli.toMatrix E *ᵥ χ) = c • frameState (G.out E.toSymp φ) (Ubar *ᵥ χ)

/-- The data block of a Pauli operator of the register, as a symplectic vector. -/
def dataSymp (P : Pauli (ι ⊕ (ι ⊕ ι₂))) : Symp ι F2 :=
  Symp.mk (fun i => P.x (Sum.inl i)) (fun i => P.z (Sum.inl i))

/-- The first Bell block of a Pauli operator of the register, as a symplectic vector. -/
def bellSymp (P : Pauli (ι ⊕ (ι ⊕ ι₂))) : Symp ι F2 :=
  Symp.mk (fun i => P.x (Sum.inr (Sum.inl i))) (fun i => P.z (Sum.inr (Sum.inl i)))

/-- The branch of the frame conversion gadget read off a Pauli branch of the circuit. -/
def convFaults (S : StabCode ι) {Φb : Type*} (φb : Φb) (G Mx Mz Cf : Pauli (ι ⊕ (ι ⊕ ι₂)))
    (ρ₀ : Symp.dual S.hat) : KnillConvFaults S.hat ι₂ Φb where
  bell := φb
  meas := ⟨dataSymp G, bellSymp G, fun i => Mz.x (Sum.inr (Sum.inl i)),
    fun i => Mx.z (Sum.inl i)⟩
  corr := outSymp Cf
  ρ₀ := ρ₀

omit [DecidableEq ι₂] in
/-- **The frame of a Pauli branch of the conversion circuit is the frame of the frame gadget**,
up to the stabilizer `L (δ (syn M ρ₀))` of the second code. -/
theorem knillConv_out_convFaults (S : StabCode ι) {S₂ : StabCode ι₂} (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) (L : LogicalMap S.hat S₂.hat) {Φb : Type*}
    (Gb : TwoCodePrepGadget ι ι₂ Φb) (φb : Φb) (G Mx Mz Cf : Pauli (ι ⊕ (ι ⊕ ι₂)))
    (E : Pauli ι) (mx mz : ι → F2) (ρ₀ : Symp.dual S.hat)
    (hG : ∀ j, G.x (Sum.inr (Sum.inr j)) = 0 ∧ G.z (Sum.inr (Sum.inr j)) = 0)
    (hMx : (∀ i, Mx.x (Sum.inr (Sum.inl i)) = 0 ∧ Mx.z (Sum.inr (Sum.inl i)) = 0) ∧
      ∀ j, Mx.x (Sum.inr (Sum.inr j)) = 0 ∧ Mx.z (Sum.inr (Sum.inr j)) = 0)
    (hMz : (∀ i, Mz.x (Sum.inl i) = 0 ∧ Mz.z (Sum.inl i) = 0) ∧
      ∀ j, Mz.x (Sum.inr (Sum.inr j)) = 0 ∧ Mz.z (Sum.inr (Sum.inr j)) = 0)
    (hCf : (∀ i, Cf.x (Sum.inl i) = 0 ∧ Cf.z (Sum.inl i) = 0) ∧
      ∀ i, Cf.x (Sum.inr (Sum.inl i)) = 0 ∧ Cf.z (Sum.inr (Sum.inl i)) = 0)
    (hρ : (ρ₀ : Symp ι F2) = convRecord mx mz (convTotal G Mx Mz Cf
      (convCorr M δ L.toLin mx mz) E (Gb.out φb).1 (Gb.out φb).2)) :
    (knillConv S.hat M δ L Gb).out E.toSymp (convFaults S φb G Mx Mz Cf ρ₀) =
      outSymp (convTotal G Mx Mz Cf (convCorr M δ L.toLin mx mz) E (Gb.out φb).1
        (Gb.out φb).2) + L.toLin ρ₀ + L.toLin (δ (syn M ρ₀)) := by
  have hR : (ρ₀ : Symp ι F2) + bellRecord E.toSymp (Gb.out φb).1
      (convFaults S φb G Mx Mz Cf ρ₀).meas = Symp.mk mx mz := by
    rw [hρ]
    apply Symp.ext_xz <;> funext i <;>
      simp only [convRecord, convTotal, convCorr, outPauli, Symp.x_apply, Pi.add_apply,
        Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x, GenPauli.ofSymp_z,
        GenPauli.ofSymp_phase, GenPauli.mul_x, GenPauli.mul_z, cnotC, xcnot, zcnot,
        Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add,
        bellRecord, GenPauli.toSymp, convFaults, dataSymp, bellSymp, Symp.x_mk, Symp.z_mk,
        hCf.1 i, hCf.2 i, hMx.1 i, hMz.1 i] <;>
      f2_abel
  have hB : outSymp (convTotal G Mx Mz Cf (convCorr M δ L.toLin mx mz) E (Gb.out φb).1
      (Gb.out φb).2) = outSymp Cf + L.toLin (Symp.mk mx mz + δ (syn M (Symp.mk mx mz))) +
        (Gb.out φb).2 := by
    apply Symp.ext_xz <;> funext j <;>
      simp only [outSymp, convTotal, convCorr, outPauli, Symp.x_apply, Pi.add_apply,
        Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x, GenPauli.ofSymp_z,
        GenPauli.ofSymp_phase, GenPauli.mul_x, GenPauli.mul_z, cnotC, xcnot, zcnot,
        Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, zero_add, hG j, hMx.2 j,
        hMz.2 j] <;>
      f2_abel
  change (Gb.out φb).2 + L.toLin (((ρ₀ : Symp ι F2) + bellRecord E.toSymp (Gb.out φb).1
      (convFaults S φb G Mx Mz Cf ρ₀).meas) + δ (syn M ((ρ₀ : Symp ι F2) +
        bellRecord E.toSymp (Gb.out φb).1 (convFaults S φb G Mx Mz Cf ρ₀).meas))) +
      L.toLin ((ρ₀ : Symp ι F2) + δ (syn M ρ₀)) + outSymp Cf = _
  rw [hR, hB, map_add L.toLin (ρ₀ : Symp ι F2)]
  f2_abel

/-- **The Pauli branches of the Knill conversion circuit realize the frame conversion gadget.**
Let the generators `M` lie in the stabilizer space of the code `S`, let the decoder `δ` correct
the trivial syndrome by a stabilizer, let `Ū` map the code `S` to the code `S₂` along the logical
correspondence `L`, and let the Pauli branches of the preparation circuit `Pb` realize a frame
preparation gadget `Gb` of the ancilla `Γ_{Ū Π}` across the two codes. Then for every Bell record
`(mx | mz)`, every Pauli branch of the conversion circuit on a fault path `Φ` realizes the frame
gadget `knillConv S.hat M δ L Gb` with `#Φ` faults. -/
theorem convCircuit_realizesConv (S : StabCode ι) {S₂ : StabCode ι₂} (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) {L : LogicalMap S.hat S₂.hat}
    {Ubar : Matrix (ι₂ → F2) (ι → F2) ℂ} (hU : ImplementsMap S S₂ Ubar L.toLin) {Φb : Type*}
    {Gb : TwoCodePrepGadget ι ι₂ Φb} {Pb : LocGadget (ι ⊕ ι₂) Lb ((ι ⊕ ι₂ → F2) → ℂ)}
    (hM : ∀ j, M j ∈ S.hat) (hδ0 : δ 0 ∈ S.hat)
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (ι ⊕ ι₂)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoCodePrep Gb Ψ.card (switchState (Ubar * S.projector)) (Pb.pauliBranch Pf))
    (mx mz : ι → F2) {Φ : Finset (ConvLoc ι ι₂ Lb)}
    {Pf : ConvLoc ι ι₂ Lb → Pauli (ι ⊕ (ι ⊕ ι₂))}
    (hPf : (convCircuit M δ L.toLin Pb mx mz).IsPauliFault Φ Pf) :
    RealizesConv S (knillConv S.hat M δ L Gb) Ubar Φ.card
      ((convCircuit M δ L.toLin Pb mx mz).pauliBranch Pf) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  obtain ⟨hFb, hrb⟩ := restrict_pauli Pb (e := Sum.inr) Sum.inr_injective
    (Pf := fun l => Pf (Sum.inl l)) (Φ' := Φ.toLeft) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨φb, hφb, cb, hb⟩ := hPb _ _ hFb
  set G := lprod fun i => Pf (Sum.inr (Sum.inl i))
  set Mx := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))
  set Mz := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  set Cf := lprod fun j => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
  -- the four layers of faults
  have g1 : ∀ i ∈ Φ.toRight.toLeft, (Pf (Sum.inr (Sum.inl i))).support ⊆
      {Sum.inl i, Sum.inr (Sum.inl i)} := fun i hi => hPf1 _ (by simpa using hi)
  have g2 : ∀ i ∉ Φ.toRight.toLeft, Pf (Sum.inr (Sum.inl i)) = 1 :=
    fun i hi => hPf2 _ (by simpa using hi)
  have x1 : ∀ i ∈ Φ.toRight.toRight.toLeft, (Pf (Sum.inr (Sum.inr (Sum.inl i)))).support ⊆
      {Sum.inl i} := fun i hi => hPf1 _ (by simpa using hi)
  have x2 : ∀ i ∉ Φ.toRight.toRight.toLeft, Pf (Sum.inr (Sum.inr (Sum.inl i))) = 1 :=
    fun i hi => hPf2 _ (by simpa using hi)
  have z1 : ∀ i ∈ Φ.toRight.toRight.toRight.toLeft,
      (Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))).support ⊆ {Sum.inr (Sum.inl i)} :=
    fun i hi => hPf1 _ (by simpa using hi)
  have z2 : ∀ i ∉ Φ.toRight.toRight.toRight.toLeft,
      Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) = 1 :=
    fun i hi => hPf2 _ (by simpa using hi)
  have c1 : ∀ j ∈ Φ.toRight.toRight.toRight.toRight,
      (Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))).support ⊆ {Sum.inr (Sum.inr j)} :=
    fun j hj => hPf1 _ (by simpa using hj)
  have c2 : ∀ j ∉ Φ.toRight.toRight.toRight.toRight,
      Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) = 1 :=
    fun j hj => hPf2 _ (by simpa using hj)
  have hG : ∀ j, G.x (Sum.inr (Sum.inr j)) = 0 ∧ G.z (Sum.inr (Sum.inr j)) = 0 := fun j =>
    lprod_eq_zero_of g1 g2 fun l _ => by simp
  have hMx : (∀ i, Mx.x (Sum.inr (Sum.inl i)) = 0 ∧ Mx.z (Sum.inr (Sum.inl i)) = 0) ∧
      ∀ j, Mx.x (Sum.inr (Sum.inr j)) = 0 ∧ Mx.z (Sum.inr (Sum.inr j)) = 0 :=
    ⟨fun i => lprod_eq_zero_of x1 x2 fun l _ => by simp,
      fun j => lprod_eq_zero_of x1 x2 fun l _ => by simp⟩
  have hMz : (∀ i, Mz.x (Sum.inl i) = 0 ∧ Mz.z (Sum.inl i) = 0) ∧
      ∀ j, Mz.x (Sum.inr (Sum.inr j)) = 0 ∧ Mz.z (Sum.inr (Sum.inr j)) = 0 :=
    ⟨fun i => lprod_eq_zero_of z1 z2 fun l _ => by simp,
      fun j => lprod_eq_zero_of z1 z2 fun l _ => by simp⟩
  have hCf : (∀ i, Cf.x (Sum.inl i) = 0 ∧ Cf.z (Sum.inl i) = 0) ∧
      ∀ i, Cf.x (Sum.inr (Sum.inl i)) = 0 ∧ Cf.z (Sum.inr (Sum.inl i)) = 0 :=
    ⟨fun i => lprod_eq_zero_of c1 c2 fun l _ => by simp,
      fun i => lprod_eq_zero_of c1 c2 fun l _ => by simp⟩
  -- the number of faults of the frame branch
  have hcount : ∀ ρ₀, (knillConv S.hat M δ L Gb).faults (convFaults S φb G Mx Mz Cf ρ₀) ≤
      Φ.card := by
    intro ρ₀
    have hGd : ∀ i, G.x (Sum.inl i) ≠ 0 ∨ G.z (Sum.inl i) ≠ 0 → i ∈ Φ.toRight.toLeft := by
      intro i hi
      by_contra hn
      have := lprod_eq_zero_of g1 g2 (q := Sum.inl i) fun l hl => by
        have : l ≠ i := fun h => hn (h ▸ hl)
        simp [this.symm]
      tauto
    have hGb : ∀ i, G.x (Sum.inr (Sum.inl i)) ≠ 0 ∨ G.z (Sum.inr (Sum.inl i)) ≠ 0 →
        i ∈ Φ.toRight.toLeft := by
      intro i hi
      by_contra hn
      have := lprod_eq_zero_of g1 g2 (q := Sum.inr (Sum.inl i)) fun l hl => by
        have : l ≠ i := fun h => hn (h ▸ hl)
        simp [this.symm]
      tauto
    have e1 : gateCount (dataSymp G) (bellSymp G) ≤ Φ.toRight.toLeft.card :=
      Finset.card_le_card (Finset.union_subset (fun i hi => hGd i (Symp.mem_support.1 hi))
        (fun i hi => hGb i (Symp.mem_support.1 hi)))
    have e2 : hammingNorm (fun i => Mx.z (Sum.inl i)) ≤ Φ.toRight.toRight.toLeft.card :=
      hammingNorm_le_of fun i hi => by
        by_contra hn
        have := lprod_eq_zero_of x1 x2 (q := Sum.inl i) fun l hl => by
          have : l ≠ i := fun h => hn (h ▸ hl)
          simp [this.symm]
        exact hi this.2
    have e3 : hammingNorm (fun i => Mz.x (Sum.inr (Sum.inl i))) ≤
        Φ.toRight.toRight.toRight.toLeft.card :=
      hammingNorm_le_of fun i hi => by
        by_contra hn
        have := lprod_eq_zero_of z1 z2 (q := Sum.inr (Sum.inl i)) fun l hl => by
          have : l ≠ i := fun h => hn (h ▸ hl)
          simp [this.symm]
        exact hi this.1
    have e4 : Symp.weight (outSymp Cf) ≤ Φ.toRight.toRight.toRight.toRight.card :=
      weight_le_of fun j hj => by
        by_contra hn
        have := lprod_eq_zero_of c1 c2 (q := Sum.inr (Sum.inr j)) fun l hl => by
          have : l ≠ j := fun h => hn (h ▸ hl)
          simp [this.symm]
        simp only [outSymp, Symp.mk_inl, Symp.mk_inr] at hj
        tauto
    have hc := card_convLoc Φ
    change Gb.faults φb + (gateCount (dataSymp G) (bellSymp G) +
      hammingNorm (fun i => Mz.x (Sum.inr (Sum.inl i))) + hammingNorm (fun i => Mx.z (Sum.inl i))) +
      Symp.weight (outSymp Cf) ≤ Φ.card
    omega
  -- the value of the branch
  have hbranch : ∀ E : Pauli ι, ∀ χ : (ι → F2) → ℂ,
      (convCircuit M δ L.toLin Pb mx mz).pauliBranch Pf *ᵥ (Pauli.toMatrix E *ᵥ χ) =
        (cb * convAmp mx mz (convTotal G Mx Mz Cf (convCorr M δ L.toLin mx mz) E (Gb.out φb).1
          (Gb.out φb).2)) •
          (Pauli.toMatrix (GenPauli.ofSymp (outSymp (convTotal G Mx Mz Cf
            (convCorr M δ L.toLin mx mz) E (Gb.out φb).1 (Gb.out φb).2))) *ᵥ
            (Ubar *ᵥ (S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (convRecord mx mz
              (convTotal G Mx Mz Cf (convCorr M δ L.toLin mx mz) E (Gb.out φb).1
                (Gb.out φb).2))) *ᵥ χ)))) := by
    intro E χ
    have hanc : convAnc Pb (fun l => Pauli.toMatrix (Pf (Sum.inl l))) =
        cb • (Pauli.toMatrix (glueP (Equiv.refl (ι ⊕ ι₂)) (GenPauli.ofSymp (Gb.out φb).1)
          (GenPauli.ofSymp (Gb.out φb).2)) *ᵥ switchState (Ubar * S.projector)) := by
      rw [← hb]
      exact congrArg Pb.eval hrb
    have hbody : convBody (Pauli.toMatrix (convCorr M δ L.toLin mx mz))
        (fun l => Pauli.toMatrix (Pf (Sum.inr l))) =
        Pauli.toMatrix Cf * Pauli.toMatrix (convCorr M δ L.toLin mx mz) *
          (Pauli.toMatrix Mz * 1) * (Pauli.toMatrix Mx * 1) * (Pauli.toMatrix G * cnotM) :=
      convBody_pauli _ _
    change (contr (ι₂ := ι₂) mz mx * convBody (Pauli.toMatrix (convCorr M δ L.toLin mx mz))
        (fun l => Pauli.toMatrix (Pf (Sum.inr l))) *
          convEmbed (convAnc Pb fun l => Pauli.toMatrix (Pf (Sum.inl l)))) *ᵥ
        (Pauli.toMatrix E *ᵥ χ) = _
    rw [hbody, hanc, map_smul, Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, convEmbed_mulVec]
    simp only [Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [conv_chain, smul_smul, ← Matrix.mulVec_mulVec _ Ubar S.projector]
  intro E
  have hbr := hbranch E
  set T := convTotal G Mx Mz Cf (convCorr M δ L.toLin mx mz) E (Gb.out φb).1 (Gb.out φb).2
    with hT
  by_cases hρ : convRecord mx mz T ∈ Symp.dual S.hat
  · obtain ⟨cρ, hcρ⟩ := hU.conj _ hρ
    obtain ⟨c1, hc1⟩ := toMatrix_ofSymp_mul (outSymp T) (L.toLin (convRecord mx mz T))
    have hs : L.toLin (δ (syn M (convRecord mx mz T))) ∈ S₂.hat := by
      rw [syn_eq_zero_of_mem_dual hM hρ]
      exact L.map_stab _ hδ0
    obtain ⟨c2, hc2⟩ := frameState_add_of_mem_hat hs (outSymp T + L.toLin (convRecord mx mz T))
    refine ⟨convFaults S φb G Mx Mz Cf ⟨_, hρ⟩, hcount _,
      cb * convAmp mx mz T * cρ * c1 * c2, fun χ hχ => ?_⟩
    rw [hbr χ, projector_mulVec_toMatrix_of_mem S hχ hρ, hcρ χ hχ,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hc1, Matrix.smul_mulVec, ← frameState,
      hc2 _ (hU.mapsTo χ hχ), knillConv_out_convFaults S M δ L Gb φb G Mx Mz Cf E mx mz
        _ hG hMx hMz hCf rfl]
    simp only [smul_smul, mul_assoc]
    rfl
  · refine ⟨convFaults S φb G Mx Mz Cf 0, hcount _, 0, fun χ hχ => ?_⟩
    rw [hbr χ, projector_mulVec_toMatrix_of_notMem S hχ hρ,
      Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, zero_smul]

end Realize

/-! ### From the frame model to Hilbert space: code switching -/

section Lift

open QCode

variable {ι ι₂ lam κ κ₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] [Fintype κ₂] [DecidableEq κ₂]

/-- **Ideal-decoder correctness from the blocks, for any output decoder** (the two-code form of
`Gadget.idealDecodeCorrect_of_blocks`). For a correction table of least weight of the input code,
an operator `op` to any output system is correct for `U` under the ideal decoder of the input and
the decoder `Dout` of the output, on the `r`-filtered inputs, as soon as on every block
`dec t · codeword` with `wt (dec t) ≤ r` every branch of `Dout` after `op` is a multiple of `U`. -/
theorem decodeCorrectWith_of_blocks {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    {r : ℕ} {R L' : Type} [Fintype R] {Dout : KrausFamily R L'} {U : Matrix L' (lam → F2) ℂ}
    {op : Matrix R (ι → F2) ℂ} (b : Dout.Index → (κ → F2) → ℂ)
    (h : ∀ t' : κ → F2, (F.dec t').weight ≤ r → ∀ k,
      Dout.op k * op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) = b k t' • U) :
    DecodeCorrectWith (F.toIdealDecoder z hMin hd).dec
      (filterProj (X := fun _ : ι => F2) S.codeSpace r) Dout U op := by
  rw [← S.projMatrix_errorSpace_eq_filterProj]
  change ∃ A : Matrix Dout.Index (κ → F2) ℂ, ∀ k, Dout.op k * op * (S.errorSpace r).projMatrix =
    ∑ j : κ → F2, A k j • (U * F.decodeKraus z j * (S.errorSpace r).projMatrix)
  refine ⟨fun k j => if (F.dec j).weight ≤ r then b k j else 0,
    fun k => Gadget.eq_of_forall_mul_dec_mul_encoder F z fun t' => ?_⟩
  have hPr := Gadget.projMatrix_mul_dec_mul_encoder F z hMin r t'
  have hdk : ∀ j, F.decodeKraus z j * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
      if j = t' then 1 else 0 := fun j => Gadget.decodeKraus_mul_dec_mul_encoder F z j t'
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_assoc, hPr, Matrix.mul_smul, hdk]
  rw [Finset.sum_eq_single t' (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ t') h)]
  simp only [↓reduceIte, Matrix.mul_one]
  split_ifs with ht
  · rw [← Matrix.mul_assoc, h t' ht k, one_smul, one_smul]
  · rw [zero_smul, zero_smul]

/-- The code-switching branches with `s` faults from `D` to `D₂` form a subspace of the
operators (Theorem 10.1). -/
def ftConvSpace {C : QCode (ι → F2)} {C₂ : QCode (ι₂ → F2)} {t : ℕ}
    (D : IdealDecoder (X := fun _ : ι => F2) C t (lam → F2))
    (D₂ : IdealDecoder (X := fun _ : ι₂ => F2) C₂ t (lam → F2)) (s : ℕ) :
    Submodule ℂ (Matrix (ι₂ → F2) (ι → F2) ℂ) where
  carrier := {op | D.IsFTConv D₂ op s}
  add_mem' {a b} ha hb := ⟨fun hs ψ => by
      rw [Matrix.add_mulVec]
      exact add_mem (ha.ecrp hs ψ) (hb.ecrp hs ψ),
    fun r hr => (decodeCorrectSpace _ _ _ _).add_mem (ha.eccp r hr) (hb.eccp r hr)⟩
  zero_mem' := ⟨fun _ ψ => by
      rw [Matrix.zero_mulVec]
      exact zero_mem _,
    fun _ _ => (decodeCorrectSpace _ _ _ _).zero_mem⟩
  smul_mem' c a ha := ⟨fun hs ψ => by
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ c (ha.ecrp hs ψ),
    fun r hr => (decodeCorrectSpace _ _ _ _).smul_mem c (ha.eccp r hr)⟩

/-- **A realization of a fault-tolerant frame code-conversion gadget is a Hilbert code-switching
branch** (Definitions 10.17 and 10.18 for a gadget changing the code). Let `G` satisfy the frame
ECRP and ECCP for two stabilizer codes of distance at least `2 t + 1` and the logical
correspondence `L`, let `Ū` carry the encoder of the frame `F` of the first code to the encoder
of the frame `F₂` of the second (`Ū enc₁ = enc₂`, the same logical qubits), and let `op` realize
`G` with `s` faults. Then `op` maps every state into the `s`-filter space of the second code when
`s ≤ t`, and after the ideal decoder of the second code it acts on the `r`-filtered inputs,
`r + s ≤ t`, as the ideal decoder of the first code. -/
theorem RealizesConv.isFTConv {S : StabCode ι} {S₂ : StabCode ι₂} {Φ : Type*}
    {G : ConvGadget ι ι₂ Φ} {L : LogicalMap S.hat S₂.hat} {t s : ℕ}
    {Ubar op : Matrix (ι₂ → F2) (ι → F2) ℂ} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (F₂ : S₂.Frame lam κ₂)
    (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight) (hd₂ : S₂.DistGE (2 * t + 1))
    (hG : G.IsFTConv S.hat S₂.hat L t) (hU : Ubar * F.encoderMatrix z = F₂.encoderMatrix z₂)
    (h : RealizesConv S G Ubar s op) :
    (F.toIdealDecoder z hMin hd).IsFTConv (F₂.toIdealDecoder z₂ hMin₂ hd₂) op s := by
  have hcode : ∀ v, Ubar *ᵥ (F.encoderMatrix z *ᵥ v) = F₂.encoderMatrix z₂ *ᵥ v := fun v => by
    rw [Matrix.mulVec_mulVec, hU]
  refine ⟨fun hs ψ => ?_, fun r hrs => ?_⟩
  · change op *ᵥ ψ ∈ filterSpace (X := fun _ : ι₂ => F2) S₂.codeSpace s
    rw [← StabCode.errorSpace_eq_filterSpace]
    refine Gadget.forall_mulVec_mem_of_blocks F z (fun t' v => ?_) ψ
    obtain ⟨φ, hφ, c, hc⟩ := h (F.dec t')
    rw [hc _ (encoderMatrix_mulVec_mem_codeSpace F z v), hcode]
    have hP := hG.ecrp (F.dec t').toSymp φ (hφ.trans hs)
    rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out (F.dec t').toSymp φ)] at hP
    exact Submodule.smul_mem _ c (S₂.errorSpace_mono hφ
      (passesFilter_toMatrix_mulVec_mem_errorSpace hP
        (encoderMatrix_mulVec_mem_codeSpace F₂ z₂ v)))
  · have key : ∀ (t' : κ → F2) (k : κ₂ → F2), ∃ b : ℂ, (F.dec t').weight ≤ r →
        F₂.decodeKraus z₂ k * op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
          b • (1 : Matrix (lam → F2) (lam → F2) ℂ) := by
      intro t' k
      by_cases ht' : (F.dec t').weight ≤ r
      · obtain ⟨φ, hφ, c, hc⟩ := h (F.dec t')
        have hdec : Decodes S₂.hat t (G.out (F.dec t').toSymp φ) 0 := by
          have := hG.eccp r (F.dec t').toSymp 0 φ (Symp.dual S.hat).zero_mem
            (decodes_of_weight_le ht') (by omega)
          rwa [map_zero] at this
        rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out (F.dec t').toSymp φ)] at hdec
        obtain ⟨E, c', hE, hPE⟩ := exists_toMatrix_mulVec_eq_of_decodes hdec
        obtain ⟨c'', hc''⟩ := Gadget.exists_scalar_decodeKraus_mul_of_mem_siteErrors z₂ hMin₂
          hd₂ (Pauli.toMatrix_mem_siteErrors hE) k
        have hop : op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
            (c * c') • (Pauli.toMatrix E * F₂.encoderMatrix z₂) := by
          refine matrix_eq_of_forall_mulVec fun v => ?_
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hc _ (encoderMatrix_mulVec_mem_codeSpace F z v), frameState, hcode,
            hPE _ (encoderMatrix_mulVec_mem_codeSpace F₂ z₂ v), Matrix.smul_mulVec,
            ← Matrix.mulVec_mulVec, smul_smul]
        refine ⟨(c * c') * c'', fun _ => ?_⟩
        rw [Matrix.mul_assoc, hop, Matrix.mul_smul, ← Matrix.mul_assoc, hc'', smul_smul]
      · exact ⟨0, fun h' => absurd h' ht'⟩
    choose b hb using key
    exact decodeCorrectWith_of_blocks F z hMin hd (Dout := (F₂.toIdealDecoder z₂ hMin₂ hd₂).dec)
      (fun k t' => b t' k) fun t' ht' k => hb t' k ht'

end Lift

/-! ### Knill code conversion in Hilbert space -/

section ConvHilbert

open QCode

variable {ι ι₂ lam κ κ₂ Lb κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] [Fintype κ₂] [DecidableEq κ₂]

/-- **Knill EC as code conversion in Hilbert space, arbitrary CP faults** (Gottesman,
Section 12.4.1, footnote). Let the generators `M` span the stabilizer space of a code `S` of
distance at least `2 t + 1`, `δ` a syndrome decoder, `S₂` a second code of distance at least
`2 t + 1` on other qubits, `L` a logical correspondence, `Ū` an operator mapping `S` to `S₂` along
`L` and carrying the encoder of a frame `F` of `S` to that of a frame `F₂` of `S₂`, and `Pb` a
preparation circuit of the Bell pair `Γ_{Ū Π}` across the codes whose Pauli branches realize a
frame preparation gadget with PPP and PCP. For every Bell record, every fault path `Φ` and every
choice of Kraus operators of arbitrary CP maps at the locations of `Φ`, the Kraus operator of the
noisy conversion circuit is a fault-tolerant code-switching branch from `S` to `S₂` with `#Φ`
faults (`QCode.IdealDecoder.IsFTConv`). -/
theorem convCircuit_isFTConv {S : StabCode ι} {S₂ : StabCode ι₂} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {L : LogicalMap S.hat S₂.hat}
    {Ubar : Matrix (ι₂ → F2) (ι → F2) ℂ} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hd₂ : S₂.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ)
    (hU : ImplementsMap S S₂ Ubar L.toLin) {Φb : Type*} {Gb : TwoCodePrepGadget ι ι₂ Φb}
    (hGP : Gb.IsPPP S.hat S₂.hat t) (hGC : Gb.IsPCP (bellHat₂ L) t) [Finite Lb]
    {Pb : LocGadget (ι ⊕ ι₂) Lb ((ι ⊕ ι₂ → F2) → ℂ)}
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (ι ⊕ ι₂)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoCodePrep Gb Ψ.card (switchState (Ubar * S.projector)) (Pb.pauliBranch Pf))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (F₂ : S₂.Frame lam κ₂) (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight)
    (hUE : Ubar * F.encoderMatrix z = F₂.encoderMatrix z₂) (mx mz : ι → F2)
    {Φ : Finset (ConvLoc ι ι₂ Lb)} {A : ConvLoc ι ι₂ Lb → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ}
    (hK : (convCircuit M δ L.toLin Pb mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTConv (F₂.toIdealDecoder z₂ hMin₂ hd₂)
      ((convCircuit M δ L.toLin Pb mx mz).krausOp K a) Φ.card :=
  LocGadget.krausOp_mem_of_forall_pauli (convCircuit M δ L.toLin Pb mx mz)
    (P := ftConvSpace (F.toIdealDecoder z hMin hd) (F₂.toIdealDecoder z₂ hMin₂ hd₂) Φ.card)
    (fun _ hPf => (convCircuit_realizesConv S M δ hU (generators_mem hM)
      (hδ.zero_mem hM (StabCode.distGE_iff_frame.1 hd)) hPb mx mz hPf).isFTConv F z hMin hd F₂
        z₂ hMin₂ hd₂ (knillConv_isFTConv S.hat_le_dual hM (StabCode.distGE_iff_frame.1 hd)
          (StabCode.distGE_iff_frame.1 hd₂) hδ hGP hGC) hUE) hK a

end ConvHilbert

/-! ### The logical correspondence of two frames and the encoded Bell pair across codes -/

section Frames

variable {ι ι₂ lam κ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} {S₂ : StabCode ι₂}

/-- **The logical correspondence of two logical frames with the same logical qubits**: the frame
`v` of the first code goes to the logical frame of the second code with the logical coordinates
of `v`. Stabilizers go to `0`. -/
noncomputable def frameLogicalMap (L₁ : S.LogicalFrame lam) (L₂ : S₂.LogicalFrame lam) :
    LogicalMap S.hat S₂.hat where
  toLin := ((logLift L₂).comp (logCoords L₁)).toZModLinearMap 2
  map_dual _ _ := logLift_mem_dual L₂ _
  map_stab u hu := by
    change logLift L₂ (logCoords L₁ u) ∈ S₂.hat
    rw [logCoords_eq_zero L₁ hu, map_zero]
    exact S₂.hat.zero_mem

omit [DecidableEq ι] [DecidableEq ι₂] in
theorem frameLogicalMap_apply (L₁ : S.LogicalFrame lam) (L₂ : S₂.LogicalFrame lam)
    (v : Symp ι F2) : (frameLogicalMap L₁ L₂).toLin v = logLift L₂ (logCoords L₁ v) := rfl

/-- **The code-switching operator** `enc₂ enc₁†` of two frames with the same logical qubits: it
maps the code space of the first code onto that of the second, preserving the logical state. -/
noncomputable def switchOp (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (F₂ : S₂.Frame lam κ₂) (z₂ : F₂.toLogicalFrame.ZeroState) : Matrix (ι₂ → F2) (ι → F2) ℂ :=
  F₂.encoderMatrix z₂ * (F.encoderMatrix z)ᴴ

theorem switchOp_mul_encoderMatrix (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (F₂ : S₂.Frame lam κ₂) (z₂ : F₂.toLogicalFrame.ZeroState) :
    switchOp F z F₂ z₂ * F.encoderMatrix z = F₂.encoderMatrix z₂ := by
  rw [switchOp, Matrix.mul_assoc, F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z,
    Matrix.mul_one]

/-- The code-switching operator annihilates the orthogonal complement of the first code. -/
theorem switchOp_mul_projector (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (F₂ : S₂.Frame lam κ₂) (z₂ : F₂.toLogicalFrame.ZeroState) :
    switchOp F z F₂ z₂ * S.projector = switchOp F z F₂ z₂ := by
  have hPE : S.projector * F.encoderMatrix z = F.encoderMatrix z := by
    refine matrix_eq_of_forall_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec, StabCode.projector_eq_projMatrix]
    exact Submodule.projMatrix_mulVec_of_mem _ (encoderMatrix_mulVec_mem_codeSpace F z v)
  have hH : S.projectorᴴ = S.projector := by
    rw [StabCode.projector_eq_projMatrix]
    exact (Submodule.projMatrix_isHermitian _).eq
  rw [switchOp, Matrix.mul_assoc, ← hH, ← Matrix.conjTranspose_mul, hPE]

/-- **The code-switching operator implements the logical correspondence of the frames**: it maps
the code space of `S` into that of `S₂` and conjugates the Pauli operator of every normalizer
element `v` of `S` into that of `frameLogicalMap v`, up to a scalar, on the code space. -/
theorem implementsMap_switchOp (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (F₂ : S₂.Frame lam κ₂) (z₂ : F₂.toLogicalFrame.ZeroState) :
    ImplementsMap S S₂ (switchOp F z F₂ z₂)
      (frameLogicalMap F.toLogicalFrame F₂.toLogicalFrame).toLin := by
  refine ⟨fun χ _ => ?_, fun v hv => ?_⟩
  · rw [switchOp, ← Matrix.mulVec_mulVec]
    exact encoderMatrix_mulVec_mem_codeSpace F₂ z₂ _
  · have hN : (GenPauli.ofSymp v : Pauli ι) ∈ S.normalizer := by
      rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
      exact hv
    obtain ⟨c, hc⟩ := toMatrix_eq_smul_ofSymp (F₂.toLogicalFrame.toHom
      (F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp v, hN⟩))
    have key : switchOp F z F₂ z₂ * Pauli.toMatrix (GenPauli.ofSymp v) * F.encoderMatrix z =
        Pauli.toMatrix (F₂.toLogicalFrame.toHom
          (F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp v, hN⟩)) *
          (switchOp F z F₂ z₂ * F.encoderMatrix z) := by
      rw [Matrix.mul_assoc, F.toLogicalFrame.toMatrix_mul_encoderMatrix z ⟨GenPauli.ofSymp v, hN⟩,
        switchOp_mul_encoderMatrix, switchOp, Matrix.mul_assoc, ← Matrix.mul_assoc _ _
          (Pauli.toMatrix _), F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z,
        Matrix.one_mul, F₂.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z₂]
    have hmem : v + (F.toLogicalFrame.toHom (F.toLogicalFrame.logicalHom
        ⟨GenPauli.ofSymp v, hN⟩)).toSymp ∈ S.hat := by
      have := StabCode.toSymp_mem_hat
        (F.toLogicalFrame.toHom_logicalHom_inv_mul_mem ⟨GenPauli.ofSymp v, hN⟩)
      rwa [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp, f2_neg,
        add_comm] at this
    have hcoords : logCoords F.toLogicalFrame v =
        (F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp v, hN⟩).toSymp := by
      have h0 := logCoords_eq_zero F.toLogicalFrame hmem
      rw [map_add, toSymp_toHom, logCoords_logLift] at h0
      rw [← neg_eq_of_add_eq_zero_left h0, f2_neg]
    have hsymp : (F₂.toLogicalFrame.toHom (F.toLogicalFrame.logicalHom
        ⟨GenPauli.ofSymp v, hN⟩)).toSymp =
        (frameLogicalMap F.toLogicalFrame F₂.toLogicalFrame).toLin v := by
      rw [frameLogicalMap_apply, toSymp_toHom, hcoords]
    refine ⟨c, fun χ hχ => ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, χ = F.encoderMatrix z *ᵥ y :=
      ⟨(F.encoderMatrix z)ᴴ *ᵥ χ, by
        rw [Matrix.mulVec_mulVec]
        exact (F.toLogicalFrame.encoderMatrix_mul_conjTranspose_mulVec z hχ).symm⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key, hc, hsymp,
      Matrix.smul_mul, Matrix.smul_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Frames

section IdealBell

variable {ι ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]

omit [DecidableEq ι] [DecidableEq ι₂] in
/-- The weight of a symplectic vector on two registers is the sum of the weights of its parts. -/
theorem weight_sum_eq (w : Symp (ι ⊕ ι₂) F2) :
    Symp.weight w = Symp.weight (Symp.mk (fun i => Symp.x w (Sum.inl i))
      (fun i => Symp.z w (Sum.inl i)) : Symp ι F2) +
      Symp.weight (Symp.mk (fun j => Symp.x w (Sum.inr j))
        (fun j => Symp.z w (Sum.inr j)) : Symp ι₂ F2) := by
  classical
  rw [Symp.weight, ← Finset.card_toLeft_add_card_toRight]
  congr 1 <;> congr 1 <;> ext i <;> simp [Symp.mem_support, Symp.x_apply, Symp.z_apply]

/-- **The ideal preparation of a two-code state with a fault location on each qubit realizes
`TwoCodePrepGadget.idealWithError`.** -/
theorem idealPrep_realizesTwoCodePrep (Γ : (ι ⊕ ι₂ → F2) → ℂ) {Ψ : Finset (ι ⊕ ι₂)}
    {Pf : ι ⊕ ι₂ → Pauli (ι ⊕ ι₂)} (hPf : (idealPrep Γ).IsPauliFault Ψ Pf) :
    RealizesTwoCodePrep (TwoCodePrepGadget.idealWithError ι ι₂) Ψ.card Γ
      ((idealPrep Γ).pauliBranch Pf) := by
  set P := lprod Pf
  set u : Symp ι F2 := Symp.mk (fun i => Symp.x P.toSymp (Sum.inl i))
    (fun i => Symp.z P.toSymp (Sum.inl i))
  set v : Symp ι₂ F2 := Symp.mk (fun j => Symp.x P.toSymp (Sum.inr j))
    (fun j => Symp.z P.toSymp (Sum.inr j))
  have hP : P.toSymp = (glueP (Equiv.refl (ι ⊕ ι₂)) (GenPauli.ofSymp u)
      (GenPauli.ofSymp v)).toSymp := by
    funext q
    rcases q with (i | j) | (i | j) <;> rfl
  obtain ⟨c0, hc0⟩ := exists_eq_scalar_mul_of_toSymp_eq hP
  refine ⟨(u, v), ?_, Complex.I ^ c0.val, ?_⟩
  · change Symp.weight u + Symp.weight v ≤ Ψ.card
    rw [← weight_sum_eq]
    exact Finset.card_le_card (idealPrep_support hPf)
  · change applyLin Γ (prodML _ _ fun l => Pauli.toMatrix (Pf l)) = _
    rw [prodML_toMatrix_lprod]
    change Pauli.toMatrix P *ᵥ Γ = _
    rw [hc0, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    rfl

end IdealBell

/-! ### Knill code conversion in Hilbert space, unconditionally -/

section Unconditional

open QCode

variable {ι ι₂ lam κ κ₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] [Fintype κ₂] [DecidableEq κ₂]

/-- **Knill EC converts codes fault-tolerantly in Hilbert space, unconditionally** (Gottesman,
Section 12.4.1, footnote). For every two stabilizer codes `S` (qubits `ι`) and `S₂` (qubits `ι₂`)
of distance at least `2 t + 1` and every two frames of least weight with the same logical qubits,
the Knill circuit with
* the encoded Bell pair `∑_x |x̄⟩₁^* ⊗ |x̄⟩₂` across the codes (`switchState (enc₂ enc₁†)`) from its
  ideal preparation followed by a fault location on each of its qubits,
* the transversal Bell measurement of the data and the first Bell block,
* the minimum-weight decoder of the first code and the correction `L (m + δ (syn m))` mapped to
  the second code by the logical correspondence of the frames,

is a fault-tolerant code switch from `S` to `S₂`: for every Bell record, every fault path `Φ`
and every choice of Kraus operators of arbitrary CP maps at the locations of `Φ`, its Kraus
operator maps every state into the `#Φ`-filter space of `S₂` (if `#Φ ≤ t`) and carries the
logical state of every `r`-filtered input, `r + #Φ ≤ t`, to the second code. -/
theorem convCircuit_ideal_isFTConv (S : StabCode ι) (S₂ : StabCode ι₂) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (hd₂ : S₂.DistGE (2 * t + 1)) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (F₂ : S₂.Frame lam κ₂)
    (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight) (mx mz : ι → F2)
    {Φ : Finset (ConvLoc ι ι₂ (ι ⊕ ι₂))} {A : ConvLoc ι ι₂ (ι ⊕ ι₂) → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ}
    (hK : (convCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      (frameLogicalMap F.toLogicalFrame F₂.toLogicalFrame).toLin
      (idealPrep (switchState (switchOp F z F₂ z₂))) mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTConv (F₂.toIdealDecoder z₂ hMin₂ hd₂)
      ((convCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
        (frameLogicalMap F.toLogicalFrame F₂.toLogicalFrame).toLin
        (idealPrep (switchState (switchOp F z F₂ z₂))) mx mz).krausOp K a) Φ.card := by
  have hS : switchState (switchOp F z F₂ z₂ * S.projector) =
      switchState (switchOp F z F₂ z₂) := by
    rw [switchOp_mul_projector]
  exact convCircuit_isFTConv (span_range_subtype_val S.hat) hd hd₂
    (isSympDecoder_minWeightSympDecoder _ t) (implementsMap_switchOp F z F₂ z₂)
    (TwoCodePrepGadget.idealWithError_isPPP _ _ t)
    (TwoCodePrepGadget.idealWithError_isPCP _ t)
    (fun _ _ hPf => hS ▸ idealPrep_realizesTwoCodePrep _ hPf) F z hMin F₂ z₂ hMin₂
    (switchOp_mul_encoderMatrix F z F₂ z₂) mx mz hK a

/-- **Knill code conversion as a code-switching gadget of Definition 10.5** (`QCode.CodeSwitch`):
for two stabilizer codes of distance at least `2 t + 1` and two frames of least weight with the
same logical qubits, a noise model putting the CP maps with Kraus operators `K` at the locations
of a fault path `Φ` of the conversion circuit of `convCircuit_ideal_isFTConv` (`hK`, which does
not depend on the record) gives a code switch out of `S` whose branches are the Kraus operators
of the noisy circuit for all Bell records, with `#Φ` faults. -/
noncomputable def knillSwitch (S : StabCode ι) (S₂ : StabCode ι₂) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (hd₂ : S₂.DistGE (2 * t + 1)) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (F₂ : S₂.Frame lam κ₂)
    (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight)
    (Φ : Finset (ConvLoc ι ι₂ (ι ⊕ ι₂))) (A : ConvLoc ι ι₂ (ι ⊕ ι₂) → Type)
    (K : ∀ l, A l → Matrix (ι ⊕ (ι ⊕ ι₂) → F2) (ι ⊕ (ι ⊕ ι₂) → F2) ℂ)
    (hK : ∀ mx mz : ι → F2, (convCircuit (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (frameLogicalMap F.toLogicalFrame F₂.toLogicalFrame).toLin
      (idealPrep (switchState (switchOp F z F₂ z₂))) mx mz).IsKrausFault Φ K) :
    CodeSwitch (F.toIdealDecoder z hMin hd) where
  ι₂ := ι₂
  X₂ := fun _ => F2
  C₂ := S₂.codeSpace
  D₂ := F₂.toIdealDecoder z₂ hMin₂ hd₂
  gadget := ⟨(ι → F2) × (ι → F2) × ∀ l, A l, fun b =>
    (convCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      (frameLogicalMap F.toLogicalFrame F₂.toLogicalFrame).toLin
      (idealPrep (switchState (switchOp F z F₂ z₂))) b.1 b.2.1).krausOp K b.2.2,
    fun _ => Φ.card⟩
  ft b := convCircuit_ideal_isFTConv S S₂ hd hd₂ F z hMin F₂ z₂ hMin₂ b.1 b.2.1 (hK b.1 b.2.1)
    b.2.2

end Unconditional

end ConvCircuit

end PauliFrame
