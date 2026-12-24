/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertECCircuits

/-!
# Knill error correction as a Hilbert-space circuit, and Knill EC as code conversion

This file builds the Knill EC circuit (Gottesman, Section 12.4.1, Figure 12.13) as a concrete
circuit with locations on three code blocks, with the infrastructure of
`FTQCLean.FT.HilbertECCircuits`, and proves that its Pauli branches realize the frame gadget
`PauliFrame.knillEC`, so that Theorem 12.6 holds unconditionally in Hilbert space under arbitrary
CP faults. It also generalizes the frame-model Theorem 12.6 to a Bell pair across two different
codes (the footnote of Section 12.4.1: Knill EC then converts the code).

## The model

* **The encoded Bell pair** of a stabilizer code `S` (`bellState S`) is the vectorized code
  projector `Γ(a, c) = Π(c, a)`, `Π = S.projector`, that is `∑_j |j̄⟩^* ⊗ |j̄⟩` (unnormalized);
  its symplectic stabilizer is `PauliFrame.bellHat`. A preparation circuit of the Bell pair is
  a `LocGadget (Fin 2 × ι) L _`; the hypothesis is that its Pauli branches realize a two-block
  frame preparation gadget (`RealizesTwoPrep`). `idealPrep (bellState S)` meets it for
  `TwoPrepGadget.idealWithError`.
* **Knill EC** (`knillCircuit`): the data on block `0`, the Bell pair on blocks `1`, `2`; a
  transversal `CNOT` from the data to block `1`, the transversal `X` measurement of the data
  (record `mz`) and `Z` measurement of block `1` (record `mx`); the correction
  `m + δ (syn M m)`, `m = (mx | mz)`, of block `2`, the output. Every gate, measurement and
  correction (and every location of the Bell-pair preparation) carries an arbitrary fault
  operator.
* **Teleportation** (`knill_contract_ideal`): the ideal circuit maps `ψ` to
  `2^{-n/2} Π X^{mx} Z^{mz} ψ`; on a codeword, `Π` keeps the Pauli error when it is in the
  normalizer and kills it otherwise (`projector_mulVec_toMatrix_of_mem`,
  `projector_mulVec_toMatrix_of_notMem`). The physical output frame of a Pauli branch differs from
  the frame of `knillEC` by the stabilizer `δ 0` (`knillEC_out_knillFaults`,
  `frameState_add_of_mem_hat`).
* **Code conversion** (Pauli-frame model): the second Bell block is encoded in a second code
  `V₂` on other qubits `ι₂`; a `LogicalMap V V₂` identifies the logical operators of the two codes
  (`LogicalMap.id` for one code). The Bell pair across the codes has stabilizer space
  `bellHat₂ L` (`bellHat₂_id`), the corrected Bell record is applied to the output as `L (·)`
  (`knillConv`), and the fault-tolerance properties are those of a code-converting EC gadget
  (`ConvGadget.IsFTConv`: the output passes the filter of the second code and decodes to `L l`).

## Main statements

* `PauliFrame.ECCircuit.knill_chain`: a Pauli branch of the Knill circuit on `E χ`.
* `PauliFrame.ECCircuit.knillCircuit_realizesEC`: the Pauli branches of the Knill circuit
  realize `PauliFrame.knillEC` with as many faults as faulty locations.
* `PauliFrame.ECCircuit.knillCircuit_hilbert_isFTECH` (**Theorem 12.6 in Hilbert space** for
  the Knill circuit, arbitrary CP faults at every location of a fault path).
* `PauliFrame.ECCircuit.idealPrep_realizesTwoPrep`,
  `PauliFrame.ECCircuit.knillCircuit_ideal_hilbert_isFTECH` (**Theorem 12.6 in Hilbert space,
  unconditional**: every stabilizer code of distance `2 t + 1`, the minimum-weight decoder, the
  Bell pair from its ideal preparation with a fault location on every qubit).
* `PauliFrame.knillConv_isFTConv` (**Knill EC as fault-tolerant code conversion**, frame model)
  and `PauliFrame.knillConv_idealBell_isFTConv` (for every pair of codes of distance `2 t + 1`
  and every logical correspondence).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Corollary 10.2, Definitions 10.13–10.18, Section 12.4.1 (Figure 12.13 and its
footnote), Theorem 12.6.
-/

open Finset Matrix

namespace PauliFrame

namespace ECCircuit

/-! ### The encoded Bell pair and teleportation -/

section Bell

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The encoded Bell pair** of a stabilizer code (unnormalized) on two blocks: the vectorized
projector onto the code space, `Γ(a, c) = Π(c, a)`, that is `∑_j |j̄⟩^* ⊗ |j̄⟩` for an orthonormal
basis `|j̄⟩` of the code space. It is stabilized by `M ⊗ I` and `I ⊗ M` (up to phases) for every
stabilizer `M` and by `L^* ⊗ L` for every logical Pauli `L` (`PauliFrame.bellHat`). -/
noncomputable def bellState (S : StabCode ι) : (Fin 2 × ι → F2) → ℂ :=
  fun u => S.projector (fun i => u (1, i)) (fun i => u (0, i))

/-- The projector onto the code space absorbs the stabilizers on the right. -/
theorem projector_mul_toMatrix (S : StabCode ι) {g : Pauli ι} (hg : g ∈ S) :
    S.projector * Pauli.toMatrix g = S.projector := by
  classical
  rw [StabCode.projector, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_bij (fun P _ => P * g) ?_ ?_ ?_ ?_
  · intro P hP
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem (Finset.mem_filter.1 hP).2 hg⟩
  · intro P₁ _ P₂ _ h
    exact mul_right_cancel h
  · intro R hR
    refine ⟨R * g⁻¹, Finset.mem_filter.2
      ⟨Finset.mem_univ _, mul_mem (Finset.mem_filter.1 hR).2 (inv_mem hg)⟩, ?_⟩
    simp
  · intro P _
    rw [map_mul]

/-- The code projector keeps a Pauli error of the normalizer on a codeword. -/
theorem projector_mulVec_toMatrix_of_mem (S : StabCode ι) {χ : (ι → F2) → ℂ}
    (hχ : χ ∈ S.codeSpace) {v : Symp ι F2} (hv : v ∈ Symp.dual S.hat) :
    S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) =
      Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ := by
  have hN : (GenPauli.ofSymp v : Pauli ι) ∈ S.normalizer := by
    rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
    exact hv
  rw [StabCode.projector_eq_projMatrix]
  exact Submodule.projMatrix_mulVec_of_mem _ (StabCode.toMatrix_mulVec_mem_codeSpace hN hχ)

/-- The code projector kills a Pauli error outside the normalizer on a codeword: the error
anticommutes with a stabilizer, so the state is orthogonal to the code space. -/
theorem projector_mulVec_toMatrix_of_notMem (S : StabCode ι) {χ : (ι → F2) → ℂ}
    (hχ : χ ∈ S.codeSpace) {v : Symp ι F2} (hv : v ∉ Symp.dual S.hat) :
    S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) = 0 := by
  rw [Symp.mem_dual] at hv
  push Not at hv
  obtain ⟨w, hw, hwv⟩ := hv
  obtain ⟨g, hg, rfl⟩ := StabCode.mem_hat.1 hw
  have hanti : Pauli.toMatrix g * Pauli.toMatrix (GenPauli.ofSymp v) =
      -(Pauli.toMatrix (GenPauli.ofSymp v) * Pauli.toMatrix g) := by
    rw [Pauli.toMatrix_mul_eq_neg_iff, GenPauli.toSymp_ofSymp]
    exact F2.eq_one_of_ne_zero hwv
  have h1 : S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) =
      -(S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ)) := by
    calc S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ)
        = (S.projector * Pauli.toMatrix g) *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) := by
          rw [projector_mul_toMatrix S hg]
      _ = S.projector *ᵥ ((Pauli.toMatrix g * Pauli.toMatrix (GenPauli.ofSymp v)) *ᵥ χ) := by
          simp only [← Matrix.mulVec_mulVec]
      _ = -(S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ)) := by
          rw [hanti, Matrix.neg_mulVec, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec,
            StabCode.mem_codeSpace.1 hχ g hg]
  funext x
  exact CharZero.eq_neg_self_iff.1 (congrFun h1 x)

/-- **Teleportation through the encoded Bell pair.** After the transversal `CNOT` from the data
(block `0`) to the first Bell block (block `1`), the transversal `X` measurement of the data with
record `mz` and the transversal `Z` measurement of block `1` with record `mx` leave the second
Bell block (block `2`) in the state `2^{-n/2} Π X^{mx} Z^{mz} ψ`. -/
theorem knill_contract_ideal (S : StabCode ι) (mz mx : ι → F2) (ψ : (ι → F2) → ℂ) :
    contract (knillEquiv ι) mz mx *ᵥ (cnotMat 0 1 *ᵥ tensor (dataAncEquiv ι) ψ (bellState S)) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι) •
        (S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk mx mz)) *ᵥ ψ)) := by
  funext c
  rw [contract_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight mx)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [cnotMat_mulVec, Function.comp_apply, toMatrix_mulVec_apply]
  have e1 : (fun i => cnotMap 0 1 (glue (knillEquiv ι) c d mx) (dataAncEquiv ι (Sum.inl i))) =
      d := by
    funext i
    simp [cnotMap, glue, dataAncEquiv]
  have e2 : (fun i => cnotMap 0 1 (glue (knillEquiv ι) c d mx)
      (dataAncEquiv ι (Sum.inr (1, i)))) = c := by
    funext i
    simp [cnotMap, glue, dataAncEquiv, Fin.succ_one_eq_two]
  have e3 : (fun i => cnotMap 0 1 (glue (knillEquiv ι) c d mx)
      (dataAncEquiv ι (Sum.inr (0, i)))) = d + mx := by
    funext i
    simp [cnotMap, glue, dataAncEquiv, add_comm]
  simp only [tensor, bellState, e1, e2, e3, hadRow, Equiv.coe_addRight, GenPauli.ofSymp_phase,
    GenPauli.ofSymp_x, GenPauli.ofSymp_z, Symp.x_mk, Symp.z_mk, AddChar.map_zero_eq_one, one_mul,
    add_assoc, f2_add_self, add_zero]
  ring

end Bell

/-! ### Pauli frames up to stabilizers -/

section Frames

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the operators of two symplectic vectors is a phase times the operator of their
sum. -/
theorem toMatrix_ofSymp_mul (u v : Symp ι F2) :
    ∃ c : ℂ, Pauli.toMatrix (GenPauli.ofSymp u) * Pauli.toMatrix (GenPauli.ofSymp v) =
      c • Pauli.toMatrix (GenPauli.ofSymp (u + v)) := by
  obtain ⟨c, hc⟩ := toMatrix_eq_smul_ofSymp (GenPauli.ofSymp u * GenPauli.ofSymp v : Pauli ι)
  refine ⟨c, ?_⟩
  rw [← map_mul, hc, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]

/-- **Frames differing by a stabilizer give the same state up to a phase**, uniformly in the
codeword. -/
theorem frameState_add_of_mem_hat {S : StabCode ι} {s : Symp ι F2} (hs : s ∈ S.hat)
    (v : Symp ι F2) :
    ∃ c : ℂ, ∀ χ ∈ S.codeSpace, frameState v χ = c • frameState (v + s) χ := by
  obtain ⟨g, hg, rfl⟩ := StabCode.mem_hat.1 hs
  obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq (P := GenPauli.ofSymp (v + g.toSymp))
    (P' := GenPauli.ofSymp v * g) (by rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp])
  refine ⟨(Complex.I ^ a.val)⁻¹, fun χ hχ => ?_⟩
  have hI : Complex.I ^ a.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [frameState, frameState, ha, map_mul, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, StabCode.mem_codeSpace.1 hχ g hg,
    smul_smul, inv_mul_cancel₀ hI, one_smul]

end Frames

/-! ### Knill error correction as a circuit -/

section Knill

variable {ι Lb κ' : Type*} [Fintype ι] [DecidableEq ι]

/-- **A two-block state realizes a frame preparation gadget of two blocks with `s` faults**: it is
a multiple of the ideal state `Γ` carrying the two Pauli frames of one branch with at most `s`
faults (`PauliFrame.RealizesPrep` for two blocks). -/
def RealizesTwoPrep {Φb : Type*} (Gb : TwoPrepGadget ι Φb) (s : ℕ)
    (Γ ψ : (Fin 2 × ι → F2) → ℂ) : Prop :=
  ∃ φ : Φb, Gb.faults φ ≤ s ∧ ∃ c : ℂ, ψ = c • (Pauli.toMatrix (glueP (pairEquiv ι)
    (GenPauli.ofSymp (Gb.out φ).1) (GenPauli.ofSymp (Gb.out φ).2)) *ᵥ Γ)

/-- The locations of the Knill EC circuit: those of the Bell-pair preparation, then one location
on each site for the transversal `CNOT` of the Bell measurement, the `X` measurement of the data,
the `Z` measurement of the first Bell block and the final correction of the second Bell block. -/
abbrev KnillLoc (ι Lb : Type*) := Lb ⊕ (ι ⊕ (ι ⊕ (ι ⊕ ι)))

/-- The qubits of the locations of the Knill EC circuit (data block `0`, Bell blocks `1`, `2`). -/
def knillSupp (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)) :
    KnillLoc ι Lb → Finset (Fin 3 × ι)
  | Sum.inl l => (Pb.supp l).image fun p => (p.1.succ, p.2)
  | Sum.inr (Sum.inl i) => {(0, i), (1, i)}
  | Sum.inr (Sum.inr (Sum.inl i)) => {(0, i)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => {(1, i)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => {(2, i)}

/-- The ancilla of the Knill EC circuit: the output of the Bell-pair preparation circuit on the
blocks `1` and `2`. -/
noncomputable def knillAnc (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Lb => Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
      ((Fin 2 × ι → F2) → ℂ) :=
  Pb.eval.compLinearMap fun _ => restrictLin fun p : Fin 2 × ι => (p.1.succ, p.2)

/-- The operator of the Knill EC circuit between the Bell-pair preparation and the final
measurements: transversal `CNOT` from the data to block `1`, its faults, the faults of the two
measurements, the correction `R` of block `2` and its faults: `N ↦ Cf R Mz Mx G U`. -/
noncomputable def knillBody (R : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι ⊕ (ι ⊕ (ι ⊕ ι)) =>
      Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) :=
  mlSumElim seqBil (layer (cnotMat 0 1)) (mlSumElim seqBil (layer 1)
    (mlSumElim seqBil (layer 1) (layer R)))

/-- The Pauli correction of Knill EC for the Bell record `m = (mx | mz)` (`mx` from the `Z`
measurement of block `1`, `mz` from the `X` measurement of the data), on block `2`: the record
corrected by the decoder, `m + δ (syn M m)`. -/
def knillCorr (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2) (mx mz : ι → F2) :
    Pauli (Fin 3 × ι) :=
  blockPauli 2 (Symp.mk mx mz + δ (syn M (Symp.mk mx mz)))

/-- **The Knill EC circuit in Hilbert space** for the Bell record `(mx | mz)` (Gottesman,
Section 12.4.1, Figure 12.13). The data is on block `0`; the preparation circuit `Pb` produces the
encoded Bell pair on the blocks `1` and `2`; a transversal `CNOT` from the data to block `1`,
the transversal `X` measurement of the data (record `mz`) and the transversal `Z` measurement of
block `1` (record `mx`) form the transversal Bell measurement; the Pauli correction
`knillCorr M δ mx mz` is applied to block `2`, which is the output. The value is the Kraus
operator of the noisy gadget for the record, from the data block to the output block. -/
noncomputable def knillCircuit (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)) (mx mz : ι → F2) :
    LocGadget (Fin 3 × ι) (KnillLoc ι Lb) (Matrix (ι → F2) (ι → F2) ℂ) :=
  ecCircuit (knillSupp Pb) (knillAnc Pb) (knillBody (Pauli.toMatrix (knillCorr M δ mx mz)))
    (contract (knillEquiv ι) mz mx)

/-- The total Pauli operator of a Pauli branch of the Knill circuit, pushed through the
transversal `CNOT` to the final measurements. -/
def knillTotal (G Mx Mz Cf R : Pauli (Fin 3 × ι)) (E : Pauli ι) (a₁ a₂ : Symp ι F2) :
    Pauli (Fin 3 × ι) :=
  Cf * (R * (Mz * (Mx * (G * cnotConj 0 1 (glueP (dataAncEquiv ι) E
    (glueP (pairEquiv ι) (GenPauli.ofSymp a₁) (GenPauli.ofSymp a₂)))))))

/-- The Bell record shifted by a total Pauli operator: the ideal record of the branch. -/
def knillRecord (mx mz : ι → F2) (P : Pauli (Fin 3 × ι)) : Symp ι F2 :=
  Symp.mk (mx + fun i => P.x (1, i)) (mz + fun i => P.z (0, i))

/-- The amplitude of a Pauli branch of the Knill circuit with total Pauli operator `P`. -/
noncomputable def knillAmp (mx mz : ι → F2) (P : Pauli (Fin 3 × ι)) : ℂ :=
  Pauli.phaseChar P.phase * sgn (mz ⬝ᵥ fun i => P.x (0, i)) *
    sgn ((fun i => P.z (1, i)) ⬝ᵥ (mx + fun i => P.x (1, i))) *
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι

/-- **The Knill circuit on a Pauli branch, in Hilbert space.** With the Bell pair carrying the
frames `a₁`, `a₂` and the layers of Pauli faults, the circuit maps `E χ` to an amplitude times
the output block part of the total Pauli operator applied to `Π X^{ρx} Z^{ρz} χ`, where
`ρ = (ρx | ρz)` is the shifted Bell record. -/
theorem knill_chain (S : StabCode ι) (mx mz : ι → F2) (G Mx Mz Cf R : Pauli (Fin 3 × ι))
    (E : Pauli ι) (a₁ a₂ : Symp ι F2) (χ : (ι → F2) → ℂ) :
    contract (knillEquiv ι) mz mx *ᵥ (Pauli.toMatrix Cf *ᵥ (Pauli.toMatrix R *ᵥ
      (Pauli.toMatrix Mz *ᵥ (Pauli.toMatrix Mx *ᵥ (Pauli.toMatrix G *ᵥ (cnotMat 0 1 *ᵥ
        tensor (dataAncEquiv ι) (Pauli.toMatrix E *ᵥ χ) (Pauli.toMatrix (glueP (pairEquiv ι)
          (GenPauli.ofSymp a₁) (GenPauli.ofSymp a₂)) *ᵥ bellState S))))))) =
      knillAmp mx mz (knillTotal G Mx Mz Cf R E a₁ a₂) •
        (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 (knillTotal G Mx Mz Cf R E a₁ a₂))) *ᵥ
          (S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp
            (knillRecord mx mz (knillTotal G Mx Mz Cf R E a₁ a₂))) *ᵥ χ))) := by
  rw [toMatrix_glueP_mulVec_tensor (dataAncEquiv ι) _ (by simp [glueP])]
  simp only [cnotMat_mulVec_toMatrix (show (0 : Fin 3) ≠ 1 by decide), toMatrix_mulVec_toMatrix]
  rw [contract_mulVec_toMatrix, knill_contract_ideal, Matrix.mulVec_smul, smul_smul]
  rfl

/-- The branch of the frame Knill EC gadget read off a Pauli branch of the circuit: the branch
`φb` of the Bell-pair preparation, the blocks of the layers of faults (the flips of the `Z`
measurement of block `1` are the `X` parts of `Mz`, those of the `X` measurement of the data the
`Z` parts of `Mx`) and the ideal Bell record `ρ₀`. -/
def knillFaults (S : StabCode ι) {Φb : Type*} (φb : Φb) (G Mx Mz Cf : Pauli (Fin 3 × ι))
    (ρ₀ : Symp.dual S.hat) : KnillECFaults S.hat Φb where
  bell := φb
  meas := ⟨blkSymp 0 G, blkSymp 1 G, fun i => Mz.x (1, i), fun i => Mx.z (0, i)⟩
  corr := blkSymp 2 Cf
  ρ₀ := ρ₀

/-- **The frame of a Pauli branch of the Knill circuit is the frame of the Knill gadget**, up to
the correction `δ (syn M ρ₀)` of the ideal record: when `ρ₀` is the shifted Bell record, the
output frame of `knillEC` on the branch `knillFaults` is the output block of the total Pauli
operator plus `ρ₀ + δ (syn M ρ₀)`. -/
theorem knillEC_out_knillFaults (S : StabCode ι) (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) {Φb : Type*} (Gb : TwoPrepGadget ι Φb) (φb : Φb)
    (G Mx Mz Cf : Pauli (Fin 3 × ι)) (E : Pauli ι) (mx mz : ι → F2) (ρ₀ : Symp.dual S.hat)
    (hG : ∀ i, G.x (2, i) = 0 ∧ G.z (2, i) = 0)
    (hMx : ∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0))
    (hMz : ∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0))
    (hCf : ∀ i, (Cf.x (0, i) = 0 ∧ Cf.z (0, i) = 0) ∧ (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0))
    (hρ : (ρ₀ : Symp ι F2) = knillRecord mx mz (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E
      (Gb.out φb).1 (Gb.out φb).2)) :
    (knillEC S.hat M δ Gb).out E.toSymp (knillFaults S φb G Mx Mz Cf ρ₀) =
      blkSymp 2 (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E (Gb.out φb).1 (Gb.out φb).2) +
        (ρ₀ : Symp ι F2) + δ (syn M ρ₀) := by
  have hR : (ρ₀ : Symp ι F2) + bellRecord E.toSymp (Gb.out φb).1
      (knillFaults S φb G Mx Mz Cf ρ₀).meas = Symp.mk mx mz := by
    rw [hρ]
    apply Symp.ext_xz <;> funext i <;>
      simp only [knillRecord, knillTotal, knillCorr, blockPauli, Fin.isValue, Symp.x_apply,
        Pi.add_apply, Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x,
        GenPauli.ofSymp_z, GenPauli.ofSymp_phase, GenPauli.mul_x, cnotConj_x, Fin.reduceEq,
        ↓reduceIte, cnotMap, dataAncEquiv_symm_one, Sum.elim_inr, pairEquiv_symm_zero, Sum.elim_inl,
        dataAncEquiv_symm_zero, zero_add, GenPauli.mul_z, cnotConj_z, cnotAdj, bellRecord,
        GenPauli.toSymp, knillFaults, blkSymp, Symp.x_mk, Symp.z_mk, hCf i, hMx i, hMz i] <;>
      f2_abel
  have hB : blkSymp 2 (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E (Gb.out φb).1
      (Gb.out φb).2) = blkSymp 2 Cf + (Symp.mk mx mz + δ (syn M (Symp.mk mx mz))) +
        (Gb.out φb).2 := by
    apply Symp.ext_xz <;> funext i <;>
      simp only [blkSymp, knillTotal, knillCorr, blockPauli, Fin.isValue, Symp.x_apply,
        Pi.add_apply, Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x,
        GenPauli.ofSymp_z, GenPauli.ofSymp_phase, GenPauli.mul_x, cnotConj_x, ↓reduceIte, cnotMap,
        dataAncEquiv_symm_two, Sum.elim_inr, pairEquiv_symm_one, Fin.reduceEq, add_zero,
        GenPauli.mul_z, cnotConj_z, cnotAdj, hMz i, hMx i, hG i, zero_add] <;>
      f2_abel
  change (Gb.out φb).2 + (((ρ₀ : Symp ι F2) + bellRecord E.toSymp (Gb.out φb).1
      (knillFaults S φb G Mx Mz Cf ρ₀).meas) + δ (syn M ((ρ₀ : Symp ι F2) +
        bellRecord E.toSymp (Gb.out φb).1 (knillFaults S φb G Mx Mz Cf ρ₀).meas))) +
      ((ρ₀ : Symp ι F2) + δ (syn M ρ₀)) + blkSymp 2 Cf = _
  rw [hR, hB]
  f2_abel

theorem knillBody_pauli (R : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
    (P : ι ⊕ (ι ⊕ (ι ⊕ ι)) → Pauli (Fin 3 × ι)) :
    knillBody R (fun l => Pauli.toMatrix (P l)) =
      Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inr (Sum.inr i)))) * R *
        (Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inr (Sum.inl i)))) * 1) *
        (Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inl i))) * 1) *
        (Pauli.toMatrix (lprod fun i => P (Sum.inl i)) * cnotMat 0 1) := by
  simp only [knillBody, mlSumElim_apply, seqBil, LinearMap.flip_apply, LinearMap.mul_apply',
    layer_pauli]

omit [Fintype ι] [DecidableEq ι] in
/-- The number of locations of a fault path of the Knill circuit is the sum over its five kinds
of locations. -/
theorem card_knillLoc (Φ : Finset (KnillLoc ι Lb)) :
    Φ.card = Φ.toLeft.card + Φ.toRight.toLeft.card + Φ.toRight.toRight.toLeft.card +
      Φ.toRight.toRight.toRight.toLeft.card + Φ.toRight.toRight.toRight.toRight.card := by
  have h1 := Φ.card_toLeft_add_card_toRight
  have h2 := Φ.toRight.card_toLeft_add_card_toRight
  have h3 := Φ.toRight.toRight.card_toLeft_add_card_toRight
  have h4 := Φ.toRight.toRight.toRight.card_toLeft_add_card_toRight
  omega

/-- **The layers of a Pauli branch.** Let the Pauli branches of the preparation circuit `Pb`
realize a frame preparation gadget `Gb` of the ancilla `Γ`. Then every Pauli branch, on a fault path
`Φ`, of the transversal Bell measurement followed by the correction `R` is described by a branch
`φb` of the ancilla preparation, an amplitude `cb` and the layers `G`, `Mx`, `Mz`, `Cf` of faults,
each supported on its blocks, with at most `#Φ` faults in all. The Knill circuit and the
gate-teleportation circuit are the cases `R = knillCorr M δ mx mz` and
`R = teleCorr M δ w mx mz`. -/
theorem exists_layers_of_isPauliFault {Φb : Type*} {Gb : TwoPrepGadget ι Φb}
    {Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)} {Γ : (Fin 2 × ι → F2) → ℂ}
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (Fin 2 × ι)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoPrep Gb Ψ.card Γ (Pb.pauliBranch Pf))
    (R : Pauli (Fin 3 × ι)) (mx mz : ι → F2) {Φ : Finset (KnillLoc ι Lb)}
    {Pf : KnillLoc ι Lb → Pauli (Fin 3 × ι)}
    (hPf : (ecCircuit (knillSupp Pb) (knillAnc Pb) (knillBody (Pauli.toMatrix R))
      (contract (knillEquiv ι) mz mx)).IsPauliFault Φ Pf) :
    ∃ (φb : Φb) (G Mx Mz Cf : Pauli (Fin 3 × ι)) (cb : ℂ),
      Gb.faults φb + (gateCount (blkSymp 0 G) (blkSymp 1 G) +
        hammingNorm (fun i => Mz.x (1, i)) + hammingNorm (fun i => Mx.z (0, i))) +
        Symp.weight (blkSymp 2 Cf) ≤ Φ.card ∧
      (∀ i, G.x (2, i) = 0 ∧ G.z (2, i) = 0) ∧
      (∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0)) ∧
      (∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0)) ∧
      (∀ i, (Cf.x (0, i) = 0 ∧ Cf.z (0, i) = 0) ∧ (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0)) ∧
      ∀ ψ : (ι → F2) → ℂ,
        (ecCircuit (knillSupp Pb) (knillAnc Pb) (knillBody (Pauli.toMatrix R))
          (contract (knillEquiv ι) mz mx)).pauliBranch Pf *ᵥ ψ =
          cb • (contract (knillEquiv ι) mz mx *ᵥ (Pauli.toMatrix Cf *ᵥ (Pauli.toMatrix R *ᵥ
            (Pauli.toMatrix Mz *ᵥ (Pauli.toMatrix Mx *ᵥ (Pauli.toMatrix G *ᵥ (cnotMat 0 1 *ᵥ
              tensor (dataAncEquiv ι) ψ (Pauli.toMatrix (glueP (pairEquiv ι)
                (GenPauli.ofSymp (Gb.out φb).1) (GenPauli.ofSymp (Gb.out φb).2)) *ᵥ Γ)))))))) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  have he : Function.Injective fun p : Fin 2 × ι => ((p.1.succ, p.2) : Fin 3 × ι) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Prod.mk.injEq, Fin.succ_inj] at h
    rw [h.1, h.2]
  obtain ⟨hFb, hrb⟩ := prep_restrict_of_injective Pb he (Pf := fun l => Pf (Sum.inl l))
    (Φ' := Φ.toLeft) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨φb, hφb, cb, hb⟩ := hPb _ _ hFb
  set G := lprod fun i => Pf (Sum.inr (Sum.inl i))
  set Mx := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))
  set Mz := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  set Cf := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  have L1 : IsLayer (fun i => Pf (Sum.inr (Sum.inl i))) Φ.toRight.toLeft {0, 1} :=
    isLayer_of (fun i => {(0, i), (1, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> simp)
  have L2 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))) Φ.toRight.toRight.toLeft {0} :=
    isLayer_of (fun i => {(0, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  have L3 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
      Φ.toRight.toRight.toRight.toLeft {1} :=
    isLayer_of (fun i => {(1, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  have L4 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
      Φ.toRight.toRight.toRight.toRight {2} :=
    isLayer_of (fun i => {(2, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  refine ⟨φb, G, Mx, Mz, Cf, cb, ?_, fun i => L1.eq_zero (Or.inr (by decide)),
    fun i => ⟨L2.eq_zero (Or.inr (by decide)), L2.eq_zero (Or.inr (by decide))⟩,
    fun i => ⟨L3.eq_zero (Or.inr (by decide)), L3.eq_zero (Or.inr (by decide))⟩,
    fun i => ⟨L4.eq_zero (Or.inr (by decide)), L4.eq_zero (Or.inr (by decide))⟩, fun ψ => ?_⟩
  · have c1 : gateCount (blkSymp 0 G) (blkSymp 1 G) ≤ Φ.toRight.toLeft.card :=
      L1.gateCount_le 0 1
    have c2 : hammingNorm (fun i => Mx.z (0, i)) ≤ Φ.toRight.toRight.toLeft.card :=
      (L2.hammingNorm_le 0).2
    have c3 : hammingNorm (fun i => Mz.x (1, i)) ≤ Φ.toRight.toRight.toRight.toLeft.card :=
      (L3.hammingNorm_le 1).1
    have c4 : Symp.weight (blkSymp 2 Cf) ≤ Φ.toRight.toRight.toRight.toRight.card :=
      L4.weight_le 2
    have hc := card_knillLoc Φ
    omega
  · have hanc : knillAnc Pb (fun l => Pauli.toMatrix (Pf (Sum.inl l))) =
        cb • (Pauli.toMatrix (glueP (pairEquiv ι) (GenPauli.ofSymp (Gb.out φb).1)
          (GenPauli.ofSymp (Gb.out φb).2)) *ᵥ Γ) := by
      rw [← hb]
      exact congrArg Pb.eval hrb
    have hbody : knillBody (Pauli.toMatrix R) (fun l => Pauli.toMatrix (Pf (Sum.inr l))) =
        Pauli.toMatrix Cf * Pauli.toMatrix R * (Pauli.toMatrix Mz * 1) *
          (Pauli.toMatrix Mx * 1) * (Pauli.toMatrix G * cnotMat 0 1) :=
      knillBody_pauli _ _
    rw [ecCircuit_pauliBranch, hbody, hanc, map_smul, Matrix.mul_smul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, embedLin_mulVec]
    simp only [Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- **The Pauli branches of the Knill EC circuit realize the frame Knill gadget.** Let the
generators `M` lie in the stabilizer space of the code `S`, let the decoder `δ` correct the
trivial syndrome by a stabilizer, and let the Pauli branches of the Bell-pair preparation circuit
`Pb` realize a frame preparation gadget `Gb` of the encoded Bell pair. Then for every Bell record
`(mx | mz)`, every Pauli branch of the Knill circuit on a fault path `Φ` realizes the frame gadget
`knillEC S.hat M δ Gb` with `#Φ` faults. -/
theorem knillCircuit_realizesEC (S : StabCode ι) (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) {Φb : Type*} {Gb : TwoPrepGadget ι Φb}
    {Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)} (hM : ∀ j, M j ∈ S.hat)
    (hδ0 : δ 0 ∈ S.hat)
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (Fin 2 × ι)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoPrep Gb Ψ.card (bellState S) (Pb.pauliBranch Pf))
    (mx mz : ι → F2) {Φ : Finset (KnillLoc ι Lb)} {Pf : KnillLoc ι Lb → Pauli (Fin 3 × ι)}
    (hPf : (knillCircuit M δ Pb mx mz).IsPauliFault Φ Pf) :
    RealizesEC S (knillEC S.hat M δ Gb) Φ.card ((knillCircuit M δ Pb mx mz).pauliBranch Pf) := by
  obtain ⟨φb, G, Mx, Mz, Cf, cb, hcard, hG, hMx, hMz, hCf, hval⟩ :=
    exists_layers_of_isPauliFault hPb (knillCorr M δ mx mz) mx mz hPf
  have hcount : ∀ ρ₀, (knillEC S.hat M δ Gb).faults (knillFaults S φb G Mx Mz Cf ρ₀) ≤
      Φ.card := fun _ => hcard
  -- the value of the branch
  have hbranch : ∀ E : Pauli ι, ∀ χ : (ι → F2) → ℂ,
      (knillCircuit M δ Pb mx mz).pauliBranch Pf *ᵥ (Pauli.toMatrix E *ᵥ χ) =
        (cb * knillAmp mx mz (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E (Gb.out φb).1
          (Gb.out φb).2)) •
          (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 (knillTotal G Mx Mz Cf
            (knillCorr M δ mx mz) E (Gb.out φb).1 (Gb.out φb).2))) *ᵥ
            (S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (knillRecord mx mz
              (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E (Gb.out φb).1
                (Gb.out φb).2))) *ᵥ χ))) := by
    intro E χ
    rw [knillCircuit, hval, knill_chain, smul_smul]
  intro E
  by_cases hρ : knillRecord mx mz (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E (Gb.out φb).1
    (Gb.out φb).2) ∈ Symp.dual S.hat
  · obtain ⟨c1, hc1⟩ := toMatrix_ofSymp_mul (blkSymp 2 (knillTotal G Mx Mz Cf
      (knillCorr M δ mx mz) E (Gb.out φb).1 (Gb.out φb).2)) (knillRecord mx mz
        (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E (Gb.out φb).1 (Gb.out φb).2))
    have hs : δ (syn M (knillRecord mx mz (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E
        (Gb.out φb).1 (Gb.out φb).2))) ∈ S.hat := by
      rw [syn_eq_zero_of_mem_dual hM hρ]
      exact hδ0
    obtain ⟨c2, hc2⟩ := frameState_add_of_mem_hat hs (blkSymp 2 (knillTotal G Mx Mz Cf
      (knillCorr M δ mx mz) E (Gb.out φb).1 (Gb.out φb).2) + knillRecord mx mz
        (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E (Gb.out φb).1 (Gb.out φb).2))
    refine ⟨knillFaults S φb G Mx Mz Cf ⟨_, hρ⟩, hcount _, cb * knillAmp mx mz
      (knillTotal G Mx Mz Cf (knillCorr M δ mx mz) E (Gb.out φb).1 (Gb.out φb).2) * c1 * c2,
      fun χ hχ => ?_⟩
    rw [hbranch E χ, projector_mulVec_toMatrix_of_mem S hχ hρ, Matrix.mulVec_mulVec, hc1,
      Matrix.smul_mulVec, ← frameState, hc2 χ hχ, knillEC_out_knillFaults S M δ Gb φb G Mx Mz Cf
        E mx mz _ hG hMx hMz hCf rfl, smul_smul, smul_smul, mul_assoc]
  · refine ⟨knillFaults S φb G Mx Mz Cf 0, hcount _, 0, fun χ hχ => ?_⟩
    rw [hbranch E χ, projector_mulVec_toMatrix_of_notMem S hχ hρ, Matrix.mulVec_zero, smul_zero,
      zero_smul]

end Knill


/-! ### Theorem 12.6 in Hilbert space for the Knill circuit -/

section KnillHilbert

variable {ι Lb κ' lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Theorem 12.6 in Hilbert space for the Knill EC circuit, arbitrary CP faults.** Let the
generators `M` span the stabilizer space of a code `S` of distance at least `2 t + 1`, `δ` a
syndrome decoder, and `Pb` a preparation circuit of the encoded Bell pair whose Pauli branches
realize a frame preparation gadget `Gb` satisfying PPP and PCP. For every Bell record
`(mx | mz)`, every fault path `Φ` of the Knill EC circuit (Bell-pair preparation, Bell
measurement and correction locations) and every choice of Kraus operators of arbitrary CP maps
at the locations of `Φ`, the Kraus operator of the noisy Knill EC circuit (from the data block to
the output block) satisfies the Hilbert ECRP and ECCP with `#Φ` faults, for every frame of least
weight of the code. -/
theorem knillCircuit_hilbert_isFTECH [Fintype κ] [DecidableEq κ] {S : StabCode ι}
    {M : κ' → Symp ι F2} {t : ℕ} {δ : (κ' → F2) → Symp ι F2} {Φb : Type*}
    {Gb : TwoPrepGadget ι Φb} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ) (hGP : Gb.IsPPP S.hat t)
    (hGC : Gb.IsPCP (bellHat S.hat) t) [Finite Lb]
    {Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)}
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (Fin 2 × ι)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoPrep Gb Ψ.card (bellState S) (Pb.pauliBranch Pf))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (mx mz : ι → F2) {Φ : Finset (KnillLoc ι Lb)} {A : KnillLoc ι Lb → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (knillCircuit M δ Pb mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((knillCircuit M δ Pb mx mz).krausOp K a) Φ.card :=
  isFTECH_of_realizesEC' _ F z hMin hd
    (knillEC_isFTEC S.hat_le_dual hM (StabCode.distGE_iff_frame.1 hd) hδ hGP hGC)
    (fun _ hPf => knillCircuit_realizesEC S M δ (generators_mem hM)
      (hδ.zero_mem hM (StabCode.distGE_iff_frame.1 hd)) hPb mx mz hPf) (hK a)

/-- **The ideal preparation of a two-block state with a fault location on each qubit realizes
`TwoPrepGadget.idealWithError`.** -/
theorem idealPrep_realizesTwoPrep (Γ : (Fin 2 × ι → F2) → ℂ) {Ψ : Finset (Fin 2 × ι)}
    {Pf : Fin 2 × ι → Pauli (Fin 2 × ι)} (hPf : (idealPrep Γ).IsPauliFault Ψ Pf) :
    RealizesTwoPrep (TwoPrepGadget.idealWithError ι) Ψ.card Γ
      ((idealPrep Γ).pauliBranch Pf) := by
  set L := lprod Pf
  set u : Symp ι F2 := Symp.block 0 L.toSymp
  set v : Symp ι F2 := Symp.block 1 L.toSymp
  have hL : L.toSymp = (glueP (pairEquiv ι) (GenPauli.ofSymp u) (GenPauli.ofSymp v)).toSymp := by
    funext j
    rcases j with ⟨b, i⟩ | ⟨b, i⟩ <;> fin_cases b <;> rfl
  obtain ⟨c0, hc0⟩ := exists_eq_scalar_mul_of_toSymp_eq hL
  refine ⟨(u, v), ?_, Complex.I ^ c0.val, ?_⟩
  · change Symp.weight u + Symp.weight v ≤ Ψ.card
    have hw : Symp.weight L.toSymp = Symp.weight u + Symp.weight v := by
      rw [Symp.weight_eq_sum_block, Fin.sum_univ_two]
    rw [← hw]
    exact Finset.card_le_card (idealPrep_support hPf)
  · change applyLin Γ (prodML _ _ fun l => Pauli.toMatrix (Pf l)) = _
    rw [prodML_toMatrix_lprod]
    change Pauli.toMatrix L *ᵥ Γ = _
    rw [hc0, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    rfl

/-- **Theorem 12.6 in Hilbert space, unconditionally.** For every stabilizer code of distance at
least `2 t + 1`, the Knill EC circuit with the minimum-weight decoder (for the whole stabilizer as
generating family) and with the encoded Bell pair from its ideal preparation followed by a fault
location on each of its qubits satisfies the Hilbert ECRP and ECCP: for every Bell record, every
fault path `Φ` and every choice of Kraus operators of arbitrary CP maps at the locations of `Φ`,
its Kraus operator is a Hilbert FTEC branch with `#Φ` faults, for every frame of least weight. -/
theorem knillCircuit_ideal_hilbert_isFTECH [Fintype κ] [DecidableEq κ] (S : StabCode ι)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (mx mz : ι → F2) {Φ : Finset (KnillLoc ι (Fin 2 × ι))}
    {A : KnillLoc ι (Fin 2 × ι) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (knillCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      (idealPrep (bellState S)) mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((knillCircuit (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (idealPrep (bellState S)) mx mz).krausOp K a) Φ.card :=
  knillCircuit_hilbert_isFTECH (span_range_subtype_val S.hat) hd
    (isSympDecoder_minWeightSympDecoder _ t) (TwoPrepGadget.idealWithError_isPPP _ t)
    (TwoPrepGadget.idealWithError_isPCP _ t) (fun _ _ hPf => idealPrep_realizesTwoPrep _ hPf)
    F z hMin mx mz hK a

end KnillHilbert

end ECCircuit

end PauliFrame

/-! ### Knill error correction as code conversion (Pauli-frame model) -/

namespace PauliFrame

variable {ι ι₂ κ Φb : Type*} [Fintype ι] [Fintype ι₂] {V : Submodule F2 (Symp ι F2)}
  {V₂ : Submodule F2 (Symp ι₂ F2)}

/-- **A logical correspondence between two stabilizer codes** with stabilizer spaces `V` (on the
qubits `ι`) and `V₂` (on the qubits `ι₂`): a linear map of Pauli frames sending the normalizer of
the first code into the normalizer of the second and its stabilizer into the stabilizer. It
identifies the logical Pauli operators of the two codes; for two copies of one code the identity
is one (`LogicalMap.id`). -/
structure LogicalMap (V : Submodule F2 (Symp ι F2)) (V₂ : Submodule F2 (Symp ι₂ F2)) where
  /-- The map of Pauli frames. -/
  toLin : Symp ι F2 →ₗ[F2] Symp ι₂ F2
  /-- Logical operators go to logical operators. -/
  map_dual : ∀ u ∈ Symp.dual V, toLin u ∈ Symp.dual V₂
  /-- Stabilizers go to stabilizers. -/
  map_stab : ∀ u ∈ V, toLin u ∈ V₂

/-- The identity correspondence between two copies of one code. -/
def LogicalMap.id (V : Submodule F2 (Symp ι F2)) : LogicalMap V V where
  toLin := LinearMap.id
  map_dual _ h := h
  map_stab _ h := h

/-- **The stabilizer space of the encoded Bell pair across two codes** `∑_j |j̄⟩_1 |λ(j)⟩_2`:
pairs `(u, w)` of normalizer elements of the two codes with `λ u + w` in the stabilizer of the
second code. For `λ = id` it is `PauliFrame.bellHat V`. -/
def bellHat₂ (L : LogicalMap V V₂) : Submodule F2 (Symp ι F2 × Symp ι₂ F2) where
  carrier := {p | p.1 ∈ Symp.dual V ∧ p.2 ∈ Symp.dual V₂ ∧ L.toLin p.1 + p.2 ∈ V₂}
  add_mem' {p q} hp hq := by
    refine ⟨(Symp.dual V).add_mem hp.1 hq.1, (Symp.dual V₂).add_mem hp.2.1 hq.2.1, ?_⟩
    have e : L.toLin (p + q).1 + (p + q).2 = (L.toLin p.1 + p.2) + (L.toLin q.1 + q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      f2_abel
    rw [e]
    exact V₂.add_mem hp.2.2 hq.2.2
  zero_mem' := ⟨(Symp.dual V).zero_mem, (Symp.dual V₂).zero_mem, by simp⟩
  smul_mem' c p hp := by
    refine ⟨(Symp.dual V).smul_mem c hp.1, (Symp.dual V₂).smul_mem c hp.2.1, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add]
    exact V₂.smul_mem c hp.2.2

theorem bellHat₂_id : bellHat₂ (LogicalMap.id V) = bellHat V := rfl

/-- A preparation gadget for two blocks of two codes in the Pauli-frame model. -/
structure TwoCodePrepGadget (ι ι₂ Φ : Type*) [Fintype ι] [Fintype ι₂] where
  /-- The Pauli frames of the two output blocks. -/
  out : Φ → Symp ι F2 × Symp ι₂ F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- PPP for a two-code preparation gadget: each output block passes the `s`-filter of its
code. -/
def TwoCodePrepGadget.IsPPP (G : TwoCodePrepGadget ι ι₂ Φb) (V : Submodule F2 (Symp ι F2))
    (V₂ : Submodule F2 (Symp ι₂ F2)) (t : ℕ) : Prop :=
  ∀ φ, G.faults φ ≤ t →
    PassesFilter V (G.faults φ) (G.out φ).1 ∧ PassesFilter V₂ (G.faults φ) (G.out φ).2

/-- PCP for a two-code preparation gadget with target stabilizer space `T`. -/
def TwoCodePrepGadget.IsPCP (G : TwoCodePrepGadget ι ι₂ Φb)
    (T : Submodule F2 (Symp ι F2 × Symp ι₂ F2)) (t : ℕ) : Prop :=
  ∀ φ, G.faults φ ≤ t → ∃ f₁ : Symp ι F2, ∃ f₂ : Symp ι₂ F2, Symp.weight f₁ ≤ t ∧
    Symp.weight f₂ ≤ t ∧ ((G.out φ).1 + f₁, (G.out φ).2 + f₂) ∈ T

/-- PPP and PCP for a Bell-pair preparation across two codes of distance at least `2 t + 1`:
with `s ≤ t` faults each block carries at most `s` errors away from the encoded Bell pair. -/
theorem TwoCodePrepGadget.exists_bellHat₂ {G : TwoCodePrepGadget ι ι₂ Φb} {t : ℕ}
    {L : LogicalMap V V₂} (hd : DistGE V (2 * t + 1)) (hd₂ : DistGE V₂ (2 * t + 1))
    (hP : G.IsPPP V V₂ t) (hC : G.IsPCP (bellHat₂ L) t) (φ : Φb) (hφ : G.faults φ ≤ t) :
    ∃ f₁ : Symp ι F2, ∃ f₂ : Symp ι₂ F2, Symp.weight f₁ ≤ G.faults φ ∧
      Symp.weight f₂ ≤ G.faults φ ∧ ((G.out φ).1 + f₁, (G.out φ).2 + f₂) ∈ bellHat₂ L := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := hC φ hφ
  obtain ⟨⟨g₁, hg₁, hm₁⟩, ⟨g₂, hg₂, hm₂⟩⟩ := hP φ hφ
  have h₁ : f₁ + g₁ ∈ V := by
    refine hd _ ?_ (lt_of_le_of_lt ((Symp.weight_add_le _ _).trans (Nat.add_le_add hf₁ hg₁))
      (by omega))
    have : f₁ + g₁ = ((G.out φ).1 + f₁) + ((G.out φ).1 + g₁) := by f2_abel
    rw [this]
    exact (Symp.dual V).add_mem hb.1 hm₁
  have h₂ : f₂ + g₂ ∈ V₂ := by
    refine hd₂ _ ?_ (lt_of_le_of_lt ((Symp.weight_add_le _ _).trans (Nat.add_le_add hf₂ hg₂))
      (by omega))
    have : f₂ + g₂ = ((G.out φ).2 + f₂) + ((G.out φ).2 + g₂) := by f2_abel
    rw [this]
    exact (Symp.dual V₂).add_mem hb.2.1 hm₂
  refine ⟨g₁, g₂, hg₁, hg₂, hm₁, hm₂, ?_⟩
  have : L.toLin ((G.out φ).1 + g₁) + ((G.out φ).2 + g₂) =
      (L.toLin ((G.out φ).1 + f₁) + ((G.out φ).2 + f₂)) + L.toLin (f₁ + g₁) + (f₂ + g₂) := by
    simp only [map_add]
    f2_abel
  change L.toLin ((G.out φ).1 + g₁) + ((G.out φ).2 + g₂) ∈ V₂
  rw [this]
  exact V₂.add_mem (V₂.add_mem hb.2.2 (L.map_stab _ h₁)) h₂

/-- A code-conversion gadget in the Pauli-frame model: a gadget from a block of one code (qubits
`ι`) to a block of another code (qubits `ι₂`). -/
structure ConvGadget (ι ι₂ Φ : Type*) [Fintype ι] [Fintype ι₂] where
  /-- The Pauli frame of the output block as a function of the input frame. -/
  out : Symp ι F2 → Φ → Symp ι₂ F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- **A fault-tolerant error-correcting code conversion** (Definitions 10.17–10.18 for a gadget
changing the code along the logical correspondence `L`): with `s ≤ t` faults the output passes
the `s`-filter of the second code (ECRP), and an input at most `r` errors away from the logical
frame `l`, `r + s ≤ t`, gives an output that decodes to `L l` in the second code (ECCP). -/
structure ConvGadget.IsFTConv {Φ : Type*} (G : ConvGadget ι ι₂ Φ) (V : Submodule F2 (Symp ι F2))
    (V₂ : Submodule F2 (Symp ι₂ F2)) (L : LogicalMap V V₂) (t : ℕ) : Prop where
  ecrp : ∀ (e : Symp ι F2) (φ : Φ), G.faults φ ≤ t → PassesFilter V₂ (G.faults φ) (G.out e φ)
  eccp : ∀ (r : ℕ) (e l : Symp ι F2) (φ : Φ), l ∈ Symp.dual V → Decodes V r e l →
    r + G.faults φ ≤ t → Decodes V₂ t (G.out e φ) (L.toLin l)

/-- The branch of a Knill code-conversion gadget: the branch of the Bell-pair preparation, the
faults of the transversal Bell measurement, the faults on the output block during the
correction, and the ideal Bell record. -/
structure KnillConvFaults (V : Submodule F2 (Symp ι F2)) (ι₂ Φb : Type*) where
  /-- The branch of the Bell-pair preparation. -/
  bell : Φb
  /-- The faults of the transversal Bell measurement. -/
  meas : BellFaults ι
  /-- The faults on the output block during the correction. -/
  corr : Symp ι₂ F2
  /-- The ideal Bell record. -/
  ρ₀ : Symp.dual V

variable [DecidableEq ι]

/-- **Knill error correction with code conversion** (Gottesman, Section 12.4.1, footnote): the
data, encoded in the first code, is teleported into the second block of an encoded Bell pair
whose second block is encoded in the second code. The Bell record is decoded in the first code
and the corrected record, a logical operator of the first code, is applied to the output block as
the corresponding logical operator `L (·)` of the second code. -/
def knillConv (V : Submodule F2 (Symp ι F2)) (M : κ → Symp ι F2) (δ : (κ → F2) → Symp ι F2)
    (L : LogicalMap V V₂) (Gb : TwoCodePrepGadget ι ι₂ Φb) :
    ConvGadget ι ι₂ (KnillConvFaults V ι₂ Φb) where
  out e φ :=
    (Gb.out φ.bell).2 +
      L.toLin (((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas) +
        δ (syn M ((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas))) +
      L.toLin ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) + φ.corr
  faults φ := Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr

/-- **Knill EC converts codes fault-tolerantly** (Gottesman, Section 12.4.1, footnote; Theorem
12.6 for two codes). Let the generators `M` span the stabilizer space `V` of a code of distance at
least `2 t + 1`, `δ` a syndrome decoder, `V₂` the stabilizer space of a second code of distance at
least `2 t + 1`, `L` a logical correspondence, and let the Bell-pair preparation across the two
codes satisfy PPP and PCP. Then Knill EC with the second Bell block in the second code is a
fault-tolerant error-correcting code conversion along `L`. -/
theorem knillConv_isFTConv {M : κ → Symp ι F2} {t : ℕ} {δ : (κ → F2) → Symp ι F2}
    {L : LogicalMap V V₂} {Gb : TwoCodePrepGadget ι ι₂ Φb} (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range M) = V) (hd : DistGE V (2 * t + 1))
    (hd₂ : DistGE V₂ (2 * t + 1)) (hδ : IsSympDecoder M t δ) (hGP : Gb.IsPPP V V₂ t)
    (hGC : Gb.IsPCP (bellHat₂ L) t) : (knillConv V M δ L Gb).IsFTConv V V₂ L t := by
  have hρ : ∀ ρ₀ : Symp.dual V, (ρ₀ : Symp ι F2) + δ (syn M ρ₀) ∈ Symp.dual V := by
    intro ρ₀
    rw [syn_eq_zero_of_mem_dual (generators_mem hM) ρ₀.property]
    exact (Symp.dual V).add_mem ρ₀.property (hV (hδ.zero_mem hM hd))
  refine ⟨fun e φ hφ => ?_, fun r e l φ hl hdec hrs => ?_⟩
  · -- ECRP
    change Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr ≤ t at hφ
    obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := Gb.exists_bellHat₂ hd hd₂ hGP hGC φ.bell (by omega)
    refine ⟨f₂ + φ.corr, ?_, ?_⟩
    · have := Symp.weight_add_le f₂ φ.corr
      change Symp.weight (f₂ + φ.corr) ≤ Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr
      omega
    · change (Gb.out φ.bell).2 +
        L.toLin (((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas) +
          δ (syn M ((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas))) +
        L.toLin ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) + φ.corr + (f₂ + φ.corr) ∈ Symp.dual V₂
      generalize (φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas = R
      have h1 := L.map_dual _ (hδ.add_mem_dual hM R)
      have h2 := L.map_dual _ (hρ φ.ρ₀)
      generalize L.toLin (R + δ (syn M R)) = D at h1 ⊢
      generalize L.toLin ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) = D₀ at h2 ⊢
      have : (Gb.out φ.bell).2 + D + D₀ + φ.corr + (f₂ + φ.corr) =
          ((Gb.out φ.bell).2 + f₂) + D + D₀ := by f2_abel
      rw [this]
      exact (Symp.dual V₂).add_mem ((Symp.dual V₂).add_mem hb.2.1 h1) h2
  · -- ECCP
    change r + (Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr) ≤ t at hrs
    obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := Gb.exists_bellHat₂ hd hd₂ hGP hGC φ.bell (by omega)
    obtain ⟨f, hf, hm⟩ := hdec
    obtain ⟨hb₁, -, hb₁₂⟩ := hb
    have hgb := weight_bellFaults_le φ.meas
    have hδ0 := hδ.zero_mem hM hd
    dsimp only [knillConv, bellRecord]
    rw [syn_eq_zero_of_mem_dual (generators_mem hM) φ.ρ₀.property]
    generalize (Gb.out φ.bell).1 = a₁ at hb₁ hb₁₂ ⊢
    generalize (Gb.out φ.bell).2 = a₂ at hb₁₂ ⊢
    generalize Symp.mk (Symp.x φ.meas.gateAnc + φ.meas.flipX)
      (Symp.z φ.meas.gateData + φ.meas.flipZ) = gb at hgb ⊢
    have hn : (φ.ρ₀ : Symp ι F2) + l + (e + f + l) + (a₁ + f₁) ∈ Symp.dual V :=
      (Symp.dual V).add_mem
        ((Symp.dual V).add_mem ((Symp.dual V).add_mem φ.ρ₀.property hl) (hV hm)) hb₁
    have hsyn : syn M ((φ.ρ₀ : Symp ι F2) + (e + a₁ + gb)) = syn M (f + f₁ + gb) := by
      have : (φ.ρ₀ : Symp ι F2) + (e + a₁ + gb) =
          ((φ.ρ₀ : Symp ι F2) + l + (e + f + l) + (a₁ + f₁)) + (f + f₁ + gb) := by f2_abel
      rw [this, syn_add, syn_eq_zero_of_mem_dual (generators_mem hM) hn, zero_add]
    rw [hsyn]
    have hw : Symp.weight (f + f₁ + gb) ≤ t := by
      have := Symp.weight_add_le (f + f₁) gb
      have := Symp.weight_add_le f f₁
      unfold BellFaults.count at hgb hrs
      omega
    have hcorr := hδ.add_mem hM hd hw
    generalize δ (syn M (f + f₁ + gb)) = D at hcorr ⊢
    refine ⟨f₂ + φ.corr, ?_, ?_⟩
    · have := Symp.weight_add_le f₂ φ.corr
      omega
    · have hin : (e + f + l) + ((f + f₁ + gb) + D) + δ 0 ∈ V :=
        V.add_mem (V.add_mem hm hcorr) hδ0
      have : a₂ + L.toLin ((φ.ρ₀ : Symp ι F2) + (e + a₁ + gb) + D) +
          L.toLin ((φ.ρ₀ : Symp ι F2) + δ 0) + φ.corr + (f₂ + φ.corr) + L.toLin l =
          (L.toLin (a₁ + f₁) + (a₂ + f₂)) +
            L.toLin ((e + f + l) + ((f + f₁ + gb) + D) + δ 0) := by
        simp only [map_add]
        f2_abel
      rw [this]
      exact V₂.add_mem hb₁₂ (L.map_stab _ hin)

/-! ### The hypotheses can be met -/

omit [DecidableEq ι] in
/-- The ideal preparation of a two-code state followed by arbitrary Pauli errors on the two
blocks, with faults the qubits they act on. -/
def TwoCodePrepGadget.idealWithError (ι ι₂ : Type*) [Fintype ι] [Fintype ι₂] :
    TwoCodePrepGadget ι ι₂ (Symp ι F2 × Symp ι₂ F2) where
  out φ := φ
  faults φ := Symp.weight φ.1 + Symp.weight φ.2

omit [DecidableEq ι] in
theorem TwoCodePrepGadget.idealWithError_isPPP (V : Submodule F2 (Symp ι F2))
    (V₂ : Submodule F2 (Symp ι₂ F2)) (t : ℕ) :
    (TwoCodePrepGadget.idealWithError ι ι₂).IsPPP V V₂ t := by
  intro φ _
  refine ⟨⟨φ.1, Nat.le_add_right _ _, ?_⟩, ⟨φ.2, Nat.le_add_left _ _, ?_⟩⟩
  · change φ.1 + φ.1 ∈ Symp.dual V
    rw [f2_add_self]
    exact (Symp.dual V).zero_mem
  · change φ.2 + φ.2 ∈ Symp.dual V₂
    rw [f2_add_self]
    exact (Symp.dual V₂).zero_mem

omit [DecidableEq ι] in
theorem TwoCodePrepGadget.idealWithError_isPCP (L : LogicalMap V V₂) (t : ℕ) :
    (TwoCodePrepGadget.idealWithError ι ι₂).IsPCP (bellHat₂ L) t := by
  intro φ hφ
  change Symp.weight φ.1 + Symp.weight φ.2 ≤ t at hφ
  refine ⟨φ.1, φ.2, by omega, by omega, ?_⟩
  change (φ.1 + φ.1, φ.2 + φ.2) ∈ bellHat₂ L
  rw [f2_add_self, f2_add_self]
  exact (bellHat₂ L).zero_mem

/-- **Code conversion by Knill EC for every pair of codes.** For two stabilizer codes of distance
at least `2 t + 1` and every logical correspondence `L`, Knill EC with the minimum-weight decoder
of the first code and an encoded Bell pair across the two codes from an ideal preparation with
arbitrary errors is a fault-tolerant error-correcting code conversion along `L`. -/
theorem knillConv_idealBell_isFTConv (S : StabCode ι) (S₂ : StabCode ι₂) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (hd₂ : S₂.DistGE (2 * t + 1)) (L : LogicalMap S.hat S₂.hat) :
    (knillConv S.hat (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) L
      (TwoCodePrepGadget.idealWithError ι ι₂)).IsFTConv S.hat S₂.hat L t :=
  knillConv_isFTConv S.hat_le_dual (span_range_subtype_val S.hat)
    (StabCode.distGE_iff_frame.1 hd) (StabCode.distGE_iff_frame.1 hd₂)
    (isSympDecoder_minWeightSympDecoder _ t) (TwoCodePrepGadget.idealWithError_isPPP _ _ t)
    (TwoCodePrepGadget.idealWithError_isPCP L t)

end PauliFrame
