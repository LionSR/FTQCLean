/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WireLifetimes

/-!
# Back-action of two faults and output correction

Two preparation faults that pass both probes, faults with large accepted spread, and the coherent
correction of the output.
-/

/-!
## Coherent correction of factory output errors

The exact polynomial correction acts on the ket before any record is
discarded. Its one-site error result extends by linearity in the error
operator, retaining coherent combinations of distinct Weyl errors.
-/

section

open Matrix ManyBody FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p

/-- The ideal polynomial correction on a single first-block slice, with
both syndrome words retained. The singleton factor is a basis relabeling. -/
noncomputable def correctSlice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (a : W → ℂ) : (W × W) × W → ℂ :=
  fun out => (coherentPolynomialCorrection (R := Unit) (polynomialFourierWeights p α ha h₀)
    (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1)) *ᵥ (fun v => a v.2))
      ((((), out.1.1), out.1.2), out.2)

omit [Fintype I] [DecidableEq I] in
/-- The zero-label input fiber with a singleton reference. -/
private theorem jointZero_eq (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) :
    polynomialJointKet α h₀ d (fun v : Unit × ZMod p => if v.2 = 0 then 1 else 0) =
      fun v => syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup v.2 := by
  funext v
  rw [polynomialJointKet]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrFun (FactoryProbes.labelZero_eq p α h₀ d) v.2

private theorem pauli_mulVec_joint (P : QuditPauli p I) (a : W → ℂ) :
    (fun v : Unit × W => (QuditPauli.toMatrix P *ᵥ a) v.2) =
      QuditPauli.phaseChar p P.phase •
        ((forwardMatrix (dataTranslation (R := Unit) P.x)) *ᵥ
          (referencePhaseError P.z *ᵥ (fun v => a v.2))) := by
  classical
  funext ⟨u, x⟩
  cases u
  have h (y : W) : x = y + P.x ↔ y = x - P.x := by
    rw [eq_comm, eq_sub_iff_add_eq]
  simp only [Matrix.mulVec, dotProduct, QuditPauli.toMatrix_apply, h, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul,
    forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, dataTranslation, referencePhaseError,
    Matrix.kronecker_apply, syndromePhaseError, Fintype.sum_prod_type, Fintype.sum_unique,
    Matrix.one_apply_eq, one_mul]
  simp only [ite_mul, zero_mul, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (x - P.x)]
  · simp [sub_eq_add_neg, ← AddChar.map_sum_eq_prod, mul_assoc]
  · intro y _ hy
    simp [Ne.symm hy, ← sub_eq_add_neg]
  · simp

/-- A scalar-linear error action followed by the actual ideal two-syndrome
correction. This map is linear on operators, hence retains all ket phases. -/
private noncomputable def correctedError (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) : Matrix W W ℂ →ₗ[ℂ] ((W × W) × W → ℂ) where
  toFun E := correctSlice p α ha h₀ d (E *ᵥ syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
  map_add' E F := by
    simp only [Matrix.add_mulVec]
    funext o
    exact congrFun (Matrix.mulVec_add _ _ _) _
  map_smul' g E := by
    simp only [Matrix.smul_mulVec, RingHom.id_apply]
    funext o
    exact congrFun (Matrix.mulVec_smul _ _ _) _

private noncomputable def zeroTensor (S : W → ℂ) : (W × W → ℂ) →ₗ[ℂ] ((W × W) × W → ℂ) where
  toFun η o := S o.1.1 * η (o.1.2, o.2)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- Ideal coherent correction maps the full linear span of one-site
errors on the selected block to encoded zero times live syndrome junk.
This is a statement on amplitudes, including arbitrary interference
between error operators on distinct sites. -/
theorem correctSlice_siteErrors (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (E : Matrix W W ℂ) (hE : E ∈ siteErrors (fun _ : I => ZMod p) 1) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ η : W × W → ℂ, correctSlice p α ha h₀ d (E *ᵥ S) =
      fun out => S out.1.1 * η (out.1.2, out.2) := by
  classical
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  let L := correctedError p α ha h₀ d
  let Z := LinearMap.range (zeroTensor p S)
  suffices h : L E ∈ Z by
    obtain ⟨η, hη⟩ := h
    exact ⟨η, hη.symm⟩
  have hspan := GenPauli.span_toMatrix_weight_le (ι := I) (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) 1
  rw [← hspan] at hE
  change E ∈ Z.comap L
  refine (Submodule.span_le.mpr ?_) hE
  rintro _ ⟨P, hP, rfl⟩
  have hweight : P.support.card ≤ 1 := by
    simpa only [Set.mem_ofPred_eq, GenPauli.weight_eq_card_support] using hP
  have hx : hammingNorm P.x ≤ 1 := by
    apply le_trans (Finset.card_le_card ?_) hweight
    change Finset.univ.filter (P.x · ≠ 0) ⊆ P.support
    intro i hi
    exact GenPauli.mem_support.mpr (Or.inl (Finset.mem_filter.mp hi).2)
  have hz : hammingNorm P.z ≤ 1 := by
    apply le_trans (Finset.card_le_card ?_) hweight
    change Finset.univ.filter (P.z · ≠ 0) ⊆ P.support
    intro i hi
    exact GenPauli.mem_support.mpr (Or.inr (Finset.mem_filter.mp hi).2)
  let c := polynomialFourierWeights p α ha h₀
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  refine ⟨fun o => QuditPauli.phaseChar p P.phase *
    syndromeTarget D.toAddSubgroup (o.1 - weightedFourierPhaseShift p c P.z) *
      syndromeTarget C.toAddSubgroup (o.2 - P.x), ?_⟩
  funext ⟨⟨x, z⟩, y⟩
  have hc := coherentPolynomialCorrection_encoded (p := p) α ha h₀ hm P.x P.z
    (fun v : Unit × ZMod p => if v.2 = 0 then 1 else 0) (by omega) (by omega)
  rw [jointZero_eq p α h₀ d] at hc
  change S x * (_ * _ * _) = (coherentPolynomialCorrection (R := Unit) c C D *ᵥ
    (fun v => (QuditPauli.toMatrix P *ᵥ S) v.2)) ((((), x), z), y)
  rw [pauli_mulVec_joint p, Matrix.mulVec_smul, hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Selected-data delay and terminal flag instrument

An ideal idle is the identity on its addressed dit. A terminal flag
operation is on the already selected flag register. Its entries are
amplitudes with the environment output fixed, not classical bit weights.
The other hardware and all earlier gates are ideal in these fault cases.
-/

section

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.PreparedFactory

variable {I R : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p

/-- An arbitrary one-dit replacement of one selected-data identity
slot, applied after the coherent switch has decided the selected block. -/
noncomputable def selectedIdleFault (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (a : W → ℂ) :
    W → ℂ :=
  placeAt j K *ᵥ a

theorem selectedIdleFault_ideal (j : I) (a : W → ℂ) :
    selectedIdleFault p j 1 a = a := by
  simp [selectedIdleFault, placeAt_one]

/-- The selected-data idle can damage one dit. Correcting the resulting
slice preserves the logical-zero fiber with the syndrome kets live. -/
theorem selectedIdleFault_corrected (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (c : ℂ) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ η : W × W → ℂ, correctSlice p α ha h₀ d (selectedIdleFault p j K (c • S)) =
      fun out => S out.1.1 * η (out.1.2, out.2) := by
  have h : (placeAt j K : Matrix W W ℂ).IsSupportedOn {j} :=
    (ManyBody.mem_supportedOperators_iff (X := fun _ : I => ZMod p)).mp
      (placeAt_mem_supportedOperators (X := fun _ : I => ZMod p) j K)
  dsimp only [selectedIdleFault]
  rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec]
  exact correctSlice_siteErrors p α ha h₀ hm hd _ ((h.smul c).mem_siteErrors (by simp))

/-- A fixed-environment operator on one final flag dit, followed by a
computational-basis read. The surviving record and reference are indexed
by R. All other flag digits are resolved by their ideal readouts. -/
noncomputable def flagReadoutFault (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (a : W → R → W → ℂ) (report : W) (r : R) : W → ℂ :=
  fun x => ∑ b, K (report j) b * a (Function.update report j b) r x

omit [Fintype I] in
theorem flagReadoutFault_ideal (j : I) (a : W → R → W → ℂ) (report : W) (r : R) :
    flagReadoutFault p j 1 a report r = a report r := by
  funext x
  simp [flagReadoutFault, Matrix.one_apply, ite_mul]

/-- The reported flag may differ from the flag used in selection.
A local readout operator combines entire earlier branch kets, and
preserves the one-site error span on their already selected outputs.
K can depend on any fixed output of the readout environment. -/
theorem flagReadoutFault_siteErrors {S : W → ℂ} (j : I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (a : W → R → W → ℂ)
    (E : W → R → Matrix W W ℂ)
    (hE : ∀ f r, E f r ∈ siteErrors (fun _ : I => ZMod p) 1)
    (ha : ∀ f r, a f r = E f r *ᵥ S) (report : W) (r : R) :
    ∃ F : Matrix W W ℂ, F ∈ siteErrors (fun _ : I => ZMod p) 1 ∧
      flagReadoutFault p j K a report r = F *ᵥ S := by
  refine ⟨∑ b, K (report j) b • E (Function.update report j b) r, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hE _ _)
  · simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    funext x
    simp only [flagReadoutFault, ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A preparation in this model is a map from a singleton input, with
a local output ket for each environment record. Any such faulty ket can
be absorbed into the next one-dit gate furnished with the ideal zero
input. This is an exact column law. Its use at a scheduled location
also requires that the gate be the next operation on the dit. -/
theorem initialize_then_gate (K : Matrix (ZMod p) (ZMod p) ℂ) (a : ZMod p → ℂ) :
    (K * Matrix.of (fun i j : ZMod p => if j = 0 then a i else 0)) *ᵥ
      Pi.single (0 : ZMod p) 1 = K *ᵥ a := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  congr 1
  funext i
  change (if (0 : ZMod p) = 0 then a i else 0) = a i
  exact ite_eq_left rfl

/-- The actual input block after one faulty seed initialization.
Every other initialized dit is in the computational zero state. -/
noncomputable def seedInitializationKet (i : I) (a : ZMod p → ℂ) : W → ℂ :=
  fun x => ∏ k, if k = i then a (x k) else (Pi.single (0 : ZMod p) 1 : ZMod p → ℂ) (x k)

/-- The first gate on a seed dit is its onsite Fourier. A fault in
preparing that dit therefore reduces exactly to an already modeled
replacement of that Fourier, including after the full native fill. -/
theorem seedInitialization_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : Fin d) (a : ZMod p → ℂ) :
    FifthPreparation.preparationOp p α ha h₀ e *ᵥ seedInitializationKet p (e j) a =
      locatedPreparation p α ha h₀ e (.seed j)
        (weightedFourier p 1 * Matrix.of (fun i k : ZMod p => if k = 0 then a i else 0)) := by
  classical
  let K := weightedFourier p 1
  let B : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of (fun i k => if k = 0 then a i else 0)
  have ha' : (K * B).col 0 = K *ᵥ a := by
    rw [← Matrix.mulVec_single_one]
    exact initialize_then_gate p K a
  change _ = seedReplacementLinear p α ha h₀ e j (K * B)
  rw [FifthPreparation.preparationOp, ← Matrix.mulVec_mulVec]
  congr 1
  funext x
  change ((FifthPreparation.seedFourier p e).op *ᵥ seedInitializationKet p (e j) a) x =
    seedReplacementColumn p e j (K * B) x
  let v : I → ZMod p → ℂ := fun k => if k = e j then a else Pi.single 0 1
  have hinit : seedInitializationKet p (e j) a = fun y => ∏ k, v k (y k) := by
    funext y
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k = e j <;> simp [v, hk]
  rw [FifthPreparation.seedFourier, QuantumCircuit.UnitaryCircuit.op_onsite, hinit,
    Matrix.piKronecker_mulVec_prod, seedReplacementColumn_eq, Matrix.piKronecker_apply]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = e j
  · subst k
    have hs : e j ∈ Set.range e := ⟨j, rfl⟩
    simp only [v, hs, ite_true, Pi.zero_apply]
    exact (congrFun ha' _).symm
  · simp only [v, hk, ite_false, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Two separate preparation faults can pass both tests

Opposite displacements on the two probe preparations cancel in the
fourth word. At an actual all-accept record they need not cancel in
the retained first resource. Using the two ports of the last fill
SUM in each block realizes a radius-two frame outside radius one.
-/

section

open Matrix

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

private theorem simultaneousProbeSlice_opposite (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (u a : Word I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    simultaneousProbeSlice p C (polynomialFourierWeights p α ha h₀)
      (shifted p C u) (shifted p C (-u)) 0 0 a =
      shifted p C (-u) a * syndromeTarget C 0 * syndromeTarget D 0 := by
  dsimp only
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let c := polynomialFourierWeights p α ha h₀
  have hU : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm
  have haccept := PrivateRejectionFlags.reject_of_near p (C : Set (Word I p))
    (0 : Word I p) 0 C.zero_mem (by simp)
  change (∑ z, shifted p C u z * shifted p C (-u) (0 - z) *
    firstAfterProbes p C 0 z a * probeColumn p c z 0) = _
  have hsum :
      (∑ z, shifted p C u z * shifted p C (-u) ((0 : Word I p) - z) *
        firstAfterProbes p C 0 z a * probeColumn p c z 0) =
      (shifted p C (-u) a * syndromeTarget C 0) *
        (((weightedFourierCircuit p c).op *ᵥ shifted p C u) 0) := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z - u ∈ C
    · have hneg : -(z - u) ∈ C := C.neg_mem hz
      have hγ : shifted p C (-u) ((0 : Word I p) - z) = syndromeTarget C 0 := by
        rw [shifted, show (0 : Word I p) - z - (-u) = -(z - u) by abel,
          syndromeTarget, ite_eq_left hneg, show syndromeTarget C 0 = syndromeAmplitude C from
            ite_eq_left C.zero_mem]
      have hshift : shifted p C (-z) a = shifted p C (-u) a := by
        have h := shifted_sub p C (-u) a (-(z - u)) hneg
        unfold shifted at *
        rw [← h]
        congr 1
        abel
      rw [firstAfterProbes, ite_eq_left haccept, hshift, hγ, probeColumn,
        Matrix.mulVec_single_one]
      change _ = shifted p C (-u) a * syndromeTarget C 0 *
        ((weightedFourierCircuit p c).op 0 z * shifted p C u z)
      simp only [Matrix.col, Matrix.transpose_apply]
      ring
    · rw [shifted_eq_zero_of_notMem p C u z hz]
      simp
  rw [hsum]
  change shifted p C (-u) a * syndromeTarget C 0 *
    (((weightedFourierCircuit p c).op *ᵥ (fun z => syndromeTarget C (z - u))) 0) = _
  rw [Fourier_shift_apply, hU]
  simp [factoryClock, c, C, D]

/-- The all-zero raw probes and fourth word give a nonzero amplitude
with retained first word equal to the negative third displacement.
The point is on the actual recorded image of both predicates. -/
theorem oppositeShifts_accepted_word (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (u : Word I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ o : TailOutput Unit I p, o.1.1.1.1.2 = -u ∧
      factoryWithProbes p Unit α ha h₀ e (shifted p C u) (shifted p C (-u)) 0 o () ≠ 0 := by
  dsimp only
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let bank := fun _ : I => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) 0
  let x : TailInput Unit I p := ((((((), 0), bank), -u), 0), PairedReplacement.packProbe p 0 0)
  let J := coherentImage (R := Unit) p (C : Set (Word I p)) (D : Set (Word I p))
  have hf : PairedReplacement.reject p (C : Set (Word I p)) (D : Set (Word I p))
      (PairedReplacement.packProbe p 0 0) = 0 := by
    apply (PairedReplacement.reject_pack p (C : Set (Word I p)) (D : Set (Word I p)) 0 0).mpr
    refine ⟨PairedProbe.zip (0 : Word I p) 0, ?_, by simp⟩
    exact ⟨C.zero_mem, D.zero_mem⟩
  have hflags : (fun _ : I => PairedReplacement.reject p C D x.2) = 0 := by
    funext i
    exact hf
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hkeep := FifthAcceptance.replaced_accept p (C : Set (Word I p)) (D : Set (Word I p)) x hflags
  have hfirst := congrArg
    (fun a : PairedReplacement.Output (TailReference Unit I p) I p => a.1.1.1.2) hkeep
  refine ⟨J x, hfirst, ?_⟩
  have h := factoryWithProbes_on_image p α ha h₀ e hm (shifted p C.toAddSubgroup u)
    (shifted p C.toAddSubgroup (-u)) (Pi.single () 1) 0 x
  rw [Matrix.mulVec_single_one] at h
  change factoryWithProbes p Unit α ha h₀ e (shifted p C.toAddSubgroup u)
      (shifted p C.toAddSubgroup (-u)) 0 (J x) () =
    (Pi.single () 1 : Unit → ℂ) () * simultaneousOutputCoefficient p α ha h₀ d
      (shifted p C.toAddSubgroup u) (shifted p C.toAddSubgroup (-u)) 0 x at h
  rw [h, Pi.single_eq_same, one_mul, simultaneousOutputCoefficient, ite_eq_left hflags,
    simultaneousTailKet]
  change (1 : ℂ) * syndromeTarget C.toAddSubgroup 0 *
    simultaneousProbeSlice p C.toAddSubgroup (polynomialFourierWeights p α ha h₀)
      (shifted p C.toAddSubgroup u) (shifted p C.toAddSubgroup (-u)) 0 0 (-u) *
    recordedFourth p (C : Set (Word I p)) (fun _ => 1) 0 bank *
    syndromeTarget C.toAddSubgroup 0 ≠ 0
  rw [simultaneousProbeSlice_opposite p α ha h₀ hm, shifted, sub_self,
    recordedFourth, ite_eq_left rfl]
  simp only [one_mul, mul_one, mul_ne_zero_iff]
  exact ⟨⟨target_zero_ne C.toAddSubgroup,
    ⟨⟨target_zero_ne C.toAddSubgroup, target_zero_ne C.toAddSubgroup⟩,
      target_zero_ne D.toAddSubgroup⟩⟩, target_zero_ne C.toAddSubgroup⟩

omit [DecidableEq I] in
theorem zeroLabel_nonzero_weight (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {z : Word I p} (hz : z ∈ zeroLabelCode α h₀ d) (hn : z ≠ 0) :
    Fintype.card I < hammingNorm z + d := by
  obtain ⟨v, hv, rfl⟩ := hz
  have hvn : v ≠ 0 := fun h => hn (by rw [h, map_zero])
  change Fintype.card I < hammingNorm (fun i => α i * v i) + d
  have hw : hammingNorm (fun i => α i * v i) = hammingNorm v := by
    unfold hammingNorm
    congr 1
    ext i
    simp [h₀ i]
  rw [hw]
  exact card_lt_hammingNorm_add_of_mem_reedSolomon ha hv hvn

private theorem twoPortWord_weight (s t : I) (hst : s ≠ t) :
    hammingNorm ((Pi.single s 1 + Pi.single t 1) : Word I p) = 2 := by
  classical
  let u : Word I p := Pi.single s 1 + Pi.single t 1
  have h : Finset.univ.filter (fun i => u i ≠ 0) = {s, t} := by
    ext i
    rcases eq_or_ne i s with rfl | hs
    · simp [u, Pi.single_eq_of_ne hst]
    rcases eq_or_ne i t with rfl | ht
    · simp [u, Pi.single_eq_of_ne hst.symm]
    · simp [u, hs, ht]
  change (Finset.univ.filter fun i => u i ≠ 0).card = 2
  rw [h]
  simp [hst]

/-- Opposite supported displacements at the same native cut in
both preparations. The actual suffix transports the two displacements
with opposite signs before the physical factory runs. -/
theorem oppositeFill_accepted_word (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ g :: after)
    (u : Word I p) (hport : ∀ i ∉ g.ports, u i = 0) :
    let loc : NativePreparationLocation p α ha h₀ e := .fill before after g cut
    ∃ (K₃ K₄ : Matrix (loc.Local p) (loc.Local p) ℂ) (o : TailOutput Unit I p),
      o.1.1.1.1.2 = -FeedbackGate.schedulePerm after u ∧
      simultaneousPreparationBranch p Unit α ha h₀ e loc loc K₃ K₄ 0 o () ≠ 0 := by
  dsimp only
  obtain ⟨K₃, _, h₃⟩ := fill_displacement p α ha h₀ e before after g cut u hport
  obtain ⟨K₄, _, h₄⟩ := fill_displacement p α ha h₀ e before after g cut (-u)
    (fun i hi => by simp [hport i hi])
  have hs (a : FeedbackGate I p) (h : a ∈ after) :
      ∃ (c t : I) (hct : c ≠ t), a = .sum c t hct :=
    ZeroLabelEncoder.schedule_mem_sum e _ (by rw [cut]; simp [h])
  rw [sumSchedule_neg p after hs u] at h₄
  obtain ⟨o, ho, hn⟩ :=
    oppositeShifts_accepted_word p α ha h₀ e hm (FeedbackGate.schedulePerm after u)
  refine ⟨K₃, K₄, o, ho, ?_⟩
  change factoryWithProbes p Unit α ha h₀ e (fourthReplacement p e before after g K₃)
      (fourthReplacement p e before after g K₄) 0 o () ≠ 0
  rwa [h₃, h₄]

omit [DecidableEq I] in
/-- A shift of weight at most half the zero-label distance has that
exact distance from the code. -/
theorem oppositeWord_exact_distance (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1)
    (u : Word I p) (hsmall : 2 * hammingNorm u ≤ 2 * d + 2) :
    (∀ c ∈ zeroLabelCode α h₀ d, hammingNorm u ≤ hammingDist (-u) c) ∧
    (∃ c ∈ zeroLabelCode α h₀ d, hammingDist (-u) c = hammingNorm u) := by
  classical
  constructor
  · intro c hc
    by_cases hcz : c = 0
    · simp [hcz, hammingNorm_neg]
    · by_contra hfar
      rw [hammingDist_comm, hammingDist_eq_hammingNorm_sub] at hfar
      have hw := hammingNorm_add_le (c - -u) (-u)
      rw [sub_add_cancel, hammingNorm_neg] at hw
      have hmin := zeroLabel_nonzero_weight p α ha h₀ hc hcz
      omega
  · exact ⟨0, (zeroLabelCode α h₀ d).zero_mem, by simp [hammingNorm_neg]⟩

/-- Exact physical counterexample with an independent local
replacement at the last native SUM of each probe preparation.
The accepted first row is at distance two from the code. -/
theorem simultaneousPreparation_accepted_counterexample (α : Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (hd : 0 < d) (hm : Fintype.card I = 3 * d + 1) :
    ∃ (loc : NativePreparationLocation p α ha h₀ e)
      (K₃ K₄ : Matrix (loc.Local p) (loc.Local p) ℂ) (o : TailOutput Unit I p),
      (∀ c ∈ zeroLabelCode α h₀ d, 1 < hammingDist o.1.1.1.1.2 c) ∧
      (∃ c ∈ zeroLabelCode α h₀ d, hammingDist o.1.1.1.1.2 c = 2) ∧
      simultaneousPreparationBranch p Unit α ha h₀ e loc loc K₃ K₄ 0 o () ≠ 0 := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  obtain ⟨before, g, s, t, hst, cut, hg⟩ := nativeFill_lastSUM p α ha h₀ e hd hm
  let u : Word I p := Pi.single s 1 + Pi.single t 1
  have hweight : hammingNorm u = 2 := twoPortWord_weight p s t hst
  have hport (i : I) (hi : i ∉ g.ports) : u i = 0 := by
    have hne : i ≠ s ∧ i ≠ t := by
      simpa [hg, FeedbackGate.ports] using hi
    simp [u, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2]
  obtain ⟨K₃, K₄, o, ho, hn⟩ := oppositeFill_accepted_word p α ha h₀ e hm before [] g cut u hport
  change o.1.1.1.1.2 = -u at ho
  obtain ⟨hlo, hhi⟩ := oppositeWord_exact_distance p α ha h₀ hm u (by omega)
  rw [hweight] at hlo hhi
  refine ⟨.fill before [] g cut, K₃, K₄, o, ?_, ?_, hn⟩
  · rw [ho]
    exact fun c hc => lt_of_lt_of_le (by decide : 1 < 2) (hlo c hc)
  · rwa [ho]

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Earlier fill faults can exceed two sites of accepted spread

The suffix of the real fill can carry a faulty seed to a further
target. Opposite faults in the two probes hide the displacement
from the preliminary test. This construction uses the actual
coefficient block order and needs no chosen enumeration.
-/

section

open Matrix Finset
open FTQCLean.AharonovBenOr.ZeroLabelEncoder

namespace FTQCLean.AharonovBenOr.PreparedFactory

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

private theorem cut_filter_tail_length {A : Type} (P : A → Bool) (l : List A)
    (k : ℕ) (h : k < (l.filter P).length) :
    ∃ (before : List A) (a : A) (after : List A), l = before ++ a :: after ∧
      P a ∧ (after.filter P).length = k := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp at h
  | append_singleton l a ih =>
    by_cases ha : P a
    · cases k with
      | zero => exact ⟨l, a, [], rfl, ha, rfl⟩
      | succ k =>
        have hk : k < (l.filter P).length := by
          simpa [List.filter_append, ha, Nat.add_comm, Nat.succ_eq_add_one] using h
        obtain ⟨before, b, after, he, hb, hn⟩ := ih k hk
        refine ⟨before, b, after ++ [a], ?_, hb, ?_⟩
        · rw [he, List.append_assoc]
          rfl
        · simp [List.filter_append, ha, hn]
    · have hk : k < (l.filter P).length := by simpa [List.filter_append, ha] using h
      obtain ⟨before, b, after, he, hb, hn⟩ := ih k hk
      refine ⟨before, b, after ++ [a], ?_, hb, ?_⟩
      · rw [he, List.append_assoc]
        rfl
      · simp [List.filter_append, ha, hn]

omit [DecidableEq I] in
private theorem coeff_nonzero_outside (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : Fin d) (t : Outside e) :
    coeff (encode α ha h₀ e) j t.val ≠ 0 := by
  classical
  let v := encode α ha h₀ e (Pi.single j 1)
  have hread (k : Fin d) : v (e k) = (Pi.single j (1 : ZMod p) : Seed d p) k :=
    congrFun (readSeeds_encode α ha h₀ e (Pi.single j 1)) k
  have hvn : v ≠ 0 := by
    intro h
    simpa [h] using hread j
  have hmin := zeroLabel_nonzero_weight p α ha h₀ (encode_mem α ha h₀ e (Pi.single j 1)) hvn
  change Fintype.card I < hammingNorm v + d at hmin
  change v t.val ≠ 0
  intro ht
  let Z := (univ : Finset (Fin d)).erase j |>.map e
  have hnot : t.val ∉ Z := by
    intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp h
    exact t.property ⟨k, hk⟩
  have hcard : (insert t.val Z).card = d := by
    rw [Finset.card_insert_of_notMem hnot]
    dsimp only [Z]
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    have hd : 0 < d := Fin.pos j
    omega
  have hle : (insert t.val Z).card ≤ (univ.filter fun i => v i = 0).card := by
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact ht
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hmem
      rw [hread, Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
  have he := card_eq_card_filter_eq_zero_add_hammingNorm v
  rw [hcard] at hle
  omega

/-- A cut immediately after the penultimate coefficient block of
one seed. The only remaining coefficient block from that seed
writes to another target, regardless of the order of the other
seeds' coefficient blocks. -/
theorem nativeFill_three_word (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : Fin d)
    (hm : Fintype.card I = 3 * d + 1) :
    ∃ (before after : List (FeedbackGate I p)) (g : FeedbackGate I p) (u : Word I p),
      ZeroLabelEncoder.schedule e (encode α ha h₀ e) = before ++ g :: after ∧
      (∀ i ∉ g.ports, u i = 0) ∧ hammingNorm (FeedbackGate.schedulePerm after u) = 3 := by
  classical
  let L := encode α ha h₀ e
  let sites := (univ : Finset (Fin d × Outside e)).toList
  let P := fun a : Fin d × Outside e => decide (a.1 = j)
  have hOut : 1 < Fintype.card (Outside e) := by
    change 1 < Fintype.card (↥((Set.range e)ᶜ) : Type)
    rw [Fintype.card_compl_set, Fintype.card_range e, Fintype.card_fin, hm]
    have hd := Fin.pos j
    omega
  obtain ⟨t₁, t₂, ht⟩ := Fintype.one_lt_card_iff.mp hOut
  have hmem (t : Outside e) : (j, t) ∈ sites.filter P := by
    simp [sites, P]
  have hlen : 1 < (sites.filter P).length := by
    have hpos := List.length_pos_of_mem (hmem t₁)
    by_contra hn
    obtain ⟨a, he⟩ := List.length_eq_one_iff.mp (by omega : (sites.filter P).length = 1)
    have ht₁ : (j, t₁) = a := by simpa [he] using hmem t₁
    have ht₂ : (j, t₂) = a := by simpa [he] using hmem t₂
    exact ht (congrArg Prod.snd (ht₁.trans ht₂.symm))
  obtain ⟨pre, a, rest, hsites, ha₁, hn⟩ := cut_filter_tail_length P sites 1 hlen
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hn
  have haj : a.1 = j := of_decide_eq_true ha₁
  have hbj : b.1 = j := by
    have hmem : b ∈ rest.filter P := by simp [hb]
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have ha_ne_b : a.2.val ≠ b.2.val := by
    intro he
    have hab : a = b := Prod.ext (haj.trans hbj.symm) (Subtype.ext he)
    have hnr : a ∉ rest := by
      have hs : sites.Nodup := Finset.nodup_toList _
      rw [hsites, List.nodup_append] at hs
      exact (List.nodup_cons.mp hs.2.1).1
    apply hnr
    rw [hab]
    have hbf : b ∈ rest.filter P := by rw [hb]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp hbf).1
  have hpre : coeff L a.1 a.2.val ≠ 0 := coeff_nonzero_outside p α ha h₀ e a.1 a.2
  have hpost : coeff L b.1 b.2.val ≠ 0 := coeff_nonzero_outside p α ha h₀ e b.1 b.2
  let g : FeedbackGate I p := .sum (e a.1) a.2.val (fun h => a.2.property ⟨a.1, h⟩)
  let before := fillSchedule e L pre ++ List.replicate ((coeff L a.1 a.2.val).val - 1) g
  let after := fillSchedule e L rest
  let u : Word I p := Pi.single (e j) 1 + Pi.single a.2.val 1
  have hcut : ZeroLabelEncoder.schedule e L = before ++ g :: after := by
    have hk : (coeff L a.1 a.2.val).val ≠ 0 := by
      intro h
      apply hpre
      rw [← ZMod.natCast_zmod_val (coeff L a.1 a.2.val), h, Nat.cast_zero]
    change fillSchedule e L sites = _
    rw [hsites, fillSchedule_append, fillSchedule_cons]
    change fillSchedule e L pre ++ (List.replicate (coeff L a.1 a.2.val).val g ++ after) = _
    rw [show (coeff L a.1 a.2.val).val = ((coeff L a.1 a.2.val).val - 1) + 1 by omega,
      List.replicate_add]
    simp [before, List.append_assoc]
  have hport (i : I) (hi : i ∉ g.ports) : u i = 0 := by
    have hne : i ≠ e j ∧ i ≠ a.2.val := by
      simpa [g, FeedbackGate.ports, haj] using hi
    simp [u, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2]
  have hsource (k : Fin d) : u (e k) = if k = j then 1 else 0 := by
    have hne : e k ≠ a.2.val := fun h => a.2.property ⟨k, h⟩
    simp [u, Pi.single_apply, hne]
  have hs : FeedbackGate.schedulePerm after u = u + Pi.single b.2.val (coeff L b.1 b.2.val) := by
    funext i
    rw [show after = fillSchedule e L rest from rfl, fillSchedule_apply]
    let f := fun q : Fin d × Outside e => if i = q.2.val then coeff L q.1 q.2.val * u (e q.1)
      else 0
    have hsum (r : List (Fin d × Outside e)) :
        (r.map f).sum = ((r.filter P).map f).sum := by
      induction r with
      | nil => rfl
      | cons q r ih =>
        by_cases h : q.1 = j
        · simp [P, h, ih]
        · have hzero : f q = 0 := by simp [f, hsource, h]
          simp [P, h, ih, hzero]
    change u i + (rest.map f).sum = _
    rw [hsum, hb]
    simp [f, hsource, hbj, Pi.single_apply]
  refine ⟨before, after, g, u, hcut, hport, ?_⟩
  rw [hs]
  let v : Word I p := u + Pi.single b.2.val (coeff L b.1 b.2.val)
  have hsa : e j ≠ a.2.val := fun h => a.2.property ⟨j, h⟩
  have hsb : e j ≠ b.2.val := fun h => b.2.property ⟨j, h⟩
  have hv : Finset.univ.filter (fun i => v i ≠ 0) = {e j, a.2.val, b.2.val} := by
    ext i
    rcases eq_or_ne i (e j) with rfl | hs
    · simp [v, u, hsa, hsb, Pi.single_eq_of_ne]
    rcases eq_or_ne i a.2.val with rfl | hta
    · simp [v, u, hsa.symm, ha_ne_b, Pi.single_eq_of_ne]
    rcases eq_or_ne i b.2.val with rfl | htb
    · simp [v, u, hsb.symm, ha_ne_b.symm, hpost, Pi.single_eq_of_ne]
    · simp [v, u, hs, hta, htb]
  change (Finset.univ.filter fun i => v i ≠ 0).card = 3
  rw [hv]
  simp [hsa, hsb, ha_ne_b]

/-- An actual pair of independent local preparation replacements
can pass both predicates and leave the retained block at distance
three. This rules out a uniform radius-two budget, even with all
later operations fault free. -/
theorem simultaneousPreparation_distance_three (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 2 ≤ d)
    (hm : Fintype.card I = 3 * d + 1) :
    ∃ (loc : NativePreparationLocation p α ha h₀ e)
      (K₃ K₄ : Matrix (loc.Local p) (loc.Local p) ℂ) (o : TailOutput Unit I p),
      (∀ c ∈ zeroLabelCode α h₀ d, 3 ≤ hammingDist o.1.1.1.1.2 c) ∧
      (∃ c ∈ zeroLabelCode α h₀ d, hammingDist o.1.1.1.1.2 c = 3) ∧
      simultaneousPreparationBranch p Unit α ha h₀ e loc loc K₃ K₄ 0 o () ≠ 0 := by
  let j : Fin d := ⟨0, by omega⟩
  obtain ⟨before, after, g, u, cut, hport, hweight⟩ := nativeFill_three_word p α ha h₀ e j hm
  obtain ⟨K₃, K₄, o, ho, hn⟩ := oppositeFill_accepted_word p α ha h₀ e hm
    before after g cut u hport
  obtain ⟨hlo, hhi⟩ := oppositeWord_exact_distance p α ha h₀ hm
    (FeedbackGate.schedulePerm after u) (by omega)
  rw [hweight] at hlo hhi
  refine ⟨.fill before after g cut, K₃, K₄, o, ?_, ?_, hn⟩
  · rwa [ho]
  · rwa [ho]

end FTQCLean.AharonovBenOr.PreparedFactory

end
