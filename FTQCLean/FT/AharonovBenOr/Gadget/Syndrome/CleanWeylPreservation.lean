/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanLogicalPreservation

/-!
# Clean physical recovery of a fixed incoming Weyl error

Positive-exponent modulation becomes a negative displacement in the native
weighted Fourier frame. The actual private report and correction is then
applied to the displaced coset, without discarding accepted or rejected
records selectively. The fixed incoming error is not a model of faults
inserted during the recovery.
-/

namespace FTQCLean.AharonovBenOr.CleanWeylPreservation

open Matrix QuantumCircuit FeedbackGate
open scoped BigOperators Matrix
open CleanRawSyndromeInstrument CleanNativeReportTrace CleanPhaseRange CleanLogicalPreservation

section Translation

variable {W S R : Type*} [AddCommGroup W] [AddCommGroup S]

/-- Row and column shifts act identically on the data but leave each
reference index in its original position. -/
theorem shiftBack_comp (a b : W) (ρ : Matrix (W × R) (W × R) ℂ) :
    shiftBack a (shiftBack b ρ) = shiftBack (a + b) ρ := by
  ext u v
  simp only [shiftBack, add_assoc]

/-- An incoming shift by e moves a kernel-supported operator to exactly
the syndrome of e. No constraints on reference coherences are imposed. -/
theorem shifted_kernel_coset (check : W →+ S) (e : W)
    {ρ : Matrix (W × R) (W × R) ℂ} (hρ : Supported {x | check x = 0} ρ) :
    Supported {x | check x = check e} (shiftBack (-e) ρ) := by
  intro u v h
  change ρ (u.1 + -e, u.2) (v.1 + -e, v.2) = 0
  apply hρ
  have hcheck (x : W) (hx : check (x + -e) = 0) : check x = check e := by
    rwa [← sub_eq_add_neg, map_sub, sub_eq_zero] at hx
  exact h.imp (fun hu hr => hu (hcheck _ hr)) (fun hv hr => hv (hcheck _ hr))

/-- Multiplication by a diagonal amplitude on one data register only,
with its conjugate on the other register. -/
def modulate (f : W → ℂ) (ρ : Matrix (W × R) (W × R) ℂ) :
    Matrix (W × R) (W × R) ℂ :=
  fun u v => f u.1 * ρ u v * star (f v.1)

omit [AddCommGroup W] in
theorem modulate_supported (f : W → ℂ) (E : Set W)
    {ρ : Matrix (W × R) (W × R) ℂ} (hρ : Supported E ρ) :
    Supported E (modulate f ρ) := by
  intro u v h
  simp [modulate, hρ u v h]

/-- A raw report in a nonempty bank index cannot be compatible with
two different syndromes. This statement does not assert independence
between different fault paths. -/
theorem branch_cross_cosets_zero {B : Type*} [Fintype B] [Nonempty B]
    (check : W →+ S) (c : ℂ) (raw : B → W) {a b : S} (hab : a ≠ b)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : ∀ u v, check u.1 ≠ a ∨ check v.1 ≠ b → ρ u v = 0) :
    branch check c raw ρ = 0 := by
  classical
  let j : B := Classical.choice inferInstance
  ext u v
  by_cases hu : check u.1 = a
  · by_cases hv : check v.1 = b
    · have hreport : check (raw j) ≠ check u.1 ∨ check (raw j) ≠ check v.1 := by
        by_cases h : check (raw j) = check u.1
        · exact Or.inr (fun h' => hab (hu.symm.trans (h.symm.trans (h'.trans hv))))
        · exact Or.inl h
      simpa only [Matrix.zero_apply] using branch_support check c raw ρ j hreport
    · simp [branch, hρ u v (Or.inr hv)]
  · simp [branch, hρ u v (Or.inl hu)]

omit [AddCommGroup W] in
/-- Conjugation of the data register is linear in the joint operator,
including an unnormalized postmeasurement branch. -/
theorem conjData_smul [Fintype W] (U : Matrix W W ℂ) (a : ℂ)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    conjData U (a • ρ) = a • conjData U ρ := by
  ext u v
  change (∑ x : W, ∑ y : W, U u.1 x * (a * ρ (x, u.2) (y, v.2)) * star (U v.1 y)) =
    a * ∑ x : W, ∑ y : W, U u.1 x * ρ (x, u.2) (y, v.2) * star (U v.1 y)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

end Translation

section Fourier

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {R : Type*}

local notation "W" => I → ZMod p

/-- A diagonal Weyl phase with argument given in rotated coordinates.
Its physical coefficient on site i is c_i z_i, not z_i itself. -/
noncomputable def phaseModulate (c : I → (ZMod p)ˣ) (z : W)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    Matrix (W × R) (W × R) ℂ :=
  modulate (fun x => QuditPauli.phaseChar p (weightedPair c z x)) ρ

/-- The modulation is the joint operator conjugation by the physical
phase-error matrix, with onsite exponents obtained by the Fourier weights. -/
theorem phaseModulate_eq_phaseError (c : I → (ZMod p)ˣ) (z : W)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    phaseModulate c z ρ =
      conjData (syndromePhaseError p (fun i => (c i : ZMod p) * z i)) ρ := by
  classical
  have hc (x : W) :
      QuditPauli.phaseChar p (weightedPair c z x) =
        ∏ i, QuditPauli.phaseChar p (((c i : ZMod p) * z i) * x i) := by
    rw [weightedPair, AddChar.map_sum_eq_prod]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  ext u v
  simp [phaseModulate, modulate, conjData, syndromePhaseError, Matrix.diagonal_apply,
    hc, apply_ite, ite_mul]

/-- The weighted Fourier kernel is symmetric; the coefficients are
local field scalars in both arguments. -/
theorem weightedFourier_row_swap (c : I → (ZMod p)ˣ) (x y : W) :
    (weightedFourierCircuit p c).op x y = (weightedFourierCircuit p c).op y x := by
  simp only [weightedFourierCircuit_op]
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  ring

/-- For the positive-exponent Fourier convention, modulation in the
original frame reindexes the rotated matrix at y+z, so the displaced
rotated ket has error -z. -/
theorem forwardFourier_row_phase (c : I → (ZMod p)ˣ) (y z x : W) :
    (weightedFourierCircuit p c).op (y + z) x =
      QuditPauli.phaseChar p (weightedPair c z x) * (weightedFourierCircuit p c).op y x := by
  rw [weightedFourier_row_swap c (y + z) x]
  rw [forwardFourier_col_add c x y z, weightedPair_comm c x z,
    weightedFourier_row_swap c x y]

/-- The measured rotated syndrome is that of the negative displacement,
including for off-diagonal data/reference operators. -/
theorem forward_phaseModulate (c : I → (ZMod p)ˣ) (z : W)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    conjData (weightedFourierCircuit p c).op (phaseModulate c z ρ) =
      shiftBack z (conjData (weightedFourierCircuit p c).op ρ) := by
  ext u v
  unfold conjData shiftBack
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [forwardFourier_row_phase, phaseModulate, modulate, star_mul']
  ring

end Fourier

section Native

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {S T R : Type} [AddCommGroup S] [AddCommGroup T]

local notation "W" => I → ZMod p

/-- After native forward Fourier, a known incoming phase error is
supported on a single displaced complementary-code coset. -/
theorem rotated_modulation_coset
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (check : W →+ S) (hker : ∀ w, check w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (z : W) {ρ : Matrix (W × R) (W × R) ℂ}
    (hρ : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let c := polynomialFourierWeights p α hα hα₀
    Supported {x | check x = check (-z)}
      (conjData (weightedFourierCircuit p c).op (phaseModulate c z ρ)) := by
  dsimp only
  rw [forward_phaseModulate]
  have hh := rotated_supported α hα hα₀ hm hρ
  have hk : Supported {x | check x = 0}
      (conjData (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op ρ) := by
    intro u v huv
    exact hh u v (huv.imp (fun hu huC => hu ((hker _).mpr huC))
      (fun hv hvC => hv ((hker _).mpr hvC)))
  simpa only [neg_neg] using shifted_kernel_coset check (-z) hk

/-- Even when the raw phase report is retained, the reduced output on
a correctable fixed Weyl sector is proportional to the original
logical/reference operator. The proportionality factor depends on the
sector and the raw record, not on the logical input. -/
theorem phaseBranch_correct_modulation [Finite R]
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (check : W →+ S) (hker : ∀ w, check w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ)
    (hreserve : ∑ w : W, reserve w * star (reserve w) = 1)
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    {z : W} (hz : hammingNorm (-z) ≤ q) (hb : hammingNorm (-z) + q < D)
    (raw : I → W) (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let w := polynomialFourierWeights p α hα hα₀
    let U := weightedFourierCircuit p w
    conjData U.adjoint.op (physicalBranch check (reedSolomon α (2 * d + 1))
      q order c raw reserve (conjData U.op (phaseModulate w z ρ))) =
      (rawMultiplier check c raw (-z) * star (rawMultiplier check c raw (-z))) • ρ := by
  dsimp only
  rw [physicalBranch_correctable check _ hker q order hn hall c j reserve hreserve
    hD hz hb raw _ (rotated_modulation_coset α hα hα₀ hm check hker z hρ),
    forward_phaseModulate, shiftBack_comp, neg_add_cancel, shiftBack_zero, conjData_smul,
    UnitaryCircuit.op_adjoint,
    conjData_adjoint_left_inverse _ (Matrix.mem_unitaryGroup_iff'.mp
      (weightedFourierCircuit p _).op_mem_unitaryGroup)]

/-- The nonzero rotated coset is corrected by the same native
minimum-leader circuit as an ordinary dit error. All raw outcomes are
summed, and the final adjoint is the actual transversal inverse layer. -/
theorem sum_phaseBranch_correct_modulation [Finite R]
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (check : W →+ S) (hker : ∀ w, check w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ)
    (hreserve : ∑ w : W, reserve w * star (reserve w) = 1)
    (hc : ∑ w : W, target check c w * star (target check c w) = 1)
    {D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    {z : W} (hz : hammingNorm (-z) ≤ q) (hb : hammingNorm (-z) + q < D)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let w := polynomialFourierWeights p α hα hα₀
    let U := weightedFourierCircuit p w
    conjData U.adjoint.op (∑ raw : I → W,
      physicalBranch check (reedSolomon α (2 * d + 1)) q order c raw reserve
        (conjData U.op (phaseModulate w z ρ))) = ρ := by
  dsimp only
  rw [sum_physicalBranch_correctable check _ hker q order hn hall c j reserve hreserve
    hD hz hb hc _ (rotated_modulation_coset α hα hα₀ hm check hker z hρ),
    forward_phaseModulate, shiftBack_comp, neg_add_cancel, shiftBack_zero,
    UnitaryCircuit.op_adjoint]
  apply conjData_adjoint_left_inverse
  exact Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p _).op_mem_unitaryGroup

/-- The full clean addressed recovery corrects a fixed incoming Weyl
translation and modulation on an encoded state. The shifted and modulated
input may be entangled with the reference. -/
theorem sum_twoPhysicalHalves_correct_weyl [Finite R]
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hdit : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hphase : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order) (j : I)
    (cx cz : ℂ) (reserveDit reservePhase : W → ℂ)
    (hreserveDit : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hreservePhase : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcx : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcz : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    {e z : W} (he : hammingNorm e ≤ qx) (hex : hammingNorm e + qx < DX)
    (hz : hammingNorm (-z) ≤ qz) (hzz : hammingNorm (-z) + qz < DZ)
    (ρ : Matrix (W × R) (W × R) ℂ)
    (hρ : Supported (reedSolomon α (d + 1) : Set W) ρ)
    (hfixed : ShiftFixed (zeroLabelCode α hα₀ d).toAddSubgroup ρ) :
    let w := polynomialFourierWeights p α hα hα₀
    let U := weightedFourierCircuit p w
    let σ := ∑ raw : I → W, physicalBranch checkDit (reedSolomon α (d + 1))
      qx order cx raw reserveDit (shiftBack (-e) (phaseModulate w z ρ))
    conjData U.adjoint.op (∑ raw : I → W,
      physicalBranch checkPhase (reedSolomon α (2 * d + 1)) qz order cz raw reservePhase
        (conjData U.op σ)) = ρ := by
  dsimp only
  have hs : Supported {x | checkDit x = 0} ρ := by
    intro u v huv
    exact hρ u v (huv.imp (fun hu huC => hu ((hdit _).mpr huC))
      (fun hv hvC => hv ((hdit _).mpr hvC)))
  have ht : Supported {x | checkDit x = checkDit e}
      (shiftBack (-e) (phaseModulate (polynomialFourierWeights p α hα hα₀) z ρ)) :=
    shifted_kernel_coset checkDit e (modulate_supported _ _ hs)
  rw [sum_physicalBranch_correctable checkDit _ hdit qx order hn hall cx j reserveDit
    hreserveDit hDX he hex hcx _ ht, shiftBack_comp, add_neg_cancel, shiftBack_zero]
  exact sum_phaseBranch_correct_modulation α hα hα₀ hm checkPhase hphase qz order hn hall
    cz j reservePhase hreservePhase hcz hDZ hz hzz ρ hfixed

end Native
end FTQCLean.AharonovBenOr.CleanWeylPreservation
