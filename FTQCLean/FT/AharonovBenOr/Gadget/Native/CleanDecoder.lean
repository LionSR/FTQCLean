/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.CleanStack
import FTQCLean.FT.AharonovBenOr.Gadget.Native.EncodedCut

/-!
# Compose the native clean decoder with addressed Fourier gates
The Fourier stages carry only a unit record, while both extraction stages
retain their original ordered raw reports and discarded words.
-/

open Matrix
open scoped Matrix BigOperators Kronecker
namespace FTQCLean.AharonovBenOr.NativeCleanStack

open CleanPhaseRange NativeEncodedCut CleanRawSyndromeInstrument
open CleanNativeReportTrace CleanReserveOutput

noncomputable section

section AddressedGate

variable {W R : Type} [Fintype W]

/-- Apply the data matrix once, leaving the full spectator untouched. -/
def gateStack (U : Matrix W W ℂ) :
    (W × R → ℂ) →ₗ[ℂ] ((W × R) × Unit → ℂ) where
  toFun u x := ∑ a : W, U x.1.1 a * u (a, x.1.2)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z u := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- Linear form of the existing addressed matrix observation. -/
def gateObserved (U : Matrix W W ℂ) :
    Matrix (W × R) (W × R) ℂ →ₗ[ℂ] Matrix (W × R) (W × R) ℂ where
  toFun := conjData U
  map_add' ρ σ := by
    funext x y
    simp only [conjData, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z ρ := by
    funext x y
    simp only [conjData, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem gateStack_observes (U : Matrix W W ℂ) (u v : W × R → ℂ) :
    crossGram (gateStack U u) (gateStack U v) = gateObserved U (dyad u v) := by
  ext x y
  change crossGram (gateStack U u) (gateStack U v) x y = conjData U (dyad u v) x y
  simp only [crossGram, Fintype.sum_unique, gateStack, LinearMap.coe_mk, AddHom.coe_mk,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, conjData, dyad]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Completeness needs only orthonormal columns, not any assumption about
the spectator or the state put into the matrix gate. -/
theorem gateStack_trace [Fintype R] [DecidableEq W] (U : Matrix W W ℂ)
    (hU : Uᴴ * U = 1) (u v : W × R → ℂ) :
    (crossGram (gateStack U u) (gateStack U v)).trace = (dyad u v).trace := by
  classical
  rw [gateStack_observes]
  change (conjData U (dyad u v)).trace = (dyad u v).trace
  rw [conjData_eq_kronecker]
  let V := U ⊗ₖ (1 : Matrix R R ℂ)
  change (V * dyad u v * Vᴴ).trace = _
  have hV : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]
    simp
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, one_mul]

end AddressedGate

section Word

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "W" => I → ZMod p
local notation "V" => W × R
local notation "E" => (I → W) × W
local notation "Hist" => ((E × Unit) × E) × Unit

/-- Native chronological order: dit report, Fourier, phase report,
inverse Fourier. The two discarded words remain separate. -/
def wordStack (F G : Matrix W W ℂ) (checkDit : W →+ S) (checkPhase : W →+ T)
    (CD CZ : LinearCode (ZMod p) I) (qx qz : ℕ) (cx cz : ℂ) (j : I)
    (reserveDit reservePhase : W → ℂ) : (V → ℂ) →ₗ[ℂ] (V × Hist → ℂ) :=
  bindStack (bindStack (bindStack (halfStack checkDit CD qx cx j reserveDit)
    (gateStack F)) (halfStack checkPhase CZ qz cz j reservePhase)) (gateStack G)

/-- On arbitrary cross inputs, the reduced observation is the physical
linear composition, not a combination of branch-by-branch probabilities. -/
theorem wordStack_observes (F G : Matrix W W ℂ) (checkDit : W →+ S) (checkPhase : W →+ T)
    (CD CZ : LinearCode (ZMod p) I) (qx qz : ℕ) (cx cz : ℂ) (j : I)
    (reserveDit reservePhase : W → ℂ) (u v : V → ℂ) :
    crossGram (wordStack F G checkDit checkPhase CD CZ qx qz cx cz j reserveDit reservePhase u)
      (wordStack F G checkDit checkPhase CD CZ qx qz cx cz j reserveDit reservePhase v) =
      gateObserved G (halfObserved checkPhase CZ qz cz j reservePhase
        (gateObserved F (halfObserved checkDit CD qx cx j reserveDit (dyad u v)))) := by
  unfold wordStack
  rw [bindStack_observes _ _ _ (gateStack_observes G),
    bindStack_observes _ _ _ (fun a b => (halfObserved_dyad checkPhase CZ qz cz j
      reservePhase a b).symm),
    bindStack_observes _ _ _ (gateStack_observes F),
    ← halfObserved_dyad]

/-- Every chronological layer is complete on cross dyads, hence the whole
physical decoder preserves the input Gram before erasing records. -/
theorem wordStack_trace [Fintype R] (F G : Matrix W W ℂ)
    (hF : Fᴴ * F = 1) (hG : Gᴴ * G = 1)
    (checkDit : W →+ S) (checkPhase : W →+ T) (CD CZ : LinearCode (ZMod p) I)
    (hD : ∀ w, checkDit w = 0 ↔ w ∈ CD) (hZ : ∀ w, checkPhase w = 0 ↔ w ∈ CZ)
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    (u v : V → ℂ) :
    (crossGram (wordStack F G checkDit checkPhase CD CZ qx qz cx cz j reserveDit reservePhase u)
      (wordStack F G checkDit checkPhase CD CZ qx qz cx cz j reserveDit reservePhase v)).trace =
      (dyad u v).trace := by
  unfold wordStack
  rw [bindStack_trace _ _ (gateStack_trace G hG),
    bindStack_trace _ _ (halfStack_trace checkPhase CZ hZ qz order hn hall cz j reservePhase
      hvZ hcZ), bindStack_trace _ _ (gateStack_trace F hF)]
  exact halfStack_trace checkDit CD hD qx order hn hall cx j reserveDit hvD hcD u v

/-- Specializing the two matrices to the paper's weighted Fourier circuit
recovers precisely the native encoded-cut observation. -/
theorem wordStack_native [Fintype R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hD : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hZ : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I)
    (reserveDit reservePhase : W → ℂ) (u v : W × (R × W) → ℂ) :
    let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
    let M := wordStack F.op F.adjoint.op checkDit checkPhase (reedSolomon α (d + 1))
      (reedSolomon α (2 * d + 1)) qx qz cx cz j reserveDit reservePhase
    crossGram (M u) (M v) = cleanWordObservation α hα hα₀ d checkDit checkPhase qx qz
      order cx cz reserveDit reservePhase (dyad u v) := by
  dsimp only
  rw [wordStack_observes]
  simp only [gateObserved]
  rw [halfObserved_eq_physical checkDit _ hD qx order hn hall cx j,
    halfObserved_eq_physical checkPhase _ hZ qz order hn hall cz j]
  rfl

/-- Completeness for the actual weighted Fourier sandwich, not separately
assumed for its forward and inverse implementations. -/
theorem wordStack_weighted_trace [Fintype R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (checkDit : W →+ S) (checkPhase : W →+ T)
    (hD : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hZ : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    (u v : V → ℂ) :
    let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
    let M := wordStack F.op F.adjoint.op checkDit checkPhase (reedSolomon α (d + 1))
      (reedSolomon α (2 * d + 1)) qx qz cx cz j reserveDit reservePhase
    (crossGram (M u) (M v)).trace = (dyad u v).trace := by
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  exact wordStack_trace F.op F.adjoint.op
    (Matrix.mem_unitaryGroup_iff'.mp F.op_mem_unitaryGroup)
    (Matrix.mem_unitaryGroup_iff'.mp F.adjoint.op_mem_unitaryGroup)
    checkDit checkPhase _ _ hD hZ qx qz order hn hall cx cz j
    reserveDit reservePhase hvD hvZ hcD hcZ u v

end Word

end

end FTQCLean.AharonovBenOr.NativeCleanStack

