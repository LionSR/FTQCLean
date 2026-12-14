/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryNativeRecovery
import FTQCLean.FT.AharonovBenOr.RecoveryFourierFault
import FTQCLean.Quantum.Code.Equivalence

/-!
# A verified polynomial syndrome target

The degree-d native zero factory, followed by the weighted Fourier
layer, supplies the Reed–Solomon target used in the phase-flip half
of the SIAM §4.10 correction. One replacement can be in the resource
preparation, in its verification and selection, or in the appended
onsite Fourier. Each branch keeps the original factory records.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.RecoveryVerifiedTarget

open PreparedFactory FactoryOutputRecovery FactoryNativeRecovery RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

private theorem product_mem_siteErrors (dir : FourierDirection) (c : I → (ZMod p)ˣ) {r : ℕ}
    {E : Matrix W W ℂ} (hE : E ∈ weightAtMostOperators (fun _ : I => ZMod p) r) :
    fourierLayer dir c * E * (fourierLayer dir c)ᴴ ∈
      weightAtMostOperators (fun _ : I => ZMod p) r := by
  let U := fourierLayer dir c
  let L : Matrix W W ℂ →ₗ[ℂ] Matrix W W ℂ :=
    { toFun := fun E => U * E * Uᴴ
      map_add' := fun E F => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a E => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  change E ∈ (weightAtMostOperators (fun _ : I => ZMod p) r).comap L
  apply (show weightAtMostOperators (fun _ : I => ZMod p) r ≤ _ from ?_) hE
  rw [weightAtMostOperators_eq_span]
  refine Submodule.span_le.mpr fun A hA => ?_
  have hs := isSupportedOn_opSupport A
  have hu (i : I) : dir.factor (c i) * (dir.factor (c i))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (dir.factor_unitary (c i))
  have hout := hs.piKronecker_mul_mul_piKronecker hu
  change U * A * Uᴴ ∈ Submodule.span ℂ {M | M.opWeight ≤ r}
  rw [← weightAtMostOperators_eq_span]
  rw [show U = Matrix.piKronecker (fun i => dir.factor (c i)) from rfl,
    Matrix.conjTranspose_piKronecker]
  exact hout.mem_weightAtMostOperators hA

/-- The weighted Fourier acts on the selected word alone, including
when the input is a coherent sum of errors on different sites. -/
theorem rotate_support (dir : FourierDirection) (c : I → (ZMod p)ˣ) {S a : W → ℂ}
    (h : SelectedSupport p S a) :
    SelectedSupport p (fourierLayer dir c *ᵥ S) (fourierLayer dir c *ᵥ a) := by
  obtain ⟨E, hE, rfl⟩ := h
  let U := fourierLayer dir c
  have hu : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.piKronecker_mem_unitaryGroup fun i => dir.factor_unitary (c i))
  refine ⟨U * E * Uᴴ, product_mem_siteErrors p dir c hE, ?_⟩
  change U *ᵥ (E *ᵥ S) = (U * E * Uᴴ) *ᵥ (U *ᵥ S)
  simp only [Matrix.mulVec_mulVec, mul_assoc, hu, mul_one]

/-- If the input slice is clean under the ideal Fourier layer, a
replacement of one physical forward factor acts on that site alone. -/
theorem faulty_rotation_of_clean (c : I → (ZMod p)ˣ) (i : I) (K : DitOp)
    {s out : W → ℂ} (a : ℂ) (h : (weightedFourierCircuit p c).op *ᵥ s = a • out) :
    SelectedSupport p out (fourierReplacement .forward c i K *ᵥ s) := by
  rw [fourierReplacement_post, fourierLayer_forward, ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_smul, ← Matrix.smul_mulVec]
  refine SelectedSupport.of_site p (j := i) ?_ rfl
  apply ManyBody.mem_supportedOperators_iff.mp
  exact (ManyBody.supportedOperators (fun _ : I => ZMod p) {i}).smul_mem
    (ManyBody.placeAt_mem_supportedOperators i _) a

variable {R : Type} [Fintype R] [DecidableEq R]
variable {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
variable {d : ℕ} {e : Fin d ↪ I}

/-- The appended native Fourier layer has one addressed gate at each
site. There is one fault in the combined circuit, not one per stage. -/
inductive Fault (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I)
  | factory (s : Location p α ha h₀ e) (K : Replacement p s)
  | rotation (i : I) (K : DitOp)

noncomputable def cleanSlice (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) : W → ℂ :=
  branchSlice p (nativeFactoryBranch p R α ha h₀ e 0) ψ t

/-- Physical fixed-record target amplitudes. The report, original
reference and residual factory registers in t remain jointly live. -/
noncomputable def targetBranch [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d) (f : Fault p α ha h₀ e)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) : W → ℂ := by
  rcases f with ⟨s, K⟩ | ⟨i, K⟩
  · exact (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
      branchSlice p (s.branch p hd K) ψ t
  · exact fourierReplacement .forward (polynomialFourierWeights p α ha h₀) i K *ᵥ
      cleanSlice p α ha h₀ e ψ t

/-- The clean target is the uniform degree-at-most-2d RS ket in the
basis where the phase half does its physical SUM. -/
theorem clean_rotation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    ∃ a : ℂ, (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
      cleanSlice p α ha h₀ e ψ t =
        a • syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup := by
  obtain ⟨a, h⟩ := ideal_selectedScalar p α ha h₀ e hm ψ t
  change cleanSlice p α ha h₀ e ψ t = _ at h
  refine ⟨a, ?_⟩
  rw [h, Matrix.mulVec_smul, ← FactoryProbes.labelZero_eq,
    polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm]

/-- Both one-fault budgets hold for the degree-d source factory and its
onsite target rotation. The original factory's fifth-word fallback
remains part of the branch, so no retry or postselection is required. -/
theorem fault_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (hm : Fintype.card I = 3 * d + 1)
    (f : Fault p α ha h₀ e) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup)
      (targetBranch p α ha h₀ e hd f ψ t) := by
  cases f with
  | factory s K =>
    have h := rotate_support p .forward (polynomialFourierWeights p α ha h₀)
      (s.support p hd hm K ψ t)
    rwa [fourierLayer_forward, ← FactoryProbes.labelZero_eq,
      polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm] at h
  | rotation i K =>
    obtain ⟨a, ha'⟩ := clean_rotation p α ha h₀ e hm ψ t
    exact faulty_rotation_of_clean p (polynomialFourierWeights p α ha h₀) i K a ha'

end FTQCLean.AharonovBenOr.RecoveryVerifiedTarget
