/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ResourceBoundary
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CompiledRecoveryAttachment
import FTQCLean.Circuit.RecordedGram

/-!
# Gram preservation for the physical compiled polynomial correction

The normalized targets, resident reserve and blank workspace are
allocated by the actual rectangular program. Both correction banks
are kept, so no step of this proof assumes an ideal decoder or a
postselected record.
-/

open Matrix Finset QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.CompiledRecoveryAttachment

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations RecoveryFaultSets
open AddressedFaultSupport RecoveryResourceBoundary
open RepeatedExtraction (wordBasis addressedExtraction)
open FTQCLean.CircuitGram

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Tags" => JointExtractionFault.Raw I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p

/-- Enumerate all non-data output configurations, without requiring an
ordering of the physical ports. -/
noncomputable instance otherPortsFintype : Fintype Env := Fintype.ofFinite Env

/-- Every target copy is normalized independently; the code itself need
not be self-dual. -/
theorem uniformBank_dot (C : LinearCode (ZMod p) I) :
    (∑ t : Tags, star (uniformBank C t) * uniformBank C t) = 1 := by
  classical
  calc
    _ = ∑ t : Tags, ∏ j : I, star (syndromeTarget C.toAddSubgroup (t j)) *
        syndromeTarget C.toAddSubgroup (t j) := by
      simp only [uniformBank, star_prod, Finset.prod_mul_distrib]
    _ = ∏ _ : I, (∑ w : W, star (syndromeTarget C.toAddSubgroup w) *
        syndromeTarget C.toAddSubgroup w) := (Fintype.prod_sum (κ := fun _ : I => W)
          (fun _ w => star (syndromeTarget C.toAddSubgroup w) *
            syndromeTarget C.toAddSubgroup w)).symm
    _ = 1 := by simp only [syndromeTarget_normalized, Finset.prod_const_one]

omit [DecidableEq I] in
theorem attachTail_injective (b : W) : Function.Injective (attachTail b : In → Out) := by
  intro x y h
  apply wordBasis.injective
  apply Prod.ext
  · funext i
    exact congrFun h (i, .inr 0)
  · funext j i
    exact congrFun h (PrivateReports.rawSite j i)

private theorem gram_submatrix_columns {X Y : Type} [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : Matrix Y Y ℂ) (e : X → Y)
    (he : Function.Injective e) (hM : Mᴴ * M = 1) :
    (M.submatrix id e)ᴴ * M.submatrix id e = 1 := by
  rw [Matrix.conjTranspose_submatrix]
  change Mᴴ.submatrix e (Equiv.refl Y) * M.submatrix (Equiv.refl Y) e = 1
  rw [Matrix.submatrix_mul_equiv, hM]
  ext i j
  simp [Matrix.one_apply, he.eq_iff]

omit [Fintype R] in
/-- Normalized product loading preserves each pair of reference
slices before the extraction gates. -/
theorem loadTargets_dot (C : LinearCode (ZMod p) I) (v w : R × W → ℂ) (r : R) :
    (∑ z : In, star (loadTargets v (uniformBank C) (r, z)) *
      loadTargets w (uniformBank C) (r, z)) = ∑ x : W, star (v (r, x)) * w (r, x) := by
  classical
  rw [← Equiv.sum_comp wordBasis.symm]
  simp only [loadTargets, Equiv.apply_symm_apply]
  rw [← Equiv.sum_comp (Equiv.prodComm Tags W)]
  change (∑ z : Tags × W, star (v (r, z.2) * uniformBank C z.1) *
    (w (r, z.2) * uniformBank C z.1)) = _
  simpa only [mul_comm (v (r, _)), mul_comm (w (r, _))] using
    dot_fixedKet (uniformBank C) (uniformBank_dot p C)
      (fun x => v (r, x)) (fun x => w (r, x))

/-- The physical extraction and private tail matrix after wiring the
data and target ports. It is independent of target amplitudes. -/
noncomputable def halfMatrix (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) : Matrix Out In ℂ :=
  (eval (tailGates C q s.order)).submatrix id (attachTail b) *
    eval (addressedExtraction s.visits)

theorem halfMatrix_gram (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) :
    (halfMatrix p s C q b)ᴴ * halfMatrix p s C q b = 1 := by
  classical
  let A : Matrix In In ℂ := eval (addressedExtraction s.visits)
  let T : Matrix Out Out ℂ := eval (tailGates C q s.order)
  have hA : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  have hT : Tᴴ * T = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  exact isometry_mul (gram_submatrix_columns T (attachTail b) (attachTail_injective p b) hT) hA

/-- One compiled half without projection is a Gram isometry even on a
non-code input. The reserve birth uses the real named output ports. -/
theorem ditRun_dot (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (v w : R × W → ℂ) :
    star (ditRun p s C q b v) ⬝ᵥ ditRun p s C q b w = star v ⬝ᵥ w := by
  classical
  let M := halfMatrix p s C q b
  have hM := halfMatrix_gram p s C q b
  have evalEntry (f : R × W → ℂ) (r : R) (y : Out) :
      ditRun p s C q b f (r, y) =
        (M *ᵥ fun z => loadTargets f (uniformBank C) (r, z)) y := by
    change runInput C q s.visits s.order b f (r, y) = _
    rw [← loadedHalf_clean s C q b f]
    simp only [loadedHalf, mul_one]
    rfl
  change (∑ z : R × Out, star (ditRun p s C q b v z) * ditRun p s C q b w z) =
    ∑ z : R × W, star (v z) * w z
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp only [evalEntry]
  exact (dot_isometry_mulVec hM _ _).trans (loadTargets_dot p C v w r)

theorem wordAction_dot (M : Matrix W W ℂ) (hM : Mᴴ * M = 1) (v w : R × W → ℂ) :
    star (wordAction M v) ⬝ᵥ wordAction M w = star v ⬝ᵥ w := by
  change (∑ z : R × W, star (wordAction M v z) * wordAction M w z) =
    ∑ z : R × W, star (v z) * w z
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ =>
    dot_isometry_mulVec hM (fun x => v (r, x)) (fun x => w (r, x))

private def split : ((R × Env) × W) ≃ R × Out where
  toFun y := (y.1.1, outputSplit.symm (y.2, y.1.2))
  invFun y := ((y.1, (outputSplit y.2).2), (outputSplit y.2).1)
  left_inv y := by rcases y with ⟨⟨r, u⟩, x⟩; simp
  right_inv y := by rcases y with ⟨r, z⟩; simp

theorem keepEarlierPorts_dot (v w : R × Out → ℂ) :
    star (keepEarlierPorts v) ⬝ᵥ keepEarlierPorts w = star v ⬝ᵥ w :=
  Equiv.sum_comp (split (R := R) (I := I) p) (fun z => star (v z) * w z)

omit [Fintype R] in
private theorem onData_split (M : Matrix W W ℂ) (v : R × Out → ℂ) :
    keepEarlierPorts (onData M v) = wordAction M (keepEarlierPorts v) := by
  funext ⟨⟨r, u⟩, y⟩
  have hdata : readData (outputSplit.symm (y, u)) = y :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (y, u))
  have hset (x : W) : setData (outputSplit.symm (y, u)) x = outputSplit.symm (x, u) := by
    funext ⟨i, s⟩
    by_cases hs : s = .inr 0 <;> simp [setData, outputSplit, hs]
  change M.mulVec (fun x => v (r, setData (outputSplit.symm (y, u)) x))
    (readData (outputSplit.symm (y, u))) =
    M.mulVec (fun x => v (r, outputSplit.symm (x, u))) y
  simp only [hdata, hset]

theorem onData_dot (M : Matrix W W ℂ) (hM : Mᴴ * M = 1) (v w : R × Out → ℂ) :
    star (onData M v) ⬝ᵥ onData M w = star v ⬝ᵥ w := by
  rw [← keepEarlierPorts_dot p (onData M v) (onData M w)]
  simp only [onData_split, wordAction_dot p M hM, keepEarlierPorts_dot]

/-- The unselected compiled correction preserves every pair of input
columns, including coherences between reference basis states. -/
theorem run_dot (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) (v w : R × W → ℂ) :
    star (run p sX sZ α ha h₀ d bX bZ v) ⬝ᵥ run p sX sZ α ha h₀ d bX bZ w =
      star v ⬝ᵥ w := by
  let U := weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)
  have hU : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hU' : U.adjoint.opᴴ * U.adjoint.op = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.adjoint.op_mem_unitaryGroup
  let D : (R × W → ℂ) →ₗ[ℂ] (R × Out → ℂ) :=
    ditRun p sX (reedSolomon α (d + 1)) d bX
  let Z : ((R × Env) × W → ℂ) →ₗ[ℂ] ((R × Env) × Out → ℂ) :=
    ditRun p sZ (reedSolomon α (2 * d + 1)) (d / 2) bZ
  let v' := keepEarlierPorts (D v)
  let w' := keepEarlierPorts (D w)
  change star (onData U.adjoint.op (Z (wordAction U.op v'))) ⬝ᵥ
    onData U.adjoint.op (Z (wordAction U.op w')) = _
  exact (onData_dot (R := R × Env) p _ hU' _ _).trans
    ((ditRun_dot (R := R × Env) p sZ _ (d / 2) bZ _ _).trans
      ((wordAction_dot (R := R × Env) p _ hU v' w').trans
        ((keepEarlierPorts_dot p (D v) (D w)).trans
          (ditRun_dot p sX _ d bX v w))))

end FTQCLean.AharonovBenOr.CompiledRecoveryAttachment
