/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Circuit

/-!
# One logical crossing of the physical merge

The first patch's logical X anticommutes with exactly the top seam
check and commutes with all inherited Z checks. It changes the
deterministic ideal ZZ bit on an encoded basis input.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

def target (m : ℕ) : Check m := .inr 0

def hit (m : ℕ) : Word m := Pi.single (target m) 1

def line (m : ℕ) : Early.Word m := Sum.elim (surfaceXLog m) 0

def crossing (m : ℕ) : DataBits m := Bell.pad (line m)

theorem old : Early.oldWord (line m) = 0 := by
  have h := surfaceXLog_mem_dual_C_Z m
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at h
  rw [Early.oldWord_blocks]
  change Sum.elim (_ *ᵥ surfaceXLog m) (_ *ᵥ (0 : SurfaceQubit m → F2)) = _
  rw [h, Matrix.mulVec_zero]
  funext j
  cases j <;> rfl

theorem crosses : (checks m).sz.check *ᵥ crossing m = hit m := by
  change surfaceMergeHZ m *ᵥ crossing m = _
  funext j
  cases j with
  | inl c =>
    have e := congrFun (old (m := m)) c
    rw [show hit m (.inl c) = 0 by simp [hit, target]]
    simpa only [Early.oldWord, Early.checks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.submatrix_apply, crossing, Bell.pad, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero] using e
  | inr c =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, crossing,
      Bell.pad, line, surfaceMergeHZ, surfaceXLog, hit, target, Pi.single_apply,
      ite_and, mul_ite]

theorem input : shift (line m) *ᵥ basis m 0 0 = basis m 1 0 := by
  have e : Pauli.ofX (line m) =
      blockPauli (Pauli.ofX (surfaceXLog m)) (1 : Pauli (SurfaceQubit m)) := by
    ext1
    · funext q
      cases q <;> rfl
    · funext q
      cases q <;> rfl
    rfl
  have eq : shift (line m) =
      Pauli.toMatrix (blockPauli (surfaceLogicalBlock m).logX (1 : Pauli (SurfaceQubit m))) :=
    congrArg Pauli.toMatrix e
  rw [eq, basis, toMatrix_blockPauli_mulVec_tensorSum, LogicalBlock.logX_mulVec_ket,
    zero_add, map_one, Matrix.one_mulVec]

theorem attach_line : attach m * shift (line m) = shift (crossing m) * attach m := by
  have z : Bell.pad (0 : Early.Word m) = 0 := by
    funext q
    cases q <;> rfl
  simpa only [crossing, Bell.spread, Bell.pa, CodeGrowth.W, z, zph_zero, Matrix.mul_one] using
    Bell.pass_attach (line m, 0)

theorem encoded (m : ℕ) (b : F2) :
    basis m b 0 ∈ (incoming m).codeSpace ∧ mass (basis m b 0) = 1 ∧
    ∀ y, Split.parityProj m y *ᵥ basis m b 0 = if b = y then basis m b 0 else 0 := by
  refine ⟨Persistent.basis_encoded _ _ _, ?_, fun y => ?_⟩
  · apply Complex.ofReal_injective
    rw [mass_complex, Persistent.basis_mass, Complex.ofReal_one]
  simp only [Split.parityProj, basis, zzMerge_action_on_basis, add_zero]

end LatticeSurgery.Seam.Parallel.Merged.Deadline
