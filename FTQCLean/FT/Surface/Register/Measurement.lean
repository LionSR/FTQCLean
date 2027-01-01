/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Logical

/-!
# Logical Z measurement and reinitialization

The logical branch projects onto bit `b` and replaces that bit with
zero. Its normalization is proved by summing all physical words giving
that bit. Both possible outcomes remain available to the computation.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Logical

variable {n m : ℕ}

noncomputable def readColumn (i : Fin n) (b : F2) (x : Bits n) : State n :=
  if x i = b then ket (Function.update x i 0) else 0

noncomputable def read (i : Fin n) (b : F2) : State n → State n :=
  linear (readColumn i b)

theorem ket_zero_of_ne (a : F2) (z : PatchWord m) (h : a ≠ Readout.rawBit z) :
    (surfaceLogicalBlock m).ket a z = 0 := by
  have enc := (surfaceLogicalBlock m).ket_mem_codeSpace a
  by_cases hz : z ∈ (surfaceCode m).C_Z.dual
  · rw [Readout.representative enc hz, ket_apply_smul, ite_eq_right h]
  · exact CSSCode.apply_eq_zero_of_mem_codeSpace _ enc hz

theorem ket_fiber (m : ℕ) (b : F2) :
    ∑ z with Readout.rawBit z = b, Complex.normSq ((surfaceLogicalBlock m).ket b z) = 1 := by
  have unit : mass ((surfaceLogicalBlock m).ket b) = 1 := by
    apply Complex.ofReal_injective
    rw [mass_complex, LogicalBlock.star_ket_dotProduct, ite_eq_left rfl, Complex.ofReal_one]
  refine Eq.trans ?_ unit
  rw [sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : Readout.rawBit z = b
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ket_zero_of_ne b z (Ne.symm h), map_zero]

theorem read_basis (i : Fin n) (z : PatchWord m) (x : Bits n) :
    Readout.ideal i.succ (Target.ket m .zero) z *ᵥ basis m (extend x) =
      (surfaceLogicalBlock m).ket (Readout.rawBit z) z •
        encode m (readColumn i (Readout.rawBit z) x) := by
  unfold readColumn
  split_ifs with h
  · rw [encode_ket]
    funext u
    rw [Readout.ideal, patch_basis, extend_succ, Readout.replace, vecMulVec_single_mulVec, h,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, basis_update, Target.ket, mul_assoc]
  · rw [encode, Matrix.mulVec_zero, smul_zero]
    funext u
    rw [Readout.ideal, patch_basis, extend_succ, Readout.replace, vecMulVec_single_mulVec,
      ket_zero_of_ne _ z h, zero_smul, Pi.zero_apply, zero_mul, Pi.zero_apply]

theorem read_apply (i : Fin n) (z : PatchWord m) (ψ : State n) :
    Readout.ideal i.succ (Target.ket m .zero) z *ᵥ encode m ψ =
      (surfaceLogicalBlock m).ket (Readout.rawBit z) z •
        encode m (read i (Readout.rawBit z) ψ) := by
  rw [encode_sum, read, linear, encode, Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, read_basis, smul_comm]
  rfl

theorem read_continue {Y : Type} [DecidableEq Y] {k s : ℕ} (i : Fin n)
    (P : F2 → Controller (n + 1) s Y k) (m : ℕ) (ψ : State n) (y : Y) :
    ((Act.read i.succ .zero).ideal m).eval (fun b φ => (P b).ideal φ y) (encode m ψ) =
      ∑ b, (P b).ideal (encode m (read i b ψ)) y := by
  change ∑ z : PatchWord m, (P (Readout.rawBit z)).ideal
    (Readout.ideal i.succ (Target.ket m .zero) z *ᵥ encode m ψ) y = _
  simp only [read_apply, Controller.ideal_smul]
  rw [← sum_fiberwise univ (@Readout.rawBit m)]
  refine sum_congr rfl fun b _ => ?_
  refine Eq.trans (sum_congr rfl fun z hz => ?_)
    (show (∑ z with Readout.rawBit z = b, Complex.normSq ((surfaceLogicalBlock m).ket b z) *
      (P b).ideal (encode m (read i b ψ)) y) = _ from by
        rw [← Finset.sum_mul, ket_fiber, one_mul])
  rw [(mem_filter.mp hz).2]

end LatticeSurgery.Seam.Parallel.Register.Logical
