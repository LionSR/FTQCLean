/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.KrausMarginals
/-!
# Marginals of a Bell state under discard and postselection

Discarding the second qubit preserves the first qubit's density matrix.
Postselecting the second qubit on zero gives the first qubit zero support
on the one outcome, even after normalizing the selected branch.
-/

open Matrix KrausFamily
open scoped ComplexOrder Kronecker

private def bellKet (x : Bool × Bool) : ℂ :=
  if x.1 = x.2 then 1 else 0

private noncomputable def bellDensity : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 / 2 : ℝ) • vecMulVec bellKet (star bellKet)

private def zeroProjector : Matrix Bool Bool ℂ :=
  diagonal fun b => if b then 0 else 1

private def selectZero : KrausFamily Bool Bool := single zeroProjector

private def keep : KrausFamily Bool Bool := single 1

private theorem bellDensity_psd : bellDensity.PosSemidef := by
  exact (posSemidef_vecMulVec_self_star bellKet).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private theorem bellDensity_trace : bellDensity.trace = 1 := by
  norm_num [bellDensity, trace, diag, Fintype.sum_prod_type, Fintype.sum_bool,
    bellKet, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply]

private theorem bell_marginal_true : (partialTraceRight bellDensity) true true = 1 / 2 := by
  norm_num [partialTraceRight_apply, bellDensity, Fintype.sum_bool, bellKet, vecMulVec_apply,
    Pi.star_apply, Matrix.smul_apply]

private theorem selectZero_marginal_diagonal (b : Bool) :
    (partialTraceRight ((keep.prod selectZero).map bellDensity)) b b =
      if b then 0 else 1 / 2 := by
  let unique : Unique (keep.prod selectZero).Index :=
    ⟨⟨(), ()⟩, fun ⟨(), ()⟩ => rfl⟩
  rw [KrausFamily.map_apply, Fintype.sum_unique]
  change (partialTraceRight (((1 : Matrix Bool Bool ℂ) ⊗ₖ zeroProjector) * bellDensity *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ zeroProjector)ᴴ)) b b = _
  cases b <;> norm_num [partialTraceRight_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, kroneckerMap_apply,
    conjTranspose_apply, zeroProjector, bellDensity, bellKet, vecMulVec_apply,
    Pi.star_apply, Matrix.smul_apply]

example : bellDensity.PosSemidef ∧ bellDensity.trace = 1 :=
  ⟨bellDensity_psd, bellDensity_trace⟩

example :
    partialTraceRight ((keep.prod (discard Bool)).map bellDensity) =
      partialTraceRight bellDensity := by
  rw [partialTraceRight_map_prod keep _ (isTP_discard Bool), keep, KrausFamily.map_single,
    Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

example : partialTraceRight ((keep.prod selectZero).map bellDensity) ≠
    keep.map (partialTraceRight bellDensity) := by
  intro h
  have hx := congrArg (fun M : Matrix Bool Bool ℂ => M true true) h
  change (partialTraceRight ((keep.prod selectZero).map bellDensity)) true true =
    keep.map (partialTraceRight bellDensity) true true at hx
  rw [selectZero_marginal_diagonal, keep, KrausFamily.map_single, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, bell_marginal_true] at hx
  norm_num at hx

example (c : ℂ) : c • partialTraceRight ((keep.prod selectZero).map bellDensity) ≠
    partialTraceRight bellDensity := by
  intro h
  have hx := congrArg (fun M : Matrix Bool Bool ℂ => M true true) h
  change (c • partialTraceRight ((keep.prod selectZero).map bellDensity)) true true =
    (partialTraceRight bellDensity) true true at hx
  rw [Matrix.smul_apply, smul_eq_mul, selectZero_marginal_diagonal, bell_marginal_true] at hx
  norm_num at hx

example : ((keep.prod selectZero).map bellDensity).trace = 1 / 2 := by
  rw [← trace_partialTraceRight, trace, Fintype.sum_bool]
  change (partialTraceRight ((keep.prod selectZero).map bellDensity)) true true +
    (partialTraceRight ((keep.prod selectZero).map bellDensity)) false false = 1 / 2
  rw [selectZero_marginal_diagonal true, selectZero_marginal_diagonal false]
  norm_num

example :
    partialTraceRight ((keep.prod (discard Bool)).map bellDensity) =
      partialTraceRight ((keep.prod (single (1 : Matrix PUnit PUnit ℂ))).map
        (partialTraceRight bellDensity ⊗ₖ (1 : Matrix PUnit PUnit ℂ))) := by
  have hkeep : keep.IsTP := (isUnitary_single (one_mem _)).isTP
  have henc : (single (1 : Matrix PUnit PUnit ℂ)).IsTP := (isUnitary_single (one_mem _)).isTP
  exact (leadingCorrection_clean_witness keep (discard Bool) _ hkeep (isTP_discard Bool) henc
    bellDensity_psd bellDensity_trace PosSemidef.one (by simp)).2.2.2.2.2
