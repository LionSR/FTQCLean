/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ChoiWitness
import QICLean.Analysis.Order.DensityMatrix

/-!
# Controlling the Choi matrix with a complete trace norm estimate

For an input register of size n a diamond error e moves the
unnormalized Choi matrix by at most n times e in trace norm.
The Hermitian error is bounded below by minus this amount times I.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Calibrate

noncomputable section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {δ ε q : ℝ}

open scoped ComplexOrder MatrixOrder

def cup (X : Type) [DecidableEq X] : X × X → ℂ :=
  fun i => if i.1 = i.2 then 1 else 0

def bell (X : Type) [DecidableEq X] := vecMulVec (cup X) (star (cup X))

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem table_bell (L : Process X Y) : table L = tensorMapIdLM L (bell X) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have he : bipartiteSlice (bell X) j l = Matrix.single j l 1 := by
    ext x y
    simp only [bell, bipartiteSlice_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      cup, Matrix.single_apply]
    split_ifs <;> simp_all
  rw [tensorMapIdLM_apply, tensorMapId_apply, he]
  rfl

theorem bell_norm (X : Type) [Fintype X] [DecidableEq X] :
    rectangularTraceNorm (bell X) = Fintype.card X := by
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef
    (show (bell X).PosSemidef from posSemidef_vecMulVec_self_star _)]
  simp [bell, cup, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fintype.sum_prod_type]

theorem table_norm {L : Process X Y} (h : Diamond L ε) :
    rectangularTraceNorm (table L) ≤ ε * Fintype.card X := by
  rw [table_bell]
  simpa only [bell_norm] using h X (bell X)

open scoped Matrix.Norms.L2Operator in
theorem buffer {M : Matrix X X ℂ} (h : M.IsHermitian) (hb : rectangularTraceNorm M ≤ q) :
    (M + (↑q : ℂ) • (1 : Matrix X X ℂ)).PosSemidef := by
  obtain ⟨P, N, hp, hn, he, ht⟩ :=
    (hermitian_rectangularTraceNorm_le_iff_exists_posSemidef_sub h q).mp hb
  have hp' : 0 ≤ P.trace.re := (RCLike.nonneg_iff.mp hp.trace_nonneg).1
  have he' : ‖N‖ ≤ q := hn.l2_opNorm_le_trace_re.trans (by linarith)
  have hl : N ≤ algebraMap ℝ (Matrix X X ℂ) q :=
    (CStarAlgebra.norm_le_iff_le_algebraMap N ((norm_nonneg _).trans he') hn.nonneg).mp he'
  rw [Algebra.algebraMap_eq_smul_one] at hl
  have ha : N ≤ (↑q : ℂ) • (1 : Matrix X X ℂ) := by simpa using hl
  rw [he, sub_add_eq_add_sub, add_sub_assoc]
  exact Matrix.nonneg_iff_posSemidef.mp (add_nonneg hp.nonneg (sub_nonneg.mpr ha))

end

end FTQCLean.AharonovBenOr.LevelReduction.Calibrate
