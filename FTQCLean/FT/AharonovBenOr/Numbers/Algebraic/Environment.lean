/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Extension
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Environment

/-!
# Subfield-preserving Stinespring dilation on the actual work layout
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open FinitePrecision FinitePrecision.BitTime

variable {Q : Ports} {G : Alphabet Q} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

def AlgebraicKraus (T : KrausFamily X Y) := ∀ i, Algebraic (T.op i)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem algebraic_inclusion (j : Y ↪ X) : Algebraic (basisInclusion j) :=
  fun a b => Algebraic.one X a (j b)

theorem field_environment {S : Subfield ℂ} (hs : ∀ z ∈ S, star z ∈ S)
    (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : InField S A)
    (et : ∀ i, InField S (T.op i)) (j : T.Index ↪ Z) :
    ∃ U : Matrix.unitaryGroup (Y × Z) ℂ, InField S U.val ∧ realizes P R U = T.map := by
  classical
  let B := basisInclusion j
  have hb : Bᴴ * B = 1 := basisInclusion_isIsometry j
  let W := ((1 : Matrix Y Y ℂ) ⊗ₖ B) * stinespringVGen T.op
  have hw : Wᴴ * W = Aᴴ * A := by
    rw [ha, ← KrausFamily.isTP_iff_effect_eq_one.mp ht,
      ← KrausFamily.stinespringVGen_conjTranspose_mul]
    simp only [W, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 ⊗ₖ Bᴴ), ← mul_kronecker_mul, Matrix.one_mul, hb,
      one_kronecker_one, Matrix.one_mul]
  have ew : InField S W := by
    apply InField.mul
    · exact fun i k => S.mul_mem (InField.one S Y i.1 k.1)
        (InField.one S Z i.2 (j k.2))
    exact fun i k => et i.2 i.1 k
  obtain ⟨U, eu, hu⟩ := Column.unitary_field hs ha (hw.trans ha) ea ew
  refine ⟨U, eu, ?_⟩
  rw [realizes, hp, hr]
  apply LinearMap.ext
  intro D
  let V : Matrix (Y × Z) (Y × Z) ℂ := U
  have he : V * (A * D * Aᴴ) * Vᴴ = W * D * Wᴴ := by
    rw [← hu, conjTranspose_mul]
    simp only [V, Matrix.mul_assoc]
  have hf : W * D * Wᴴ = (1 ⊗ₖ B) *
      (stinespringVGen T.op * D * (stinespringVGen T.op)ᴴ) * (1 ⊗ₖ B)ᴴ := by
    simp only [W, conjTranspose_mul, Matrix.mul_assoc]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, KrausFamily.map_single,
    KrausFamily.map_single, KrausFamily.map_traceRight, he, hf,
    partialTraceRight_kronecker_conj_of_right_isometry _ _ hb, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, KrausFamily.map_eq_partialTraceRight]

theorem algebraic_environment (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : Algebraic A)
    (et : AlgebraicKraus T) (j : T.Index ↪ Z) :
    ∃ U : Matrix.unitaryGroup (Y × Z) ℂ, Algebraic U.val ∧ realizes P R U = T.map :=
  field_environment algebraicField_star P R ha hp hr T ht ea et j

end

end FTQCLean.AharonovBenOr.LevelReduction.Program
