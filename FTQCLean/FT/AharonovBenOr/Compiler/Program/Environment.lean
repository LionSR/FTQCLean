/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Dilation
import QICLean.Channel.Dilation.Stinespring

/-!
# Stinespring dilation on a prescribed work register

The physical register can be larger than the environment index.
This uses the Gram-matrix extension and trace lemmas behind
QICLean’s unitary dilation, with an arbitrary input isometry.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Program

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

theorem realizes_environment (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (j : T.Index ↪ Z) :
    ∃ U : Matrix.unitaryGroup (Y × Z) ℂ, realizes P R U = T.map := by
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
  obtain ⟨U, hu⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq W A hw
  refine ⟨U, ?_⟩
  rw [realizes, hp, hr]
  apply LinearMap.ext
  intro D
  let V : Matrix (Y × Z) (Y × Z) ℂ := U
  have he : V * (A * D * Aᴴ) * Vᴴ = W * D * Wᴴ := by
    rw [hu, conjTranspose_mul]
    simp only [V, Matrix.mul_assoc]
  have hf : W * D * Wᴴ = (1 ⊗ₖ B) *
      (stinespringVGen T.op * D * (stinespringVGen T.op)ᴴ) * (1 ⊗ₖ B)ᴴ := by
    simp only [W, conjTranspose_mul, Matrix.mul_assoc]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, KrausFamily.map_single,
    KrausFamily.map_single, KrausFamily.map_traceRight, he, hf,
    partialTraceRight_kronecker_conj_of_right_isometry _ _ hb, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, KrausFamily.map_eq_partialTraceRight]

theorem Synthesis.shrink (h' : Synthesis G M)
    (P : Program G N M) (R : Program G M N)
    {A : Matrix (Y × Z) Y ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map) (z : Z) :
    Synthesis G N := by
  apply h'.reduce P R
  intro V
  exact realizes_environment P R ha hp hr (KrausFamily.single (V : Matrix Y Y ℂ))
    (KrausFamily.isUnitary_single V.property).isTP
    ⟨fun _ => z, fun _ _ _ => @Subsingleton.elim Unit _ _ _⟩

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
