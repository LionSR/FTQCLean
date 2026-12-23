/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Environment

/-!
# A uniform space charge for rectangular channels

The number of supplied Kraus operators can be unbounded even at
fixed arity. Factor their entry Gram matrix to obtain at most one
operator per input and output basis pair.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Program

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {X Y : Type}

def table (K : KrausFamily X Y) : Matrix (Y × X) K.Index ℂ :=
  Matrix.of fun y i => K.op i y.1 y.2

def moment (K : KrausFamily X Y) := table K * (table K)ᴴ

theorem entry (K : KrausFamily X Y) (x y : X) (i j : Y) :
    moment K (i, x) (j, y) = ∑ k, K.op k i x * star (K.op k j y) :=
  rfl

theorem effect_moment [Fintype Y] (K : KrausFamily X Y) (x y : X) :
    K.effect x y = ∑ i, moment K (i, y) (i, x) := by
  simp only [KrausFamily.effect, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    entry]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_comm _ _

theorem map_moment [Fintype X] [DecidableEq X] (K : KrausFamily X Y)
    (x y : X) (a : ℂ) (i j : Y) :
    K.map (Matrix.single x y a) i j = moment K (i, x) (j, y) * a := by
  rw [KrausFamily.map_apply, Matrix.sum_apply, entry, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply]
    ring
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne a x y i b hb, zero_mul]
  simp

variable [Fintype X] [Fintype Y] [DecidableEq X]

theorem bounded_environment (K : KrausFamily X Y) (hk : K.IsTP) :
    ∃ T : KrausFamily X Y, T.IsTP ∧ T.map = K.map ∧ Nonempty (T.Index ↪ Y × X) := by
  classical
  let B := CFC.sqrt (moment K)
  let T : KrausFamily X Y := ⟨Y × X, fun i => Matrix.of fun y x => B (y, x) i⟩
  have h : moment T = moment K := by
    have hs : B.IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg _).isSelfAdjoint
    change B * Bᴴ = _
    rw [hs.eq]
    exact CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose (table K)).nonneg
  refine ⟨T, ?_, ?_, ⟨Function.Embedding.refl _⟩⟩
  · rw [KrausFamily.isTP_iff_effect_eq_one, ← KrausFamily.isTP_iff_effect_eq_one.mp hk]
    ext
    rw [effect_moment, effect_moment, h]
  apply LinearMap.ext
  intro M
  rw [Matrix.matrix_eq_sum_single M, map_sum, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun y _ => ?_
  ext
  rw [map_moment, map_moment, h]

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
