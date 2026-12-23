/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.MarginalChannel

/-!
# The erasure argument on the span of all correctable amplitudes
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {X Y Z D C I J : Type}
    {e : Y ≃ D × C} {E : Matrix Y X ℂ} {V : Matrix Z X ℂ} {K L : KrausFamily Y Z}
open scoped ComplexOrder

section

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
variable [DecidableEq D] [Fintype I]

theorem CorrectsOn.agree [Nonempty X] (hc : CorrectsOn e E V K) (hl : CorrectsOn e E V L)
    (hk : K.IsTP) (ht : L.IsTP) (hv : Vᴴ * V = 1)
    {M N : Matrix Y I ℂ} (hm : M ∈ errorsAt e E I) (hn : N ∈ errorsAt e E I) :
    K.map (M * Nᴴ) = L.map (M * Nᴴ) := by
  refine Submodule.span_induction₂ (p := fun A B _ _ => K.map (A * Bᴴ) = L.map (A * Bᴴ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hn
  · rintro _ _ ⟨d, b, A, rfl⟩ ⟨d', b', B, rfl⟩
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ A Bᴴ]
    let x := Classical.arbitrary X
    rw [(hc d b).cross (hc d' b') hk hv x, (hl d b).cross (hl d' b') ht hv x]
  · simp
  · simp
  · intro a b c _ _ _ ha hb
    rw [Matrix.add_mul, map_add, map_add, ha, hb]
  · intro a b c _ _ _ hb hc'
    rw [Matrix.conjTranspose_add, Matrix.mul_add, map_add, map_add, hb, hc']
  · intro a b c _ _ hb
    rw [Matrix.smul_mul, map_smul, map_smul, hb]
  intro a b c _ _ hc'
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, map_smul, map_smul, hc']

end

theorem state_channel [Finite Y] {M : Matrix Y Y ℂ} (hm : M.PosSemidef) :
    ∃ F : KrausFamily Unit Y, F.map (Matrix.single () () 1) = M := by
  let _ := Fintype.ofFinite Y
  obtain ⟨n, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hm
  let F : KrausFamily Unit Y := ⟨Fin n, fun a => Matrix.of fun i _ => v a i⟩
  refine ⟨F, ?_⟩
  ext i j
  rw [KrausFamily.map_matrixUnit_apply, Matrix.sum_apply]
  rfl

theorem map_on_columns (F : KrausFamily Unit Y) :
    F.map (Matrix.single () () 1) = ∑ i, F.op i * (F.op i)ᴴ := by
  have he : Matrix.single () () (1 : ℂ) = (1 : Matrix Unit Unit ℂ) := by
    ext i j
    simp
  rw [he, KrausFamily.map_apply]
  simp only [Matrix.mul_one]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
