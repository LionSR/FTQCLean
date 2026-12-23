/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Binary.Separation

/-!
# A finite projection onto one skew pair

At each step take the difference with a diagonal conjugate.
The target survives, one other entry is removed and all earlier
zeros are preserved.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

variable {a b : N} {X : Matrix N N ℂ}

def Outside (a b : N) (q : N × N) : Prop :=
  ¬ (a = q.1 ∧ b = q.2) ∧ ¬ (b = q.1 ∧ a = q.2)

theorem RelativePhases.eliminate (hr : RelativePhases K) (hn : 4 < Fintype.card N)
    (h : a ≠ b) (hx : X ∈ lieAlgebra K) (ha : X a b ≠ 0) (S : Finset (N × N)) :
    ∃ Y ∈ lieAlgebra K, Y a b ≠ 0 ∧ ∀ q ∈ S, Outside a b q → Y q.1 q.2 = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨X, hx, ha, by simp⟩
  | @insert q S _ ih =>
    obtain ⟨Y, hy, hy', he⟩ := ih
    by_cases hz : Outside a b q
    · obtain ⟨D, hd, d, hd', hi, hj, hr'⟩ := hr.separate hn h hz.1 hz.2
      let Z := (D : Mat) * Y * (D : Mat)ᴴ - Y
      have hm : Z ∈ lieAlgebra K :=
        (lieAlgebra K).sub_mem (conj_mem_lieAlgebra (K.le_topologicalClosure hd) hy) hy
      refine ⟨Z, hm, ?_, ?_⟩
      · dsimp only [Z]
        rw [Matrix.sub_apply, diag_conjugate hd']
        exact sub_ne_zero.mpr fun heq => hr' (mul_right_cancel₀ hy' (heq.trans (one_mul _).symm))
      intro r hmem ho
      dsimp only [Z]
      rw [Matrix.sub_apply, diag_conjugate hd']
      rcases mem_insert.mp hmem with rfl | hmem
      · rw [hi, hj, star_one, one_mul, one_mul, sub_self]
      rw [he r hmem ho, mul_zero, sub_self]
    refine ⟨Y, hy, hy', ?_⟩
    intro r hmem ho
    rcases mem_insert.mp hmem with rfl | hmem
    · exact (hz ho).elim
    exact he r hmem ho

theorem RelativePhases.isolate (hr : RelativePhases K) (hn : 4 < Fintype.card N)
    (h : a ≠ b) (hx : X ∈ lieAlgebra K) (ha : X a b ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ edge a b w ∈ lieAlgebra K := by
  obtain ⟨Y, hy, hw, he⟩ := hr.eliminate hn h hx ha univ
  have he' := edge_eq h (mem_lieAlgebra_iff.mp hy).1
    (fun i j hi hj => he (i, j) (mem_univ _) ⟨hi, hj⟩)
  refine ⟨_, hw, ?_⟩
  rw [← he']
  exact hy

end

end FTQCLean.AharonovBenOr.PolynomialDensity
