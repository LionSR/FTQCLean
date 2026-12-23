/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.CoefficientField
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Align

/-!
# Column alignment stays in the chosen subfield
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column

noncomputable section

open scoped ComplexOrder

variable {N J : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {x y z : N → ℂ}

variable {S : Subfield ℂ}

theorem field_alignment (hs : ∀ z ∈ S, star z ∈ S)
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (ha : ∀ i, x i ∈ S) (hb : ∀ i, y i ∈ S) :
    ∃ U : Un, InField S U.val ∧ U.val *ᵥ x = y ∧
      ∀ z : N → ℂ, star x ⬝ᵥ z = 0 → star y ⬝ᵥ z = 0 → U.val *ᵥ z = z := by
  have h (i : N) : (x - y) i ∈ S := S.sub_mem (ha i) (hb i)
  have hc : star (x - y) ⬝ᵥ x ∈ S :=
    S.sum_mem fun i _ => S.mul_mem (hs _ (h i)) (ha i)
  refine ⟨⟨_, correction_unitary (identity hx hy)⟩, ?_,
    correction_moves hx hy, fun _ h g => correction_preserves h g _⟩
  intro i j
  exact S.sub_mem (InField.one S N i j)
    (S.mul_mem (S.inv_mem hc) (S.mul_mem (h i) (hs _ (h j))))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column
