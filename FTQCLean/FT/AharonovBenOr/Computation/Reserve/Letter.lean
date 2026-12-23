/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Alphabet

/-!
# Projective density supplies an executable letter
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q}

open PolynomialDensity ClosedSubgroupTangent

theorem has_gate {N : Type} [Fintype N] [DecidableEq N] [Nontrivial N]
    {U : Set (Matrix.unitaryGroup N ℂ)} (h : Universal U) : Nonempty U := by
  by_contra he
  let J := Matrix.unitaryGroup N ℂ
  let K := Subgroup.closure (U ∪ ScalarSet N)
  have scalar (v : J) (hv : v ∈ K) : ∃ z : ℂ, v.val = z • (1 : Matrix N N ℂ) := by
    induction hv using Subgroup.closure_induction with
    | mem g hg => exact hg.elim (fun h => False.elim (he ⟨⟨g, h⟩⟩)) id
    | one => exact ⟨1, (one_smul ℂ _).symm⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x * y, by rw [Submonoid.coe_mul, hx, hy, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]⟩
    | inv a _ ha =>
      obtain ⟨x, hx⟩ := ha
      exact ⟨star x, by rw [coe_inv', hx, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne N
  have hc : IsClosed {g : J | g.val i j = 0} :=
    isClosed_eq (continuous_subtypeVal.matrix_elem i j) continuous_const
  have hz (v : J) (hv : v ∈ K) : v.val i j = 0 := by
    obtain ⟨z, rfl'⟩ := scalar v hv
    simp [rfl', hij]
  have hv : (PolynomialDensity.exchange i j).val i j = 0 :=
    closure_minimal (fun _ hg => hz _ hg) hc (h.projective (PolynomialDensity.exchange i j))
  have hz' := congrFun (exchange_apply (a := i) (b := j) (Pi.single j 1)) i
  simp [Matrix.mulVec_single, hv] at hz'

theorem valid_gate (h : W.Valid) : Nonempty W.letters := by
  let _ := h.alphabet_size
  let _ := h.fan_in
  exact has_gate h.universal

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
