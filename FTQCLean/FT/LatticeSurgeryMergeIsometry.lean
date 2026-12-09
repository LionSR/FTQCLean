/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryXX

/-!
# The rough merge as a map of logical qubits

Horsman, Fowler, Devitt and Van Meter describe the rough merge of two planar patches carrying
`|ψ⟩ = α |0⟩ + β |1⟩` and `|φ⟩ = α' |0⟩ + β' |1⟩` as a measurement of `X_L X_L` with outcome
`M`, followed by an identification of the merged patch with one logical qubit
(`|0⟩_L ↦ (|00⟩ + (-1)^M |11⟩) / √2`, `|1⟩_L ↦ (|01⟩ + (-1)^M |10⟩) / √2`, eq. `mnb`). The
result is the merge product `ψ M φ = α' |ψ⟩ + (-1)^M β' |ψ̄⟩`, `|ψ̄⟩ = X |ψ⟩` (eq. `stabrep`),
and the outcome `M` occurs with probability `(|α α' + (-1)^M β β'|² + |β α' + (-1)^M α β'|²)/2`
(eq. `ems`).

This file proves these statements for any two `LogicalBlock`s, with the merged patch the block
`LatticeSurgery.grownBlock` of `FTQCLean.FT.LatticeSurgeryXX`: its code is the code after the
measurement of `X̄₁ X̄₂`, its logical operators are `X̄' = X̄₁` and `Z̄' = Z̄₁ Z̄₂`, and its
encoded states are `|0̄'⟩ = (|0̄0̄⟩ + (-1)^M |1̄1̄⟩)/√2`, `|1̄'⟩ = (|1̄0̄⟩ + (-1)^M |0̄1̄⟩)/√2`.
Horsman's identification `mnb` uses `X̄₂` as the logical `X` instead; the two frames differ by
the sign `(-1)^M` on `|1̄'⟩` (`LatticeSurgery.grow_wrong_frame`), which exchanges the two forms of
eq. `stabrep`.

The encoding `c ↦ c₀ |0̄'⟩ + c₁ |1̄'⟩` of the merged block is an isometry
(`LatticeSurgery.LogicalBlock.star_encode_dotProduct`), so the merge is: project onto the
`(-1)^M` eigenspace of `X̄₁ X̄₂`, then read the result through this isometry.

Source: C. Horsman, A. G. Fowler, S. Devitt, R. Van Meter, *Surface code quantum computing by
lattice surgery*, New J. Phys. 14 (2012) 123011, arXiv:1111.4022, §3 (eqs. `mergstate`, `ems`,
`mnb`, `stabrep`).

## Main statements

* `LatticeSurgery.LogicalBlock.encode`, `LatticeSurgery.LogicalBlock.star_encode_dotProduct`:
  the encoding of a logical qubit into a block is an isometry.
* `LatticeSurgery.xxMerge_eq_encode`: the post-measurement state of the rough merge is `1/√2`
  times the encoding into the merged block of
  `(α α' + (-1)^M β β', β α' + (-1)^M α β')` (eq. `ems` with the identification `mnb`).
* `LatticeSurgery.xxMerge_stabrep`: the same as `α' |ψ⟩ + (-1)^M β' |ψ̄⟩` in the merged block
  (eq. `stabrep`).
* `LatticeSurgery.xxMerge_prob`: the probability of the outcome `M`.
* `LatticeSurgery.xxMerge_mem_codeSpace`: the merged state lies in the code space of the merged
  code.
* `LatticeSurgery.grownBlock_ket_zero_eq_ketX`, `LatticeSurgery.grownBlock_grownBlock_ket_zero`:
  the encoded `|0̄⟩` of a patch merged from two (three) patches is a Bell (GHZ) state of the
  parts in the `X` basis, with the Pauli frame fixed by the outcomes; splitting such a patch
  back along the same seams leaves these states (§5.2, Experiment 1, with rough splits).

## Scope

**Scope restriction (lattice surgery at the level of logical blocks):** the merged code is the
stabilizer code after the measurement of `X̄₁ X̄₂` on two abstract blocks
(`LatticeSurgery.grownCode`), not the deformed planar patch of `FTQCLean.FT.LatticeSurgeryXX`
with its seam qubits; the identification of the two (`LatticeSurgery.roughSplit_iff`,
`LatticeSurgery.roughMerge_seam_sum`) is not composed with the statements here, and the smooth
(computational-basis) version of Experiment 1 and the splits of more than three patches are not
stated. See `docs/paper-gaps/horsman_merge_logical_level.tex`.
-/

open Matrix

namespace LatticeSurgery

namespace LogicalBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LogicalBlock ι)

/-- The encoding of the logical state `c₀ |0⟩ + c₁ |1⟩` into the block `B`. -/
noncomputable def encode (c : F2 → ℂ) : (ι → F2) → ℂ := c 0 • B.ket 0 + c 1 • B.ket 1

/-- **The encoding is an isometry**: `⟨B c, B c'⟩ = ⟨c, c'⟩`. -/
theorem star_encode_dotProduct (c c' : F2 → ℂ) :
    star (B.encode c) ⬝ᵥ B.encode c' = star (c 0) * c' 0 + star (c 1) * c' 1 := by
  simp only [encode, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, B.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide,
    show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
  ring

theorem encode_mem_codeSpace (c : F2 → ℂ) : B.encode c ∈ B.code.codeSpace :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (B.ket_mem_codeSpace 0))
    (Submodule.smul_mem _ _ (B.ket_mem_codeSpace 1))

end LogicalBlock

section Merge

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable (B₁ : LogicalBlock ι₁) (B₂ : LogicalBlock ι₂)

private theorem inv_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
    (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The logical coefficients of the merge product (Horsman et al., arXiv:1111.4022, eq. `ems`
with the identification `mnb`): `(α α' + (-1)^M β β', β α' + (-1)^M α β')`. -/
noncomputable def mergeCoeff (m : F2) (α β α' β' : ℂ) : F2 → ℂ := fun a =>
  if a = 0 then α * α' + (-1 : ℂ) ^ m.val * (β * β') else β * α' + (-1 : ℂ) ^ m.val * (α * β')

/-- **The rough merge as a map of logical qubits** (Horsman et al., arXiv:1111.4022, eqs. `ems`
and `mnb`): measuring `X̄₁ X̄₂` with outcome `m` on `(α |0̄⟩ + β |1̄⟩) ⊗ (α' |0̄⟩ + β' |1̄⟩)`
leaves `1/√2` times the encoding into the merged block of `mergeCoeff m α β α' β'`. -/
theorem xxMerge_eq_encode (m : F2) (α β α' β' : ℂ) :
    Pauli.measProj (xxOp B₁ B₂) m *ᵥ
        tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (α' • B₂.ket 0 + β' • B₂.ket 1) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (grownBlock B₁ B₂ m).encode (mergeCoeff m α β α' β') := by
  rw [LogicalBlock.encode, grownBlock_ket_zero, grownBlock_ket_one, grownKet0]
  simp only [tensorSum_add_left, tensorSum_add_right, tensorSum_smul_left, tensorSum_smul_right,
    Matrix.mulVec_add, Matrix.mulVec_smul, xxMerge_on_ket, F2.add_self, zero_add, mergeCoeff,
    show (1 : F2) ≠ 0 by decide, ↓reduceIte]
  have hs := inv_sqrt2_sq
  set s := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl
  · simp only [show (0 : F2).val = 0 from rfl, pow_zero, one_mul]
    linear_combination (-((α * α' + β * β') *
      (tensorSum (B₁.ket 0) (B₂.ket 0) x + tensorSum (B₁.ket 1) (B₂.ket 1) x) +
      (β * α' + α * β') *
        (tensorSum (B₁.ket 1) (B₂.ket 0) x + tensorSum (B₁.ket 0) (B₂.ket 1) x))) * hs
  · simp only [show (1 : F2).val = 1 from rfl, pow_one]
    linear_combination (-((α * α' + -1 * (β * β')) *
      (tensorSum (B₁.ket 0) (B₂.ket 0) x + -1 * tensorSum (B₁.ket 1) (B₂.ket 1) x) +
      (β * α' + -1 * (α * β')) *
        (tensorSum (B₁.ket 1) (B₂.ket 0) x + -1 * tensorSum (B₁.ket 0) (B₂.ket 1) x))) * hs

/-- **The merge product** (Horsman et al., arXiv:1111.4022, eq. `stabrep`): in the merged block,
`ψ M φ = α' |ψ⟩ + (-1)^M β' |ψ̄⟩`, where `|ψ⟩ = α |0̄'⟩ + β |1̄'⟩` and `|ψ̄⟩ = X̄' |ψ⟩`. -/
theorem xxMerge_stabrep (m : F2) (α β α' β' : ℂ) :
    Pauli.measProj (xxOp B₁ B₂) m *ᵥ
        tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (α' • B₂.ket 0 + β' • B₂.ket 1) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (α' • (α • (grownBlock B₁ B₂ m).ket 0 + β • (grownBlock B₁ B₂ m).ket 1) +
          ((-1 : ℂ) ^ m.val * β') •
            (β • (grownBlock B₁ B₂ m).ket 0 + α • (grownBlock B₁ B₂ m).ket 1)) := by
  rw [xxMerge_eq_encode, LogicalBlock.encode]
  simp only [mergeCoeff, show (1 : F2) ≠ 0 by decide, ↓reduceIte]
  congr 1
  module

/-- **The probability of the merge outcome** (Horsman et al., arXiv:1111.4022, eq. `ems`):
the squared norm of the post-measurement state is
`(|α α' + (-1)^M β β'|² + |β α' + (-1)^M α β'|²) / 2`. -/
theorem xxMerge_prob (m : F2) (α β α' β' : ℂ) :
    let φ := Pauli.measProj (xxOp B₁ B₂) m *ᵥ
      tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (α' • B₂.ket 0 + β' • B₂.ket 1)
    star φ ⬝ᵥ φ = (1 / 2 : ℂ) *
      (star (mergeCoeff m α β α' β' 0) * mergeCoeff m α β α' β' 0 +
        star (mergeCoeff m α β α' β' 1) * mergeCoeff m α β α' β' 1) := by
  intro φ
  have hr : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [Complex.conj_ofReal]
  simp only [φ, xxMerge_eq_encode, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    LogicalBlock.star_encode_dotProduct, hr, ← mul_assoc, inv_sqrt2_sq]

/-- The merged state lies in the code space of the merged code. -/
theorem xxMerge_mem_codeSpace (m : F2) (α β α' β' : ℂ) :
    Pauli.measProj (xxOp B₁ B₂) m *ᵥ
        tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (α' • B₂.ket 0 + β' • B₂.ket 1) ∈
      (grownCode B₁ B₂ m).codeSpace := by
  rw [xxMerge_eq_encode]
  exact Submodule.smul_mem _ _ ((grownBlock B₁ B₂ m).encode_mem_codeSpace _)

/-- **A Bell pair by a rough split** (Horsman et al., arXiv:1111.4022, §5.2, Experiment 1, in the
Hadamard-basis form obtained with rough splits): the encoded `|0̄'⟩` of the merged block is the
state `(|0̄0̄⟩ + (-1)^M |1̄1̄⟩) / √2` of the two blocks, so splitting the merged patch prepared in
`|0̄'⟩` leaves this Bell pair, which is `(|+̄ +̄_M⟩ + |-̄ -̄_M⟩) / √2` in the `X` basis. -/
theorem grownBlock_ket_zero_eq_ketX (m : F2) :
    (grownBlock B₁ B₂ m).ket 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (tensorSum (B₁.ketX 0) (B₂.ketX m) + tensorSum (B₁.ketX 1) (B₂.ketX (1 + m))) := by
  rw [grownBlock_ket_zero, grownKet0]
  have hs := inv_sqrt2_sq
  simp only [LogicalBlock.ketX, tensorSum_add_left, tensorSum_add_right, tensorSum_smul_left,
    tensorSum_smul_right]
  set s := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl
  · simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, add_zero,
      pow_zero, pow_one, one_mul]
    linear_combination (-2 * s * (tensorSum (B₁.ket 0) (B₂.ket 0) x +
      tensorSum (B₁.ket 1) (B₂.ket 1) x)) * hs
  · simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, F2.add_self,
      pow_zero, pow_one, one_mul]
    linear_combination (-2 * s * (tensorSum (B₁.ket 0) (B₂.ket 0) x -
      tensorSum (B₁.ket 1) (B₂.ket 1) x)) * hs

/-- **A GHZ state by two rough splits** (Horsman et al., arXiv:1111.4022, §5.2, Experiment 1:
"subsequent splittings will produce higher-dimensional GHZ states", here in the Hadamard basis):
the encoded `|0̄''⟩` of the block obtained by merging `B₁`, `B₂` (outcome `M`) and then `B₃`
(outcome `M'`) is `(|+̄ +̄_M +̄_{M'}⟩ + |-̄ -̄_M -̄_{M'}⟩) / √2`. -/
theorem grownBlock_grownBlock_ket_zero {ι₃ : Type*} [Fintype ι₃] [DecidableEq ι₃]
    (B₃ : LogicalBlock ι₃) (m m' : F2) :
    (grownBlock (grownBlock B₁ B₂ m) B₃ m').ket 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (tensorSum (tensorSum (B₁.ketX 0) (B₂.ketX m)) (B₃.ketX m') +
        tensorSum (tensorSum (B₁.ketX 1) (B₂.ketX (1 + m))) (B₃.ketX (1 + m'))) := by
  rw [grownBlock_ket_zero, grownKet0, grownBlock_ket_zero, grownBlock_ket_one, grownKet0]
  have hs := inv_sqrt2_sq
  simp only [LogicalBlock.ketX, tensorSum_add_left, tensorSum_add_right, tensorSum_smul_left,
    tensorSum_smul_right]
  set s := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set T : F2 → F2 → F2 → ℂ := fun a b c => tensorSum (tensorSum (B₁.ket a) (B₂.ket b))
    (B₃.ket c) x
  have e : ∀ a b c, tensorSum (tensorSum (B₁.ket a) (B₂.ket b)) (B₃.ket c) x = T a b c :=
    fun _ _ _ => rfl
  simp only [e]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one m' with rfl | rfl
  · simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, add_zero,
      pow_zero, pow_one, one_mul]
    linear_combination (-2 * s ^ 2 * (T 0 0 0 + T 1 1 0 + T 1 0 1 + T 0 1 1)) * hs
  · simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, add_zero,
      F2.add_self, pow_zero, pow_one, one_mul]
    linear_combination (-2 * s ^ 2 * (T 0 0 0 + T 1 1 0 - T 1 0 1 - T 0 1 1)) * hs
  · simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, add_zero,
      F2.add_self, pow_zero, pow_one, one_mul]
    linear_combination (-2 * s ^ 2 * (T 0 0 0 - T 1 1 0 + T 1 0 1 - T 0 1 1)) * hs
  · simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl,
      F2.add_self, pow_zero, pow_one, one_mul]
    linear_combination (-2 * s ^ 2 * (T 0 0 0 - T 1 1 0 - T 1 0 1 + T 0 1 1)) * hs

end Merge

end LatticeSurgery
