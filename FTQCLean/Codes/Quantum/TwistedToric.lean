/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PermLift
import FTQCLean.Codes.Quantum.ClosedSurfaceCodes

/-!
# The `[[12, 2, 3]]` twisted toric code as a lifted product over `ℤ₃`

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.4, main.tex L578–580 and Fig. 6) describe a
`[[12, 2, 3]]` twisted toric code: the balanced product over `ℤ₃` of the cycle graphs with `3`
and `6` vertices, equivalently (Fig. 6 caption) a lifted product. Over the group algebra
`𝔽₂[ℤ₃]`, with `x` the generator, it is the Panteleev–Kalachev lifted product
`CSSCode.groupLiftedProduct` of the `1 × 1` matrix `A = (1 + x)` (the `3`-cycle) and the
`2 × 2` matrix `B = [[1, x], [1, 1]]` (the `6`-cycle, on which `ℤ₃` acts by rotation by two
steps). This file proves its parameters: `12` qubits, `2` logical qubits, `X`- and
`Z`-distance `3`.

It also records the comparison of App. A.5, L1062: the hypergraph product of the `3`-cycle and
the `6`-cycle has `36` qubits and also `2` logical qubits and distance `3`. The lifted product has
`3` times fewer physical qubits, but not `3` times fewer logical qubits.

**Local fix (E9):** the review states (App. A.5, L1062) that the numbers of `X`-checks,
`Z`-checks and logical qubits are smaller by the factor `ℓ`; for logical qubits this is false,
as the pair `twistedToric_numLogical`, `hgpCycles_numLogical` shows. Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

## Main statements

* `TwistedToric.card_qubits`, `TwistedToric.numLogical`, `TwistedToric.xDistance`,
  `TwistedToric.zDistance`, `TwistedToric.distance`: the parameters `[[12, 2, 3]]`.
* `TwistedToric.hgpCycles_card_qubits`, `TwistedToric.hgpCycles_numLogical`,
  `TwistedToric.hgpCycles_distance`: the hypergraph product `[[36, 2, 3]]`.
-/

open Finset Matrix

namespace TwistedToric

/-- The cyclic group `ℤ₃`, written multiplicatively. -/
abbrev Z3 : Type := Multiplicative (ZMod 3)

/-- The generator `x` of `ℤ₃`. -/
def gen : Z3 := Multiplicative.ofAdd 1

/-- The element `1 ∈ 𝔽₂[ℤ₃]`. -/
def one : Z3 → F2 := fun g => if g = 1 then 1 else 0

/-- The element `x ∈ 𝔽₂[ℤ₃]`. -/
def xElt : Z3 → F2 := fun g => if g = gen then 1 else 0

/-- The element `1 + x ∈ 𝔽₂[ℤ₃]`. -/
def onePlusX : Z3 → F2 := fun g => if g = 1 ∨ g = gen then 1 else 0

/-- The `1 × 1` matrix `(1 + x)` over `𝔽₂[ℤ₃]`: the boundary map of the `3`-cycle
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L578–580). -/
def matA : Unit → Unit → (Z3 → F2) := fun _ _ => onePlusX

/-- The `2 × 2` matrix `[[1, x], [1, 1]]` over `𝔽₂[ℤ₃]`: the boundary map of the `6`-cycle with
`ℤ₃` acting by rotation by two steps (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L578–580,
Fig. 6). -/
def matB : Fin 2 → Fin 2 → (Z3 → F2) := ![![one, xElt], ![one, one]]

/-- The qubits `(Unit × Fin 2 × ℤ₃) ⊕ (Unit × Fin 2 × ℤ₃)` of the code. -/
abbrev Qubit : Type := (Unit × Fin 2 × Z3) ⊕ (Unit × Fin 2 × Z3)

/-- **The twisted toric code** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L578–580,
Fig. 6): the lifted product over `𝔽₂[ℤ₃]` of `(1 + x)` and `[[1, x], [1, 1]]`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/lifted_product> -/
def code : CSSCode Qubit := CSSCode.groupLiftedProduct matA matB

/-- The `X`-check matrix. -/
abbrev hX := lpHX (fun i₁ j₁ => leftRegMatrix (matA i₁ j₁))
  (fun i₂ j₂ => rightRegMatrix (matB i₂ j₂))

/-- The `Z`-check matrix. -/
abbrev hZ := lpHZ (fun i₁ j₁ => leftRegMatrix (matA i₁ j₁))
  (fun i₂ j₂ => rightRegMatrix (matB i₂ j₂))

theorem hX_mul_hZ_transpose : hX * hZᵀ = 0 :=
  lpHX_mul_lpHZ_transpose _ _ fun i₁ j₁ i₂ j₂ =>
    leftRegMatrix_mul_rightRegMatrix (matA i₁ j₁) (matB i₂ j₂)

theorem code_eq : code = CSSCode.ofCheck hX hZ hX_mul_hZ_transpose := rfl

/-- The code has `12` physical qubits (Breuckmann–Eberhardt, Fig. 6). -/
theorem card_qubits : Fintype.card Qubit = 12 := by
  rw [card_liftedProduct]
  simp

theorem vecMul_hX_eq_zero_iff : ∀ a : Unit × Fin 2 × Z3 → F2, a ᵥ* hX = 0 ↔ a = 0 ∨ a = 1 := by
  decide +kernel

theorem vecMul_hZ_eq_zero_iff : ∀ a : Unit × Fin 2 × Z3 → F2, a ᵥ* hZ = 0 ↔ a = 0 ∨ a = 1 := by
  decide +kernel

/-- The twisted toric code encodes `2` logical qubits (Breuckmann–Eberhardt, Fig. 6). -/
theorem numLogical : code.toStabCode.numLogical = 2 := by
  have h := CSSCode.numLogical_ofCheck_add hX hZ hX_mul_hZ_transpose
  rw [SurfaceCode.rank_eq_card_sub_one _ vecMul_hX_eq_zero_iff,
    SurfaceCode.rank_eq_card_sub_one _ vecMul_hZ_eq_zero_iff, card_qubits] at h
  rw [code_eq]
  have h6 : Fintype.card (Unit × Fin 2 × Z3) = 6 := by simp
  omega

/-- A weight-`3` `X`-logical operator. -/
def logicalX : Qubit → F2 :=
  finsetIndicator {.inr ((), 1, 1), .inr ((), 1, gen), .inr ((), 1, gen * gen)}

/-- A weight-`3` `Z`-logical operator, anticommuting with `logicalX`. -/
def logicalZ : Qubit → F2 :=
  finsetIndicator {.inl ((), 1, gen * gen), .inr ((), 0, gen * gen), .inr ((), 1, 1)}

theorem hZ_mulVec_logicalX : hZ *ᵥ logicalX = 0 := by decide +kernel

theorem hX_mulVec_logicalZ : hX *ᵥ logicalZ = 0 := by decide +kernel

theorem logicalX_dotProduct_logicalZ : logicalX ⬝ᵥ logicalZ = 1 := by decide +kernel

/-- The single-error condition on the columns of a binary check matrix, entrywise: every
column is nonzero and any two columns differ. -/
private theorem three_le_minDist_ofCheck_of_cols {κ ι : Type*} [Fintype ι]
    (H : Matrix κ ι F2) (h0 : ∀ j, ∃ i, H i j ≠ 0)
    (h1 : ∀ p : ι × ι, p.1 = p.2 ∨ ∃ i, H i p.1 ≠ H i p.2) :
    (3 : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (ι → F2)) := by
  rw [LinearCode.three_le_minDist_ofCheck_iff]
  refine ⟨fun j hj => ?_, fun j j' hne a ha => ?_⟩
  · obtain ⟨i, hi⟩ := h0 j
    exact hi (congrFun hj i)
  · rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · obtain ⟨i, hi⟩ := h0 j
      exact hi (by simpa using congrFun ha i)
    · obtain ⟨i, hi⟩ := (h1 (j, j')).resolve_left hne
      exact hi (by simpa using congrFun ha i)

theorem three_le_minDist_ker_hZ :
    (3 : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck hZ : Set (Qubit → F2)) :=
  three_le_minDist_ofCheck_of_cols _ (by decide +kernel) (by decide +kernel)

theorem three_le_minDist_ker_hX :
    (3 : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck hX : Set (Qubit → F2)) :=
  three_le_minDist_ofCheck_of_cols _ (by decide +kernel) (by decide +kernel)

/-- The `X`-distance of the twisted toric code is `3` (Breuckmann–Eberhardt, Fig. 6). -/
theorem xDistance : code.xDistance = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := CSSCode.xDistance_le_of_anticomm hX_mul_hZ_transpose hZ_mulVec_logicalX
      hX_mulVec_logicalZ logicalX_dotProduct_logicalZ
    have hwt : hammingNorm logicalX = 3 := by decide +kernel
    rw [hwt] at hle
    exact hle
  · refine le_trans ?_ code.minDist_dual_le_xDistance
    rw [code_eq, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator]
    exact three_le_minDist_ker_hZ

/-- The `Z`-distance of the twisted toric code is `3` (Breuckmann–Eberhardt, Fig. 6). -/
theorem zDistance : code.zDistance = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := CSSCode.zDistance_le_of_anticomm hX_mul_hZ_transpose hZ_mulVec_logicalX
      hX_mulVec_logicalZ logicalX_dotProduct_logicalZ
    have hwt : hammingNorm logicalZ = 3 := by decide +kernel
    rw [hwt] at hle
    exact hle
  · refine le_trans ?_ code.minDist_dual_le_zDistance
    rw [code_eq, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator]
    exact three_le_minDist_ker_hX

/-- **The `[[12, 2, 3]]` twisted toric code** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L578–580, Fig. 6): its distance is `3`. -/
theorem distance : code.toStabCode.distance = 3 := by
  rw [CSSCode.distance_toStabCode, xDistance, zDistance, min_self]

/-! ### The hypergraph product of the `3`-cycle and the `6`-cycle -/

/-- The hypergraph product of the `3`-cycle and the `6`-cycle, the `3 × 6` toric code
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.5, L1062). -/
def hgpCycles : CSSCode ((Fin 3 × Fin 6) ⊕ (Fin 3 × Fin 6)) :=
  CSSCode.hgp (ringRepCheck 3 (by norm_num)) (ringRepCheck 6 (by norm_num))

theorem hgpCycles_card_qubits : Fintype.card ((Fin 3 × Fin 6) ⊕ (Fin 3 × Fin 6)) = 36 := by
  simp

theorem hgpCycles_numLogical : hgpCycles.toStabCode.numLogical = 2 := by
  rw [hgpCycles, CSSCode.numLogical_hgp, finrank_ofCheck_ringRepCheck,
    finrank_ofCheck_ringRepCheck, finrank_ofCheck_ringRepCheck_transpose,
    finrank_ofCheck_ringRepCheck_transpose]

/-- The hypergraph product of the `3`- and `6`-cycles is a `[[36, 2, 3]]` code. -/
theorem hgpCycles_distance : hgpCycles.toStabCode.distance = 3 := by
  have hlo := CSSCode.min_minDist_le_distance_hgp (ringRepCheck 3 (by norm_num))
    (ringRepCheck 6 (by norm_num))
  rw [ofCheck_ringRepCheck_transpose_eq, ofCheck_ringRepCheck_transpose_eq,
    minDist_ofCheck_ringRepCheck, minDist_ofCheck_ringRepCheck] at hlo
  have hne : LinearCode.ofCheck (ringRepCheck 6 (by norm_num)) ≠ ⊥ := by
    intro h
    have := finrank_ofCheck_ringRepCheck 6 (by norm_num)
    rw [h, finrank_bot] at this
    exact absurd this (by norm_num)
  have hup := CSSCode.zDistance_hgp_le_left (ringRepCheck 3 (by norm_num))
    (ringRepCheck 6 (by norm_num)) hne
  rw [minDist_ofCheck_ringRepCheck] at hup
  refine le_antisymm ?_ ?_
  · rw [CSSCode.distance_toStabCode]
    exact (min_le_right _ _).trans hup
  · refine le_trans ?_ hlo
    norm_num

/-- **The lifted product does not divide the number of logical qubits by `ℓ`**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.5, L1062, erratum E9). Over `ℓ = 3`, the
lifted product has a third of the qubits of the hypergraph product of the `3`- and `6`-cycles,
and the same number `2` of logical qubits and the same distance `3`.

**Local fix (E9):** the review claims that the number of logical qubits is also divided by `ℓ`
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem twistedToric_vs_hgpCycles :
    3 * Fintype.card Qubit = Fintype.card ((Fin 3 × Fin 6) ⊕ (Fin 3 × Fin 6)) ∧
      code.toStabCode.numLogical = hgpCycles.toStabCode.numLogical ∧
      code.toStabCode.distance = hgpCycles.toStabCode.distance := by
  rw [card_qubits, hgpCycles_card_qubits, numLogical, hgpCycles_numLogical, distance,
    hgpCycles_distance]
  exact ⟨rfl, rfl, rfl⟩

end TwistedToric
