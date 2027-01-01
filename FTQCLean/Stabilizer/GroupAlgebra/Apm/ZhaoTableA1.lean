/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.WeightFour

/-!
# The code with `P = 96` of Zhao et al.

Table A1 of arXiv:2604.16209 lists a code `[[1152, 580, ≤ 12]]` of Kasai's construction with
`J = 3` active block rows, twelve block columns and `P = 96`, given by the affine maps
`f_i(x) = a_i x + b_i` and `g_i(x) = c_i x + d_i` of `ZMod 96`. This file defines it with
`CSSCode.kasaiApm`, whose block layout is that of eqs. (A1) and (A2) of the paper, and proves
that its distance is between six and twelve.

* Lower bound: neither `ker H_X` nor `ker H_Z` has a word of weight four. The certificate of
  `FTQCLean.Stabilizer.GroupAlgebra.Apm.WeightFour` runs over three representatives of the
  coordinates, since the `32` affine permutations that commute with all blocks map `0`, `1` or `2`
  to every coordinate.
* Upper bound: a `Z`-type logical operator of weight twelve, with an anticommuting `X`-type
  logical operator of weight twelve.

The paper reads the matrix of `x ↦ a x + b` either way; the other reading replaces every map by
its inverse, which gives the same code up to exchanging `X` and `Z` and relabeling the qubits.

Source: C. Zhao et al., arXiv:2604.16209, Appendix A, eqs. (A1), (A2) and Table A1.

## Main definitions

* `ApmZhaoTableA1.F`, `ApmZhaoTableA1.G`: the maps `f_i` and `g_i` of Table A1 for `P = 96`.
* `ApmZhaoTableA1.css`: the code.

## Main results

* `ApmZhaoTableA1.card_qubits`, `ApmZhaoTableA1.numLogical_ge`: `n = 1152` and `580 ≤ k`.
* `ApmZhaoTableA1.six_le_distance`: **the distance is at least six**.
* `ApmZhaoTableA1.distance_le_twelve`: **the distance is at most twelve**, as printed.
-/

open AllApm Matrix

namespace ApmZhaoTableA1

/-- The maps `f_i(x) = a_i x + b_i` of Table A1 for `P = 96`. -/
def F : ZMod 6 → AffinePerm 96 := fun u =>
  match u.val with
  | 0 => AffinePerm.ofInv 5 77 41 (by decide)
  | 1 => AffinePerm.ofInv 85 61 77 (by decide)
  | 2 => AffinePerm.ofInv 73 25 66 (by decide)
  | 3 => AffinePerm.ofInv 1 1 0 (by decide)
  | 4 => AffinePerm.ofInv 1 1 72 (by decide)
  | _ => AffinePerm.ofInv 37 13 9 (by decide)

/-- The maps `g_i(x) = c_i x + d_i` of Table A1 for `P = 96`. -/
def G : ZMod 6 → AffinePerm 96 := fun u =>
  match u.val with
  | 0 => AffinePerm.ofInv 61 85 15 (by decide)
  | 1 => AffinePerm.ofInv 1 1 24 (by decide)
  | 2 => AffinePerm.ofInv 89 41 62 (by decide)
  | 3 => AffinePerm.ofInv 25 73 22 (by decide)
  | 4 => AffinePerm.ofInv 85 61 93 (by decide)
  | _ => AffinePerm.ofInv 25 73 78 (by decide)

/-- The commutation conditions of Kasai's active orthogonality hold. -/
theorem activeOrth : KasaiApmActiveOrth 3 F G := by
  decide

/-- The pairs `(0, 3)` and `(1, 2)` of maps do not commute, as stated in Table A1. -/
theorem not_commute : ¬ Commute (F 0) (G 3) ∧ ¬ Commute (F 1) (G 2) := by
  rw [AffinePerm.commute_iff, AffinePerm.commute_iff]
  decide

theorem hx_mul_hz_transpose : kasaiApmHX 3 F G * (kasaiApmHZ 3 F G)ᵀ = 0 :=
  kasaiApmHX_mul_kasaiApmHZ_transpose F G activeOrth

/-- **The `[[1152, 580, ≤ 12]]` code of Table A1 of arXiv:2604.16209.** -/
def css : CSSCode ((ZMod 6 ⊕ ZMod 6) × ZMod 96) :=
  CSSCode.kasaiApm 3 F G activeOrth

theorem card_qubits : Fintype.card ((ZMod 6 ⊕ ZMod 6) × ZMod 96) = 1152 := by
  rw [card_kasaiApm]

/-- The code has at least `580` logical qubits. -/
theorem numLogical_ge : 580 ≤ css.toStabCode.numLogical := by
  have h := CSSCode.numLogical_kasaiApm_ge F G activeOrth
  change 2 * 6 * 96 + 2 * (3 - 1) ≤ css.toStabCode.numLogical + 2 * 3 * 96 at h
  omega

theorem four_le_minDist_dual_C_Z :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_Z.dual : Set ((ZMod 6 ⊕ ZMod 6) × ZMod 96 → F2)) := by
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator]
  exact four_le_minDist_ofCheck_allApm_of_gcd (by omega : 0 < 3)
    (kasaiApmBlockHZ 3 F G) (by decide)

theorem four_le_minDist_dual_C_X :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_X.dual : Set ((ZMod 6 ⊕ ZMod 6) × ZMod 96 → F2)) := by
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator]
  exact four_le_minDist_ofCheck_allApm_of_gcd (by omega : 0 < 3)
    (kasaiApmBlockHX 3 F G) (by decide)

/-- The twelve block columns. -/
def blockColumns : List (ZMod 6 ⊕ ZMod 6) :=
  [.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]

theorem mem_blockColumns : ∀ q, q ∈ blockColumns := by decide

/-- The `32` affine permutations of `ZMod 96` that commute with every `F u` and `G u`. -/
def syms : List (AffinePerm 96) :=
  [AffinePerm.ofInv 1 1 0 (by decide), AffinePerm.ofInv 1 1 24 (by decide),
    AffinePerm.ofInv 1 1 48 (by decide), AffinePerm.ofInv 1 1 72 (by decide),
    AffinePerm.ofInv 13 37 3 (by decide), AffinePerm.ofInv 13 37 27 (by decide),
    AffinePerm.ofInv 13 37 51 (by decide), AffinePerm.ofInv 13 37 75 (by decide),
    AffinePerm.ofInv 25 73 6 (by decide), AffinePerm.ofInv 25 73 30 (by decide),
    AffinePerm.ofInv 25 73 54 (by decide), AffinePerm.ofInv 25 73 78 (by decide),
    AffinePerm.ofInv 37 13 9 (by decide), AffinePerm.ofInv 37 13 33 (by decide),
    AffinePerm.ofInv 37 13 57 (by decide), AffinePerm.ofInv 37 13 81 (by decide),
    AffinePerm.ofInv 49 49 12 (by decide), AffinePerm.ofInv 49 49 36 (by decide),
    AffinePerm.ofInv 49 49 60 (by decide), AffinePerm.ofInv 49 49 84 (by decide),
    AffinePerm.ofInv 61 85 15 (by decide), AffinePerm.ofInv 61 85 39 (by decide),
    AffinePerm.ofInv 61 85 63 (by decide), AffinePerm.ofInv 61 85 87 (by decide),
    AffinePerm.ofInv 73 25 18 (by decide), AffinePerm.ofInv 73 25 42 (by decide),
    AffinePerm.ofInv 73 25 66 (by decide), AffinePerm.ofInv 73 25 90 (by decide),
    AffinePerm.ofInv 85 61 21 (by decide), AffinePerm.ofInv 85 61 45 (by decide),
    AffinePerm.ofInv 85 61 69 (by decide), AffinePerm.ofInv 85 61 93 (by decide)]

theorem syms_commute_HX : ∀ h ∈ syms, ∀ i q,
    ((h.a : ZMod 96) - 1) * (kasaiApmBlockHX 3 F G i q).b =
      (((kasaiApmBlockHX 3 F G i q).a : ZMod 96) - 1) * h.b := by
  decide +kernel

theorem syms_commute_HZ : ∀ h ∈ syms, ∀ i q,
    ((h.a : ZMod 96) - 1) * (kasaiApmBlockHZ 3 F G i q).b =
      (((kasaiApmBlockHZ 3 F G i q).a : ZMod 96) - 1) * h.b := by
  decide +kernel

/-- The symmetries map `0`, `1` or `2` to every coordinate. -/
theorem syms_cover : ∀ y : ZMod 96, ∃ h ∈ syms, ∃ r ∈ [(0 : ZMod 96), 1, 2], h.eval r = y := by
  decide +kernel

theorem certAll_HX : certAll (kasaiApmBlockHX 3 F G) blockColumns [0, 1, 2] = true := by
  decide +kernel

theorem certAll_HZ : certAll (kasaiApmBlockHZ 3 F G) blockColumns [0, 1, 2] = true := by
  decide +kernel

/-- The classical distance of `ker H_Z` is at least six. -/
theorem six_le_minDist_dual_C_Z :
    (6 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_Z.dual : Set ((ZMod 6 ⊕ ZMod 6) × ZMod 96 → F2)) := by
  have h4 := four_le_minDist_dual_C_Z
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator] at h4 ⊢
  exact six_le_minDist_ofCheck (kasaiApmBlockHZ 3 F G) h4 blockColumns mem_blockColumns syms
    syms_commute_HZ [0, 1, 2] syms_cover certAll_HZ

/-- The classical distance of `ker H_X` is at least six. -/
theorem six_le_minDist_dual_C_X :
    (6 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_X.dual : Set ((ZMod 6 ⊕ ZMod 6) × ZMod 96 → F2)) := by
  have h4 := four_le_minDist_dual_C_X
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator] at h4 ⊢
  exact six_le_minDist_ofCheck (kasaiApmBlockHX 3 F G) h4 blockColumns mem_blockColumns syms
    syms_commute_HX [0, 1, 2] syms_cover certAll_HX

/-- **The distance of the code of Table A1 is at least six.** -/
theorem six_le_distance : (6 : ℕ∞) ≤ css.toStabCode.distance :=
  (le_min six_le_minDist_dual_C_Z six_le_minDist_dual_C_X).trans css.min_minDist_le_distance

/-- The support of a `Z`-type logical operator of weight twelve. -/
def logicalZ : List ((ZMod 6 ⊕ ZMod 6) × ZMod 96) :=
  [(.inl 0, 0), (.inl 0, 27), (.inl 0, 83), (.inl 0, 93), (.inl 1, 32), (.inl 2, 5), (.inl 2, 20),
    (.inl 5, 12), (.inl 5, 51), (.inr 2, 48), (.inr 2, 66), (.inr 3, 48)]

/-- The support of an `X`-type logical operator of weight twelve that anticommutes with
`logicalZ`. -/
def logicalX : List ((ZMod 6 ⊕ ZMod 6) × ZMod 96) :=
  [(.inl 0, 0), (.inl 0, 59), (.inl 1, 9), (.inl 1, 19), (.inl 1, 57), (.inl 2, 90), (.inl 3, 27),
    (.inl 3, 75), (.inl 4, 0), (.inl 5, 93), (.inr 0, 92), (.inr 1, 16)]

theorem kasaiApmHX_mulVec_logicalZ : kasaiApmHX 3 F G *ᵥ listInd logicalZ = 0 :=
  mulVec_listInd_eq_zero (kasaiApmBlockHX 3 F G) [0, 1, 2] (by decide) (by decide)
    (by decide +kernel)

theorem kasaiApmHZ_mulVec_logicalX : kasaiApmHZ 3 F G *ᵥ listInd logicalX = 0 :=
  mulVec_listInd_eq_zero (kasaiApmBlockHZ 3 F G) [0, 1, 2] (by decide) (by decide)
    (by decide +kernel)

theorem logicalX_dotProduct_logicalZ : listInd logicalX ⬝ᵥ listInd logicalZ = 1 := by
  rw [listInd_dotProduct (by decide)]
  decide +kernel

/-- **The distance of the code of Table A1 is at most twelve**: `logicalZ` is a logical
operator. -/
theorem distance_le_twelve : css.toStabCode.distance ≤ 12 := by
  have h := CSSCode.zDistance_le_of_anticomm hx_mul_hz_transpose kasaiApmHZ_mulVec_logicalX
    kasaiApmHX_mulVec_logicalZ logicalX_dotProduct_logicalZ
  rw [hammingNorm_listInd (by decide)] at h
  rw [CSSCode.distance_toStabCode]
  exact (min_le_right _ _).trans h

end ApmZhaoTableA1
