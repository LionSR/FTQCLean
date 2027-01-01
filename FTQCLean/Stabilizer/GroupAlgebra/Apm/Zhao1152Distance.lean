/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.WeightFour

/-!
# The distance of the code `ApmZhao1152` is six

The code `ApmZhao1152.css` of `FTQCLean.Stabilizer.GroupAlgebra.PermLift` has `1152` qubits and at
least `580` logical qubits, and its distance was known to be at least four. This file shows that its
distance is exactly six.

* Lower bound: neither `ker H_X` nor `ker H_Z` has a word of weight four. The certificate of
  `FTQCLean.Stabilizer.GroupAlgebra.Apm.WeightFour` runs over two representatives of the
  coordinates, since the `48` affine permutations that commute with all blocks map `0` or `1` to
  every coordinate.
* Upper bound: a `Z`-type logical operator of weight six, with an `X`-type logical operator of
  weight ten that anticommutes with it.

The maps `F` and `G` of this code are not those of the code with `P = 96` in Table A1 of
arXiv:2604.16209; that code is `ApmZhaoTableA1`.

## Main results

* `ApmZhao1152.six_le_distance`: the distance is at least six.
* `ApmZhao1152.distance_le_six`: the distance is at most six.
* `ApmZhao1152.distance_eq_six`: **the distance is six**.
-/

open AllApm Matrix

namespace ApmZhao1152

/-- The twelve block columns. -/
def blockColumns : List (ZMod 6 ⊕ ZMod 6) :=
  [.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]

theorem mem_blockColumns : ∀ q, q ∈ blockColumns := by decide

/-- The `48` affine permutations of `ZMod 96` that commute with every `F u` and `G u`. -/
def syms : List (AffinePerm 96) :=
  [AffinePerm.ofInv 1 1 0 (by decide), AffinePerm.ofInv 1 1 16 (by decide),
    AffinePerm.ofInv 1 1 32 (by decide), AffinePerm.ofInv 1 1 48 (by decide),
    AffinePerm.ofInv 1 1 64 (by decide), AffinePerm.ofInv 1 1 80 (by decide),
    AffinePerm.ofInv 13 37 2 (by decide), AffinePerm.ofInv 13 37 18 (by decide),
    AffinePerm.ofInv 13 37 34 (by decide), AffinePerm.ofInv 13 37 50 (by decide),
    AffinePerm.ofInv 13 37 66 (by decide), AffinePerm.ofInv 13 37 82 (by decide),
    AffinePerm.ofInv 25 73 4 (by decide), AffinePerm.ofInv 25 73 20 (by decide),
    AffinePerm.ofInv 25 73 36 (by decide), AffinePerm.ofInv 25 73 52 (by decide),
    AffinePerm.ofInv 25 73 68 (by decide), AffinePerm.ofInv 25 73 84 (by decide),
    AffinePerm.ofInv 37 13 6 (by decide), AffinePerm.ofInv 37 13 22 (by decide),
    AffinePerm.ofInv 37 13 38 (by decide), AffinePerm.ofInv 37 13 54 (by decide),
    AffinePerm.ofInv 37 13 70 (by decide), AffinePerm.ofInv 37 13 86 (by decide),
    AffinePerm.ofInv 49 49 8 (by decide), AffinePerm.ofInv 49 49 24 (by decide),
    AffinePerm.ofInv 49 49 40 (by decide), AffinePerm.ofInv 49 49 56 (by decide),
    AffinePerm.ofInv 49 49 72 (by decide), AffinePerm.ofInv 49 49 88 (by decide),
    AffinePerm.ofInv 61 85 10 (by decide), AffinePerm.ofInv 61 85 26 (by decide),
    AffinePerm.ofInv 61 85 42 (by decide), AffinePerm.ofInv 61 85 58 (by decide),
    AffinePerm.ofInv 61 85 74 (by decide), AffinePerm.ofInv 61 85 90 (by decide),
    AffinePerm.ofInv 73 25 12 (by decide), AffinePerm.ofInv 73 25 28 (by decide),
    AffinePerm.ofInv 73 25 44 (by decide), AffinePerm.ofInv 73 25 60 (by decide),
    AffinePerm.ofInv 73 25 76 (by decide), AffinePerm.ofInv 73 25 92 (by decide),
    AffinePerm.ofInv 85 61 14 (by decide), AffinePerm.ofInv 85 61 30 (by decide),
    AffinePerm.ofInv 85 61 46 (by decide), AffinePerm.ofInv 85 61 62 (by decide),
    AffinePerm.ofInv 85 61 78 (by decide), AffinePerm.ofInv 85 61 94 (by decide)]

theorem syms_commute_HX : ∀ h ∈ syms, ∀ i q,
    ((h.a : ZMod 96) - 1) * (kasaiApmBlockHX 3 F G i q).b =
      (((kasaiApmBlockHX 3 F G i q).a : ZMod 96) - 1) * h.b := by
  decide +kernel

theorem syms_commute_HZ : ∀ h ∈ syms, ∀ i q,
    ((h.a : ZMod 96) - 1) * (kasaiApmBlockHZ 3 F G i q).b =
      (((kasaiApmBlockHZ 3 F G i q).a : ZMod 96) - 1) * h.b := by
  decide +kernel

/-- The symmetries map `0` or `1` to every coordinate. -/
theorem syms_cover : ∀ y : ZMod 96, ∃ h ∈ syms, ∃ r ∈ [(0 : ZMod 96), 1], h.eval r = y := by
  decide +kernel

theorem certAll_HX : certAll (kasaiApmBlockHX 3 F G) blockColumns [0, 1] = true := by
  decide +kernel

theorem certAll_HZ : certAll (kasaiApmBlockHZ 3 F G) blockColumns [0, 1] = true := by
  decide +kernel

/-- The classical distance of `ker H_Z` is at least six. -/
theorem six_le_minDist_dual_C_Z :
    (6 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_Z.dual : Set ((ZMod 6 ⊕ ZMod 6) × ZMod 96 → F2)) := by
  have h4 := four_le_minDist_dual_C_Z
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator] at h4 ⊢
  exact six_le_minDist_ofCheck (kasaiApmBlockHZ 3 F G) h4 blockColumns mem_blockColumns syms
    syms_commute_HZ [0, 1] syms_cover certAll_HZ

/-- The classical distance of `ker H_X` is at least six. -/
theorem six_le_minDist_dual_C_X :
    (6 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_X.dual : Set ((ZMod 6 ⊕ ZMod 6) × ZMod 96 → F2)) := by
  have h4 := four_le_minDist_dual_C_X
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator] at h4 ⊢
  exact six_le_minDist_ofCheck (kasaiApmBlockHX 3 F G) h4 blockColumns mem_blockColumns syms
    syms_commute_HX [0, 1] syms_cover certAll_HX

/-- **The distance of `ApmZhao1152` is at least six.** -/
theorem six_le_distance : (6 : ℕ∞) ≤ css.toStabCode.distance :=
  (le_min six_le_minDist_dual_C_Z six_le_minDist_dual_C_X).trans css.min_minDist_le_distance

/-- The support of a `Z`-type logical operator of weight six. -/
def logicalZ : List ((ZMod 6 ⊕ ZMod 6) × ZMod 96) :=
  [(.inl 1, 0), (.inl 2, 18), (.inl 4, 16), (.inl 4, 36), (.inl 5, 34), (.inr 1, 11)]

/-- The support of an `X`-type logical operator of weight ten that anticommutes with
`logicalZ`. -/
def logicalX : List ((ZMod 6 ⊕ ZMod 6) × ZMod 96) :=
  [(.inl 0, 34), (.inl 3, 73), (.inl 4, 36), (.inl 5, 16), (.inr 0, 74), (.inr 1, 92), (.inr 2, 90),
    (.inr 3, 38), (.inr 4, 45), (.inr 5, 5)]

theorem kasaiApmHX_mulVec_logicalZ : kasaiApmHX 3 F G *ᵥ listInd logicalZ = 0 :=
  mulVec_listInd_eq_zero (kasaiApmBlockHX 3 F G) [0, 1, 2] (by decide) (by decide)
    (by decide +kernel)

theorem kasaiApmHZ_mulVec_logicalX : kasaiApmHZ 3 F G *ᵥ listInd logicalX = 0 :=
  mulVec_listInd_eq_zero (kasaiApmBlockHZ 3 F G) [0, 1, 2] (by decide) (by decide)
    (by decide +kernel)

theorem logicalX_dotProduct_logicalZ : listInd logicalX ⬝ᵥ listInd logicalZ = 1 := by
  rw [listInd_dotProduct (by decide)]
  decide +kernel

/-- **The distance of `ApmZhao1152` is at most six**: `logicalZ` is a logical operator. -/
theorem distance_le_six : css.toStabCode.distance ≤ 6 := by
  have h := CSSCode.zDistance_le_of_anticomm hx_mul_hz_transpose kasaiApmHZ_mulVec_logicalX
    kasaiApmHX_mulVec_logicalZ logicalX_dotProduct_logicalZ
  rw [hammingNorm_listInd (by decide)] at h
  rw [CSSCode.distance_toStabCode]
  exact (min_le_right _ _).trans h

/-- **The distance of `ApmZhao1152` is six.** -/
theorem distance_eq_six : css.toStabCode.distance = 6 :=
  le_antisymm distance_le_six six_le_distance

end ApmZhao1152
