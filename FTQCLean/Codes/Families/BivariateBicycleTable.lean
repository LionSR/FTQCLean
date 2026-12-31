/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.Checker
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.BivariateBicycle108
import FTQCLean.Stabilizer.BivariateBicycle72
import FTQCLean.Stabilizer.BivariateBicycle90

/-!
# The bivariate bicycle codes of the table of Bravyi et al.

The general theory of bivariate bicycle codes is in `FTQCLean.Stabilizer.BivariateBicycle`:
the code `CSSCode.bivariateBicycle ℓ m A B` on `2 ℓ m` qubits, `k = 2 dim (ker A ∩ ker B)`
(`CSSCode.numLogical_bivariateBicycle`, Lemma 1 of the source) and `d_X = d_Z`
(`CSSCode.xDistance_eq_zDistance_bivariateBicycle`), with the `[[144, 12, 12]]` gross code
`GrossCode`. This file adds the other codes of the table of the source with weight-6 checks:

| code | `ℓ`, `m` | `A` | `B` |
|---|---|---|---|
| `[[72, 12, 6]]` | `6, 6` | `x³ + y + y²` | `y³ + x + x²` |
| `[[90, 8, 10]]` | `15, 3` | `x⁹ + y + y²` | `1 + x² + x⁷` |
| `[[108, 8, 10]]` | `9, 6` | `x³ + y + y²` | `y³ + x + x²` |
| `[[288, 12, 18]]` | `12, 12` | `x³ + y² + y⁷` | `y³ + x + x²` |

For each, `n` and `k` are proved exactly (`k` from `dim (ker A ∩ ker B)`, certified by a kernel
basis and a right inverse of the complementary rows), and `d ≤ d_table` by an explicit logical
operator of weight `d_table` with an anticommuting partner
(`BivariateBicycleTable.distance_le_of_masks`).

**Scope restriction (distance):** the source determines the distances `6, 10, 10, 18` by
integer programming; only the upper bounds are proved here, the lower bounds are not.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915, Table 3 and Lemma 1. Error Correction Zoo:
<https://errorcorrectionzoo.org/c/qcga>.

## Main statements

* `BivariateBicycleTable.distance_le_of_masks`: an upper bound on the distance of a weight-6
  bivariate bicycle code from bit masks of a logical operator and of an anticommuting partner.
* `BB72.numLogical`, `BB72.distance_le`, `BB90.numLogical`, `BB90.distance_le`,
  `BB108.numLogical`, `BB108.distance_le`, `BB288.numLogical`, `BB288.distance_le`, all in the
  namespace `BivariateBicycleTable`. For the first three codes the polynomials, the code, its
  length and `dim (ker A ∩ ker B)` are those of the namespaces `BB72`, `BB90` and `BB108` at the
  root (`FTQCLean.Stabilizer.BivariateBicycle72` and its siblings).
-/

open Finset Matrix Module FTQCLean.Cert

namespace BivariateBicycleTable

/-- The vector on `ZMod ℓ × ZMod m` whose entry at `g` is the bit of `M` at the row-major index
of `g`. -/
def gridVec (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (M : ℕ) : ZMod ℓ × ZMod m → F2 :=
  fun g => bitAt M (gridEquiv ℓ m g).val

theorem hammingNorm_gridVec (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (M : ℕ) :
    hammingNorm (gridVec ℓ m M) = popcountNat (ℓ * m) M := by
  rw [popcountNat_eq_hammingNorm, ← hammingNorm_comp_equiv (gridEquiv ℓ m)]
  rfl

theorem gridVec_dotProduct (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (M N : ℕ) :
    gridVec ℓ m M ⬝ᵥ gridVec ℓ m N = if dotNat (ℓ * m) M N then 1 else 0 := by
  rw [dotNat_eq_dotProduct, dotProduct, dotProduct]
  exact Fintype.sum_equiv (gridEquiv ℓ m) _ _ fun _ => rfl

private theorem hammingNorm_sum_elim' {α β : Type*} [Fintype α] [Fintype β] (f : α → F2)
    (g : β → F2) : hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **An upper bound on the distance of a weight-6 bivariate bicycle code from bit masks**
(Bravyi et al., arXiv:2308.07915, Table 3; Error Correction Zoo:
<https://errorcorrectionzoo.org/c/qcga>): an `X`-type operator with masks `xL`, `xR` on the two
blocks that commutes with the `Z`-checks, together with a `Z`-type operator with masks `zL`, `zR`
that commutes with the `X`-checks and anticommutes with it, bounds the distance by the weight of
the `X`-type operator. All hypotheses are decidable. -/
theorem distance_le_of_masks {ℓ m : ℕ} [NeZero ℓ] [NeZero m]
    {a₀ a₁ a₂ b₀ b₁ b₂ : ZMod ℓ × ZMod m}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂) (xL xR zL zR w : ℕ)
    (hx : ∀ g, gridVec ℓ m xL (g + b₀) + gridVec ℓ m xL (g + b₁) + gridVec ℓ m xL (g + b₂) +
      (gridVec ℓ m xR (g + a₀) + gridVec ℓ m xR (g + a₁) + gridVec ℓ m xR (g + a₂)) = 0)
    (hz : ∀ g, gridVec ℓ m zL (g - a₀) + gridVec ℓ m zL (g - a₁) + gridVec ℓ m zL (g - a₂) +
      (gridVec ℓ m zR (g - b₀) + gridVec ℓ m zR (g - b₁) + gridVec ℓ m zR (g - b₂)) = 0)
    (hdot : xor (dotNat (ℓ * m) xL zL) (dotNat (ℓ * m) xR zR) = true)
    (hw : popcountNat (ℓ * m) xL + popcountNat (ℓ * m) xR = w) :
    (CSSCode.bivariateBicycle ℓ m {a₀, a₁, a₂} {b₀, b₁, b₂}).toStabCode.distance ≤ w := by
  set x := Sum.elim (gridVec ℓ m xL) (gridVec ℓ m xR)
  set z := Sum.elim (gridVec ℓ m zL) (gridVec ℓ m zR)
  have hxk : bbHZ ℓ m {a₀, a₁, a₂} {b₀, b₁, b₂} *ᵥ x = 0 := by
    funext g
    have h1 : (bbHZ ℓ m {a₀, a₁, a₂} {b₀, b₁, b₂} *ᵥ x) g =
        ((circMatrix (bbPoly ℓ m {b₀, b₁, b₂}))ᵀ *ᵥ gridVec ℓ m xL) g +
        ((circMatrix (bbPoly ℓ m {a₀, a₁, a₂}))ᵀ *ᵥ gridVec ℓ m xR) g := by
      simp [x, bbHZ, circTwoBlockHZ, twoBlockMatrixHZ, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    rw [h1, bbPoly, bbPoly, circMatrix_triple_transpose_mulVec_apply hb01 hb02 hb12,
      circMatrix_triple_transpose_mulVec_apply ha01 ha02 ha12]
    exact hx g
  have hzk : bbHX ℓ m {a₀, a₁, a₂} {b₀, b₁, b₂} *ᵥ z = 0 := by
    funext g
    have h1 : (bbHX ℓ m {a₀, a₁, a₂} {b₀, b₁, b₂} *ᵥ z) g =
        (circMatrix (bbPoly ℓ m {a₀, a₁, a₂}) *ᵥ gridVec ℓ m zL) g +
        (circMatrix (bbPoly ℓ m {b₀, b₁, b₂}) *ᵥ gridVec ℓ m zR) g := by
      simp [z, bbHX, circTwoBlockHX, twoBlockMatrixHX, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    rw [h1, bbPoly, bbPoly, circMatrix_triple_mulVec_apply ha01 ha02 ha12,
      circMatrix_triple_mulVec_apply hb01 hb02 hb12]
    exact hz g
  have hdot' : x ⬝ᵥ z = 1 := by
    have hsplit : x ⬝ᵥ z = gridVec ℓ m xL ⬝ᵥ gridVec ℓ m zL + gridVec ℓ m xR ⬝ᵥ gridVec ℓ m zR := by
      simp only [x, z, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hsplit, gridVec_dotProduct, gridVec_dotProduct]
    revert hdot
    cases dotNat (ℓ * m) xL zL <;> cases dotNat (ℓ * m) xR zR <;> decide
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose ℓ m _ _) hxk hzk hdot'
  have hwt : hammingNorm x = w := by
    rw [hammingNorm_sum_elim', hammingNorm_gridVec, hammingNorm_gridVec, hw]
  rw [hwt] at hle
  rw [CSSCode.distance_bivariateBicycle]
  exact hle

end BivariateBicycleTable

namespace BivariateBicycleTable.BB72

/-- The code encodes exactly `12` logical qubits (Bravyi et al., arXiv:2308.07915, Table 3). -/
theorem numLogical : _root_.BB72.css.toStabCode.numLogical = 12 := by
  rw [_root_.BB72.css, CSSCode.numLogical_bivariateBicycle, _root_.BB72.finrank_ker_inf]

/-- The `X`-distance and `Z`-distance are equal. -/
theorem xDistance_eq_zDistance : _root_.BB72.css.xDistance = _root_.BB72.css.zDistance :=
  CSSCode.xDistance_eq_zDistance_bivariateBicycle 6 6 _root_.BB72.A _root_.BB72.B

/-- The distance is at most `6`, witnessed by a logical operator of weight `6` (Bravyi et al.,
arXiv:2308.07915, Table 3, where `d = 6`).

**Scope restriction (distance):** only the upper bound `d ≤ 6` is proved. -/
theorem distance_le : _root_.BB72.css.toStabCode.distance ≤ 6 :=
  BivariateBicycleTable.distance_le_of_masks (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) 0x10004001 0x4001010
    0x440027 0x0 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end BivariateBicycleTable.BB72

namespace BivariateBicycleTable.BB90

/-- The code encodes exactly `8` logical qubits (Bravyi et al., arXiv:2308.07915, Table 3). -/
theorem numLogical : _root_.BB90.css.toStabCode.numLogical = 8 := by
  rw [_root_.BB90.css, CSSCode.numLogical_bivariateBicycle, _root_.BB90.finrank_ker_inf]

/-- The `X`-distance and `Z`-distance are equal. -/
theorem xDistance_eq_zDistance : _root_.BB90.css.xDistance = _root_.BB90.css.zDistance :=
  CSSCode.xDistance_eq_zDistance_bivariateBicycle 15 3 _root_.BB90.A _root_.BB90.B

/-- The distance is at most `10`, witnessed by a logical operator of weight `10` (Bravyi et al.,
arXiv:2308.07915, Table 3, where `d = 10`).

**Scope restriction (distance):** only the upper bound `d ≤ 10` is proved. -/
theorem distance_le : _root_.BB90.css.toStabCode.distance ≤ 10 :=
  BivariateBicycleTable.distance_le_of_masks (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) 0x80208001210 0x4000000418
    0x28140a05028 0x0 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end BivariateBicycleTable.BB90

namespace BivariateBicycleTable.BB108

/-- The code encodes exactly `8` logical qubits (Bravyi et al., arXiv:2308.07915, Table 3). -/
theorem numLogical : _root_.BB108.css.toStabCode.numLogical = 8 := by
  rw [_root_.BB108.css, CSSCode.numLogical_bivariateBicycle, _root_.BB108.finrank_ker_inf]

/-- The `X`-distance and `Z`-distance are equal. -/
theorem xDistance_eq_zDistance : _root_.BB108.css.xDistance = _root_.BB108.css.zDistance :=
  CSSCode.xDistance_eq_zDistance_bivariateBicycle 9 6 _root_.BB108.A _root_.BB108.B

/-- The distance is at most `10`, witnessed by a logical operator of weight `10` (Bravyi et al.,
arXiv:2308.07915, Table 3, where `d = 10`).

**Scope restriction (distance):** only the upper bound `d ≤ 10` is proved. -/
theorem distance_le : _root_.BB108.css.toStabCode.distance ≤ 10 :=
  BivariateBicycleTable.distance_le_of_masks (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) 0x2000004020400 0x204021000101
    0x6c001b0006c0 0x0 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end BivariateBicycleTable.BB108

namespace BivariateBicycleTable.BB288

/-- Support of `A = x³ + y² + y⁷` in `ZMod 12 × ZMod 12`. -/
def A : Finset (ZMod 12 × ZMod 12) :=
  {(3, 0), (0, 2), (0, 7)}

/-- Support of `B = y³ + x + x²` in `ZMod 12 × ZMod 12`. -/
def B : Finset (ZMod 12 × ZMod 12) :=
  {(0, 3), (1, 0), (2, 0)}

/-- The `[[288, 12, 18]]` bivariate bicycle code of Bravyi et al. (arXiv:2308.07915, Table 3),
`ℓ = 12`, `m = 12`, `A = x³ + y² + y⁷`, `B = y³ + x + x²`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/bb288> -/
def css : CSSCode ((ZMod 12 × ZMod 12) ⊕ (ZMod 12 × ZMod 12)) :=
  CSSCode.bivariateBicycle 12 12 A B

/-- The code has `288` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 12 × ZMod 12) ⊕ (ZMod 12 × ZMod 12)) = 288 := by
  simp

private def kMask : Fin 6 → ℕ :=
  ![0x6db6db0006db6db0006db6db0006db6db, 0xb6db6d000b6db6d000b6db6d000b6db6d,
    0x1453cf9e779e8a24511453cf9e779e8a2451, 0x28a145514f3c79ee7928a145514f3c79ee79,
    0x4511453cf9e779e8a24511453cf9e779e8a2, 0x8a228a79e3cff3c1458a228a79e3cff3c145]

private def piv : Fin 6 → Fin 144 :=
  ![130, 131, 140, 141, 142, 143]

private def selList : List (Fin 144 ⊕ Fin 144) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
   Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
   Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19, Sum.inl 20, Sum.inl 21, Sum.inl 22, Sum.inl 23,
   Sum.inl 24, Sum.inl 25, Sum.inl 26, Sum.inl 27, Sum.inl 28, Sum.inl 29, Sum.inl 30, Sum.inl 31,
   Sum.inl 32, Sum.inl 33, Sum.inl 34, Sum.inl 35, Sum.inl 36, Sum.inl 37, Sum.inl 38, Sum.inl 39,
   Sum.inl 40, Sum.inl 41, Sum.inl 42, Sum.inl 43, Sum.inl 44, Sum.inl 45, Sum.inl 46, Sum.inl 47,
   Sum.inl 48, Sum.inl 49, Sum.inl 50, Sum.inl 51, Sum.inl 52, Sum.inl 53, Sum.inl 54, Sum.inl 55,
   Sum.inl 56, Sum.inl 57, Sum.inl 58, Sum.inl 59, Sum.inl 60, Sum.inl 61, Sum.inl 62, Sum.inl 63,
   Sum.inl 64, Sum.inl 65, Sum.inl 66, Sum.inl 67, Sum.inl 68, Sum.inl 69, Sum.inl 70, Sum.inl 71,
   Sum.inl 72, Sum.inl 73, Sum.inl 74, Sum.inl 75, Sum.inl 76, Sum.inl 77, Sum.inl 78, Sum.inl 79,
   Sum.inl 80, Sum.inl 81, Sum.inl 82, Sum.inl 83, Sum.inl 84, Sum.inl 85, Sum.inl 86, Sum.inl 87,
   Sum.inl 88, Sum.inl 89, Sum.inl 90, Sum.inl 91, Sum.inl 92, Sum.inl 93, Sum.inl 94, Sum.inl 95,
   Sum.inl 96, Sum.inl 97, Sum.inl 98, Sum.inl 99, Sum.inl 100, Sum.inl 101, Sum.inl 102,
   Sum.inl 103, Sum.inl 104, Sum.inl 105, Sum.inl 106, Sum.inl 107, Sum.inl 108, Sum.inl 109,
   Sum.inl 110, Sum.inl 111, Sum.inl 120, Sum.inl 121, Sum.inl 122, Sum.inl 123, Sum.inl 132,
   Sum.inl 133, Sum.inl 134, Sum.inl 135, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4,
   Sum.inr 5, Sum.inr 6, Sum.inr 7, Sum.inr 12, Sum.inr 13, Sum.inr 14, Sum.inr 15, Sum.inr 16,
   Sum.inr 17, Sum.inr 24, Sum.inr 25, Sum.inr 26, Sum.inr 27]

private def sel : Fin 138 → Fin 144 ⊕ Fin 144 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 138 := rfl
    omega⟩

private def rMaskArr : List ℕ :=
  [0x2ab11ffa9f360c408a9a0300206d91f2942, 0x18338f009f30000005650000009d8438000,
   0x30670f0060c000000fcf000000595870000, 0x2b291f5a60c204408fcf010020f40830942,
   0x2ab9900afff000408aaa0000203b2499942, 0x42095fa20460c408fef0300202aa5ea942,
   0x25f920a5fffbf7dfb555575545b8d5d04a1, 0x44ffa9f39f3bf7a9aa9aa8a9a79a7942,
   0x88ff560c60c20403003001056b56b4a1, 0x1c131af0bf760c000a8a030000b721d2000,
   0x159e2fa09f3bf7000a9a575000e18da0000, 0x2b2d50aafffbf7408555a8a0206e7197942,
   0x337c900a000000408fff0000200fecc9942, 0x1a129faa60c408408fcf020020aebd6b942,
   0x32939ffa9f360c408a9a0300203f35da942, 0x28768f009f300000056500000038cc68000,
   0x1b0a1f5a9f3204408a9a010020372000942, 0x1188050fff204000555010000999c29000,
   0x1e3315aadfbbf74085455750204b3573942, 0x176890aa000bf7408000a8a0207bfdcb942,
   0x28768f009f300000056500000038c868000, 0x1b0a1f5a9f3204408a9a010020372800942,
   0x2ca08a00408000000fdf000000740408000, 0x3f1e1f0a9f30004085650000204338e1942,
   0x235f905afff204408aaa010020ccc458942, 0x264795fa20460c408fef0300209fcd9a942,
   0x2c668050000204000000010000f6e4c9000, 0x3e921aaa408408408fdf02002024a963942,
   0x1dcd8ff09f360c000565030000e27d3b000, 0x3b8a100afff000408aaa0000206990a1942,
   0x264795fa20460c408fef0300208fcd9a942, 0x2c668050000204000000010000d6e4c9000,
   0x3e921aaa408408408fdf02002064a963942, 0x1dcd8ff09f360c000565030000627d3b000,
   0xa2110aafff408408aaa020020333953942, 0x12f490fafff60c408555030020666daa942,
   0x16eb3f0c60cfffd5afcf555a3e87ecb3183, 0x6c9ca0cbf7fff2a5575aaa43d4f249c183,
   0x3a9f2afcbf79f3d5aa8a56583a699511183, 0x387efaf640860c6ad020fcf0155aa10c8c1,
   0x3b0bea5cbf7204d5a575fef02a3cc01f183, 0x16ef70f6fff60c6ad555fcf0341d95148c1,
   0x6c145f9dfb9f30a1545a9a52d1991f7522, 0x268c300c000fffd5a000555a3adeb4c3183,
   0x2de0d556dfbdfb6adabaaba415bb2cac8c1, 0x1026baf64089f395202056580a52b1888c1,
   0x3c5e6f0c60c0002a5fcffff0157004e6183, 0x1ef2caf94089f30a1020a9a52f8415cf522,
   0x4218a60bf7952000a8aa1e000e584d9000, 0x25fb0f909f30a1000a9a42d00044c192000,
   0x2db80ac0bf7d5a000a8a83a000ed9903000, 0x212d0a904080a10000200250000809f2000,
   0x9ac0a90bf7f5e00057503a0009981e2000, 0x13491acabf72a5408a8a0140209e7912942,
   0xd8d80900000a1000fff52d0007c09fa000, 0x36b2159a204f5e408010a2a020dab103942,
   0xd8d80900000a1000fff4250007c0dfa000, 0x36b2159a204f5e40801083a020dab903942,
   0x20358ac0bf72a50005750150009195db000, 0x179f1f3a60c4a940803050f020d2b491942,
   0x6006ad000000f4b000000dc1000000, 0xc00d5a000000e97000000b83000000,
   0x31ab09a0f5e40800082a0200004889f2000, 0x34b306006ad000000fea000000afa030000,
   0x3e9216aa95240840800a020020cc9963942, 0x2c6686506ad204000fcb0100000af4c9000,
   0x3e9216aa952408408048020020dc9963942, 0x2c6686506ad204000f4f0100002af4c9000,
   0x3e9216aa9524084081400200209c9963942, 0x2c6686506ad204000d5f010000aaf4c9000,
   0xf39160a952000408560000020c63091942, 0x18d58350b56204000fa50100004354f9000,
   0x1596a054fffdfb204aaa545010b738cb081, 0x373e4a58408dfb408fdfaba020d95045102,
   0x3f2f305e000dfb4080005450208c1c529c3, 0x331edfa260cbf7408030a8a020f3f5af840,
   0x1ad610fbfff60c1e355503052534c982d62, 0x331a9058fff204fdeaaa010a2a698c08102,
   0x1ade9f0e9f30003a5565000435627ce99c3, 0x2f098aa8408408f5a02002082adeadda102,
   0xf40b0ae000bf72adfff57503583f1499c3, 0x424da02bf7fff942575aaa00ab0dc4d840,
   0x25f1af549f3dfb285565545014ee60bb081, 0x1c175502204fff102010aaa0082d5875840,
   0x4d60510dfb000000aba0000004cc840000, 0x24140070000204000fff0100007418a1000,
   0x1fdc1a4a4080004080200000207be840942, 0x250c8020fff408000aaa020000ed8488000,
   0x1ef0fe09f33e700056553500030dd33000, 0x3264108affffde408aaaa2a020967943942,
   0x299980e00003a500000043500008155b000, 0x296e0fd060cd5e00003083a000a15143000,
   0x5390ae04082ad000fdf0350007c1153000, 0x167010daffff4e40855503a020e269a2942,
   0x36459aea40868d40802003402073fd9a942, 0xc628f709f3306000a9a0180004cd4c9000,
   0x34b30b00bf7000000575000000159030000, 0xf391d0a60c000408030000020801091942,
   0x297e84f000060c000000030000f7ed0b000, 0x34b30d00dfb000000aba000000e98030000,
   0xf39110aa14000408faf000020782091942, 0x18d58d50dda204000a3a0100003f64f9000,
   0x31ab0ba0e5e4080001700200001c89f2000, 0x51802a04ad408000d5f0200005d19c2000,
   0x3b8a1b0a0a9000408fda0000202fb0a1942, 0x17ec925a94220440800a0100203b7468942,
   0x18d58b50b76204000571010000e374f9000, 0x31ab07a0306408000fe7020000a4b9f2000,
   0x11beba5abf7dfb408575545020cb284a943, 0xed4700f0000009f3000fff565d6a447de1,
   0x2ab55000000ffffff000aaaaaaf7e855004, 0x183b00f5fff60c204555030010cb31534a9,
   0x2c7415f0dfb60c000545030000ee79a2010, 0x3eb730fafff9f3408555565020158590962,
   0x194c0a0000bf7000fffa8a00055550e040, 0x2e918a00bf7000000575000000473418080,
   0x3dcaafa560cbf7dfb0305755452551e85a1, 0x306340fafff9f3bf7555a9aa8ac321d7b42,
   0x2b2190af00040860cfff020030a2bd5b9e3, 0x36aa8afa40860c4080200300208c054b142,
   0x2db80a50bf7204000a8a010000ed9820000, 0x212d0aa0408bf7000020575000080d90000,
   0x241400a0000bf7000fffa8a000741106000, 0x326410aafff408408aaa02002096750b942,
   0x299980a0000408000000020000081dca000, 0x4d60500dfb000000aba0000004cc840000,
   0x24140050000204000fff0100007418a1000, 0x3264105afff204408aaa010020967060942,
   0x4218a00bf7fff000a8a555000e58918000, 0x25fb0f509f3dfb000a9aaba00044ca11000, 0x0, 0x0,
   0x31ab00a00004080000000200005ab9f2000, 0x34b30500dfb000000aba000000e98030000,
   0xf39100afff000408aaa0000201a6091942, 0x18d58f5060c204000030010000fbe4f9000,
   0x31ab0fa09f34080005650200009599f2000, 0x34b30a00bf7000000575000000159030000,
   0xf391f0a60c000408030000020801091942, 0x18d58050000204000000010000ad54f9000, 0x0, 0x0, 0x0, 0x0]

private def rMask : Fin 144 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 144 := rfl
    omega⟩

/-- `ker A ∩ ker B` has dimension `6`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 12 12 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 12 12 B))) = 6 :=
  finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 12 12) (by omega : 138 + 6 = 144)
    (a₀ := (3, 0)) (a₁ := (0, 2)) (a₂ := (0, 7))
    (b₀ := (0, 3)) (b₁ := (1, 0)) (b₂ := (2, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The code encodes exactly `12` logical qubits (Bravyi et al., arXiv:2308.07915, Table 3). -/
theorem numLogical : css.toStabCode.numLogical = 12 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-- The `X`-distance and `Z`-distance are equal. -/
theorem xDistance_eq_zDistance : css.xDistance = css.zDistance :=
  CSSCode.xDistance_eq_zDistance_bivariateBicycle 12 12 A B

/-- The distance is at most `18`, witnessed by a logical operator of weight `18` (Bravyi et al.,
arXiv:2308.07915, Table 3, where `d = 18`).

**Scope restriction (distance):** only the upper bound `d ≤ 18` is proved. -/
theorem distance_le : css.toStabCode.distance ≤ 18 :=
  BivariateBicycleTable.distance_le_of_masks (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) 0x0 0x88000000f5a00000082a000000123000000
    0xb0010005ac08400009c014000c61a7a 0x1503f097 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end BivariateBicycleTable.BB288

