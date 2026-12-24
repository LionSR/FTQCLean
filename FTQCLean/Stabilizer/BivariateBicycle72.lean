/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.SyndromeSearch
import FTQCLean.Stabilizer.TwoBlockShift

/-!
# The `[[72, 12, 6]]` bivariate bicycle code

The bivariate bicycle code with `ℓ = m = 6`, `A = x³ + y + y²` and `B = y³ + x + x²`
(Bravyi et al., Nature 2024, Table 1) is certified with all its parameters: `72` qubits, `12`
logical qubits, and distance `6`, with checks of weight `6`.

The lower bound on the distance is classical: every nonzero vector of the kernel of the
`Z`-check matrix has weight at least `6`. By translation the vector may be assumed to have a qubit
of the origin. These vectors are checked by the search
`SyndromeSearch.searchNZ`, which runs over the qubits in the order of the group elements and
cuts a branch when a check all of whose qubits are decided is flipped, or when more checks are
flipped than the remaining qubits can restore (each qubit is in three `Z`-checks).

## Main statements

* `BB72.numLogical`: the code encodes `12` logical qubits.
* `BB72.six_le_minDist_dual_C_Z`: the kernel of the `Z`-check matrix has distance at least `6`.
* `BB72.distance`: the code has distance `6`, which certifies `[[72, 12, 6]]`.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Finset Matrix

namespace BB72

/-- Support of `A = x³ + y + y²` in `ZMod 6 × ZMod 6`. -/
def A : Finset (ZMod 6 × ZMod 6) :=
  {(3, 0), (0, 1), (0, 2)}

/-- Support of `B = y³ + x + x²` in `ZMod 6 × ZMod 6`. -/
def B : Finset (ZMod 6 × ZMod 6) :=
  {(0, 3), (1, 0), (2, 0)}

/-- The `[[72, 12, 6]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 6 × ZMod 6) ⊕ (ZMod 6 × ZMod 6)) :=
  CSSCode.bivariateBicycle 6 6 A B

/-- The code has `72` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 6 × ZMod 6) ⊕ (ZMod 6 × ZMod 6)) = 72 := by
  simp

/-- Every `X`-check has weight `6`. -/
theorem checkWeight_X (g : ZMod 6 × ZMod 6) :
    hammingNorm ((bbHX 6 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check has weight `6`. -/
theorem checkWeight_Z (g : ZMod 6 × ZMod 6) :
    hammingNorm ((bbHZ 6 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-! ### The number of logical qubits -/

private def kMask : Fin 6 → ℕ :=
  ![0x1b6c06db, 0x2db40b6d, 0x14f9de891, 0x28553c7b9, 0x4453e77a2, 0x88a78ff05]

private def piv : Fin 6 → Fin 36 :=
  ![28, 29, 32, 33, 34, 35]

private def selList : List (Fin 36 ⊕ Fin 36) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
  Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
  Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19, Sum.inl 24, Sum.inl 25, Sum.inl 30, Sum.inl 31,
  Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6, Sum.inr 7]

private def sel : Fin 30 → Fin 36 ⊕ Fin 36 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 30 := by decide
    omega⟩

private def rMaskArr : List ℕ :=
  [0x35fbb921, 0x5f84121, 0xaf7bef0, 0x19200600, 0x3f0807e1, 0x1cd04700, 0x100000, 0x18c04600,
  0x253bfd21, 0x253bf921, 0x253bf121, 0x3ddbb761, 0x400000, 0x404000, 0x40c000, 0x41c000,
  0x43c000, 0x839000, 0x23d840e0, 0x292bfe23, 0x3003f804, 0xf0fffd9, 0x13d7b8e0, 0x262801c1,
  0x18e04600, 0x3dcbb7e1, 0x18d04700, 0x3dfbb921, 0x0, 0x0, 0xc04000, 0xc3b000, 0x0, 0x0, 0x0, 0x0]

private def rMask : Fin 36 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 36 := by decide
    omega⟩

/-- `ker A ∩ ker B` has dimension `6`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 6 6 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 6 6 B))) = 6 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 6 6) (by omega : 30 + 6 = 36)
    (a₀ := (3, 0)) (a₁ := (0, 1)) (a₂ := (0, 2))
    (b₀ := (0, 3)) (b₁ := (1, 0)) (b₂ := (2, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- **The code encodes `12` logical qubits** (Bravyi et al., Table 1). -/
theorem numLogical : css.toStabCode.numLogical = 12 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-! ### The code of a vector: its `Z`-syndrome -/

/-- The qubits in the order of the search: the two qubits of each group element in turn. -/
def interleave : Fin 72 ≃ Fin 72 where
  toFun i := ⟨if i.val < 36 then 2 * i.val else 2 * (i.val - 36) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 36 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits numbered in the order of the search. -/
def qubitEquiv : ((ZMod 6 × ZMod 6) ⊕ (ZMod 6 × ZMod 6)) ≃ Fin 72 :=
  ((Equiv.sumCongr (gridEquiv 6 6) (gridEquiv 6 6)).trans finSumFinEquiv).trans interleave

/-- The `Z`-check matrix with rows and qubits numbered. -/
def hzFin : Matrix (Fin 36) (Fin 72) F2 :=
  (bbHZ 6 6 A B).submatrix (gridEquiv 6 6).symm qubitEquiv.symm

/-- The code of a vector: its `Z`-syndrome, in binary. -/
def code (u : Fin 72 → F2) : ℕ := (SyndromePacking.bitmask 36).enc (hzFin *ᵥ u)

theorem code_add (u v : Fin 72 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 36).add_enc]
  rfl

/-- The codes of the single qubits. -/
def colCode : Fin 72 → ℕ :=
  ![1090519048, 262192, 2181038096, 524321, 4362076192, 1048579, 8724152321, 2097158, 17448304642,
  4194316, 34896609284, 8388632, 1073742337, 16780288, 2147484674, 33556544, 4294969348, 67109056,
  8589934664, 134218112, 17179869328, 268436224, 34359738656, 536872448, 32833, 1073938432, 65666,
  2147618816, 131332, 4294979584, 4616, 8589959168, 9232, 17179918336, 18464, 34359836672,
  2101312, 12582913, 4202624, 8650754, 8405248, 786436, 295424, 1572872, 590848, 3145744, 1181696,
  6291488, 134483968, 805306432, 268967936, 553648256, 537935872, 50331904, 18907136, 100663808,
  37814272, 201327616, 75628544, 402655232, 8606973952, 51539611648, 17213947904, 35433488384,
  34427895808, 3221241856, 1210056704, 6442483712, 2420113408, 12884967424, 4840226816,
  25769934848]

theorem code_single (i : Fin 72) : code (Pi.single i 1) = colCode i := by
  rw [code, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-! ### The search -/

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 72 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 1, 3, 3, 7, 7, 15, 15, 31, 31, 63, 63, 127, 127, 255, 255, 511, 511, 1023,
  1023, 2047, 2047, 4095, 17043455, 17047551, 51126271, 51134463, 34479030271, 34479046655,
  35689103359, 35689136127, 38109249535, 38109315071, 42949541887]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 1090519048), (0, 262192), (0, 2181038096), (0, 524321), (0, 4362076192), (0, 1048579),
  (0, 8724152321), (0, 2097158), (0, 17448304642), (0, 4194316), (0, 34896609284), (0, 8388632),
  (0, 1073742337), (0, 16780288), (0, 2147484674), (0, 33556544), (0, 4294969348), (0, 67109056),
  (0, 8589934664), (0, 134218112), (0, 17179869328), (0, 268436224), (0, 34359738656),
  (0, 536872448), (0, 32833), (0, 1073938432), (0, 65666), (0, 2147618816), (0, 131332),
  (0, 4294979584), (0, 4616), (0, 8589959168), (0, 9232), (0, 17179918336), (0, 18464),
  (0, 34359836672), (0, 2101312), (0, 12582913), (1, 4202624), (1, 8650754), (3, 8405248),
  (3, 786436), (7, 295424), (7, 1572872), (15, 590848), (15, 3145744), (31, 1181696),
  (31, 6291488), (63, 134483968), (63, 805306432), (127, 268967936), (127, 553648256),
  (255, 537935872), (255, 50331904), (511, 18907136), (511, 100663808), (1023, 37814272),
  (1023, 201327616), (2047, 75628544), (2047, 402655232), (4095, 8606973952),
  (17043455, 51539611648), (17047551, 17213947904), (51126271, 35433488384),
  (51134463, 34427895808), (34479030271, 3221241856), (34479046655, 1210056704),
  (35689103359, 6442483712), (35689136127, 2420113408), (38109249535, 12884967424),
  (38109315071, 4840226816), (42949541887, 25769934848)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

theorem searchList_pop : ∀ p ∈ searchList, SyndromeSearch.pop 36 p.2 ≤ 3 ∧ p.2 < 2 ^ 36 := by
  decide +kernel

/-- The search over the vectors of weight at most five with one of the two qubits of the origin. -/
theorem search_5 : SyndromeSearch.searchNZ 3 2 searchList 0 5 = true := by
  decide +kernel

/-- **The kernel of the `Z`-check matrix has distance at least `6`.** -/
theorem six_le_minDist_dual_C_Z :
    (6 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_Z.dual : Set ((ZMod 6 × ZMod 6) ⊕ (ZMod 6 × ZMod 6) → F2)) := by
  change ((6 : ℕ) : ℕ∞) ≤ _
  rw [LinearCode.natCast_le_minDist_iff]
  intro y hy hy0
  -- a translate of the vector has a qubit of the origin
  obtain ⟨g, hg⟩ := exists_twoBlockShift_ne_zero hy0
  rw [← hammingNorm_comp_equiv (twoBlockShift g) y]
  have hx := CSSCode.abelianTwoBlock_dual_C_Z_shift _ _ g hy
  generalize hxy : y ∘ twoBlockShift g = x at hx ⊢
  have hxFin : hzFin *ᵥ (x ∘ qubitEquiv.symm) = 0 := by
    rw [CSSCode.abelianTwoBlock, CSSCode.ofCommuting, CSSCode.ofCheck_C_Z,
      LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hx
    funext i
    have hcomp : (hzFin *ᵥ (x ∘ qubitEquiv.symm)) i =
        (bbHZ 6 6 A B *ᵥ x) ((gridEquiv 6 6).symm i) := by
      simp only [hzFin, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      exact Fintype.sum_equiv qubitEquiv.symm _ _ fun _ => rfl
    rw [hcomp, bbHZ, circTwoBlockHZ, hx]
    rfl
  have hx0Fin : ∃ i : Fin 72, i.val < 2 ∧ (x ∘ qubitEquiv.symm) i ≠ 0 := by
    subst hxy
    rcases hg with hg | hg
    · exact ⟨qubitEquiv (Sum.inl 0), by decide, by simpa using hg⟩
    · exact ⟨qubitEquiv (Sum.inr 0), by decide, by simpa using hg⟩
  have hcode : code (x ∘ qubitEquiv.symm) = 0 := by
    rw [code, hxFin]
    simp [SyndromePacking.bitmask]
  have hlt := SyndromeSearch.lt_hammingNorm_of_searchNZ code_add searchList_eq
    searchList_valid searchList_pop search_5 _ hx0Fin hcode
  rw [hammingNorm_comp_equiv] at hlt
  omega

/-! ### A logical operator of weight `6` -/

/-- A weight-`6` `X`-logical operator, on the left block. -/
def logicalX : (ZMod 6 × ZMod 6) ⊕ (ZMod 6 × ZMod 6) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (1, 0), (4, 0), (5, 0), (0, 3), (2, 3)}) 0

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 6 × ZMod 6) ⊕ (ZMod 6 × ZMod 6) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (0, 1), (0, 2), (0, 5), (3, 0), (3, 4)}) 0

/-- **The `X`-distance is `6`.** -/
theorem xDistance : css.xDistance = 6 := by
  refine le_antisymm ?_ (six_le_minDist_dual_C_Z.trans css.minDist_dual_le_xDistance)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 6 6 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 6 := by decide +kernel
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance is `6`. -/
theorem zDistance : css.zDistance = 6 := by
  rw [css, ← CSSCode.xDistance_eq_zDistance_bivariateBicycle 6 6 A B]
  exact xDistance

/-- **The distance is `6`**, which certifies `[[72, 12, 6]]`. -/
theorem distance : css.toStabCode.distance = 6 := by
  rw [css, CSSCode.distance_bivariateBicycle 6 6 A B]
  exact xDistance

end BB72
