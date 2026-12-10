/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BB108.Chunk0
import FTQCLean.Stabilizer.BB108.Chunk1
import FTQCLean.Stabilizer.BB108.Chunk2
import FTQCLean.Stabilizer.BB108.Chunk3
import FTQCLean.Stabilizer.BB108.Chunk4
import FTQCLean.Stabilizer.BB108.Chunk5
import FTQCLean.Stabilizer.BB108.Chunk6

/-!
# The `[[108, 8, 10]]` bivariate bicycle code

The bivariate bicycle code with `ℓ = 9`, `m = 6`, `A = x³ + y + y²` and `B = y³ + x + x²`
(Bravyi et al., Nature 2024, Table 1) is certified with all its parameters: `108` qubits, `8`
logical qubits and distance `10`, with checks of weight `6`.

The lower bound on the distance uses the translations of the group, which preserve the code:
an `X`-logical operator outside the stabilizer can be translated to contain a qubit of the
origin, and then the search `SyndromeSearch.searchG` from the two qubits of the origin shows
that every vector of the kernel of the `Z`-checks with such a qubit and weight at most nine is
one of the six `X`-checks through the origin. The search tracks the vector itself next to its
syndrome, cuts a branch when a check all of whose qubits are decided is flipped or when more
checks are flipped than the remaining qubits can restore, and visits `1.5 · 10⁶` nodes, checked
in chunks in `FTQCLean.Stabilizer.BB108.Chunk0` and the following files.

## Main statements

* `CSSCode.abelianTwoBlock_dual_C_Z_shift`, `CSSCode.abelianTwoBlock_C_X_of_shift`: the
  translations preserve the `X`-logical candidates and the stabilizers of a two-block code.
* `BB108.numLogical`: the code encodes `8` logical qubits.
* `BB108.xDistGE`: every `X`-logical operator outside the stabilizer has weight at least `10`.
* `BB108.distance`: the code has distance `10`, which certifies `[[108, 8, 10]]`.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Matrix

/-! ### Translations of two-block codes -/

section Shift

variable {G : Type*} [AddCommGroup G]

/-- The translation by `g` of both blocks of qubits of a two-block code. -/
def twoBlockShift (g : G) : (G ⊕ G) ≃ (G ⊕ G) :=
  Equiv.sumCongr (Equiv.addRight g) (Equiv.addRight g)

theorem twoBlockHX_shift (a b : G → F2) (g h : G) (p : G ⊕ G) :
    twoBlockMatrixHX (circMatrix a) (circMatrix b) h ((twoBlockShift g).symm p) =
      twoBlockMatrixHX (circMatrix a) (circMatrix b) (h + g) p := by
  cases p with
  | inl x =>
    simp only [twoBlockShift, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.addRight_symm_apply, twoBlockMatrixHX_apply_inl, circMatrix_apply]
    congr 1
    abel
  | inr x =>
    simp only [twoBlockShift, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.addRight_symm_apply, twoBlockMatrixHX_apply_inr, circMatrix_apply]
    congr 1
    abel

theorem twoBlockHZ_shift (a b : G → F2) (g h : G) (p : G ⊕ G) :
    twoBlockMatrixHZ (circMatrix a) (circMatrix b) h ((twoBlockShift g).symm p) =
      twoBlockMatrixHZ (circMatrix a) (circMatrix b) (h + g) p := by
  cases p with
  | inl x =>
    simp only [twoBlockMatrixHZ, twoBlockShift, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.addRight_symm_apply, Matrix.of_apply, Sum.elim_inl, Matrix.transpose_apply,
      circMatrix_apply]
    congr 1
    abel
  | inr x =>
    simp only [twoBlockMatrixHZ, twoBlockShift, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.addRight_symm_apply, Matrix.of_apply, Sum.elim_inr, Matrix.transpose_apply,
      circMatrix_apply]
    congr 1
    abel

/-- **Translations preserve the `X`-logical candidates**: the kernel of the `Z`-checks. -/
theorem CSSCode.abelianTwoBlock_dual_C_Z_shift [Fintype G] (a b : G → F2) (g : G)
    {u : G ⊕ G → F2} (hu : u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual) :
    u ∘ twoBlockShift g ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual := by
  simp only [CSSCode.abelianTwoBlock, CSSCode.ofCommuting, CSSCode.ofCheck_C_Z,
    LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hu ⊢
  funext h
  have := congrFun hu (h + g)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Function.comp_apply] at this ⊢
  rw [← this]
  refine Fintype.sum_equiv (twoBlockShift g) _ _ fun p => ?_
  rw [← twoBlockHZ_shift a b g h (twoBlockShift g p), Equiv.symm_apply_apply]

/-- **Translations preserve the stabilizers.** -/
theorem CSSCode.abelianTwoBlock_C_X_of_shift [Fintype G] (a b : G → F2) (g : G)
    {u : G ⊕ G → F2} (hu : u ∘ twoBlockShift g ∈ (CSSCode.abelianTwoBlock a b).C_X) :
    u ∈ (CSSCode.abelianTwoBlock a b).C_X := by
  simp only [CSSCode.abelianTwoBlock, CSSCode.ofCommuting, CSSCode.ofCheck_C_X] at hu ⊢
  obtain ⟨c, hc⟩ := LinearCode.mem_ofGenerator.1 hu
  refine LinearCode.mem_ofGenerator.2 ⟨fun h => c (h - g), ?_⟩
  funext p
  have := congrFun hc ((twoBlockShift g).symm p)
  simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Equiv.apply_symm_apply] at this ⊢
  rw [← this]
  refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun h => ?_
  simp only [Equiv.subRight_apply, twoBlockHX_shift, sub_add_cancel]

end Shift

namespace BB108

/-- The `[[108, 8, 10]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6)) :=
  CSSCode.bivariateBicycle 9 6 A B

/-- The code has `108` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6)) = 108 := by
  simp

/-- Every `X`-check has weight `6`. -/
theorem checkWeight_X (g : ZMod 9 × ZMod 6) :
    hammingNorm ((bbHX 9 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check has weight `6`. -/
theorem checkWeight_Z (g : ZMod 9 × ZMod 6) :
    hammingNorm ((bbHZ 9 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-! ### The number of logical qubits -/

private def kMask : Fin 4 → ℕ :=
  ![0x6db01b6c06db, 0xb6d02db40b6d, 0x1b01b6c06db01b, 0x2d02db40b6d02d]

private def piv : Fin 4 → Fin 54 :=
  ![46, 47, 52, 53]

private def selList : List (Fin 54 ⊕ Fin 54) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
    Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
    Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19, Sum.inl 20, Sum.inl 21, Sum.inl 22,
    Sum.inl 23, Sum.inl 24, Sum.inl 25, Sum.inl 26, Sum.inl 27, Sum.inl 28, Sum.inl 29,
    Sum.inl 30, Sum.inl 31, Sum.inl 32, Sum.inl 33, Sum.inl 34, Sum.inl 35, Sum.inl 36,
    Sum.inl 37, Sum.inl 38, Sum.inl 39, Sum.inl 42, Sum.inl 43, Sum.inl 44, Sum.inl 45,
    Sum.inl 48, Sum.inl 49, Sum.inl 50, Sum.inl 51, Sum.inr 0, Sum.inr 1]

private def sel : Fin 50 → Fin 54 ⊕ Fin 54 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 50 := by decide
    omega⟩

private def rMaskArr : List ℕ :=
  [0x1ff5aeb325973, 0x2aaa9e7635d67, 0x355c30cbd0405, 0x1ff0aeb025940, 0x2aa09e7035d40,
    0x355330c110411, 0x90023000180, 0x60037000c80, 0xc002f000940, 0xc002f000d40, 0xc002f000540,
    0x30004000c40, 0x9008c0006000, 0x600dc0032000, 0xc00bc0025000, 0xc00bc0035000, 0xc00bc0015000,
    0x300100031000, 0x1ffdaebbe5975, 0x2aa19e7135d70, 0x355130c310430, 0x1ff1aeb725970,
    0x2aa29e7e35d61, 0x355730cd50412, 0x10000000000, 0xd002b000940, 0x1000c000400, 0xd0033000140,
    0xe0017000d00, 0x70035000c80, 0x100000000000, 0xd00ac0025000, 0x100300010000, 0xd00cc0005000,
    0xe005c0034000, 0x700d40032000, 0x1ff3aeb125950, 0x2aa69e7235d60, 0x355f30c510410,
    0x1ff6aebde596a, 0x2aac9e7bf5d55, 0x355030c010420, 0xf002b000940, 0xa0027000d40,
    0xf0014000c00, 0xa00180007c0, 0x0, 0x0, 0xf00ac0025000, 0xa009c0035000, 0xf00500030000,
    0xa0060001f000, 0x0, 0x0]

private def rMask : Fin 54 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 54 := by decide
    omega⟩

/-- `ker A ∩ ker B` has dimension `4`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 9 6 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 9 6 B))) = 4 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 9 6) (by omega : 50 + 4 = 54)
    (a₀ := (3, 0)) (a₁ := (0, 1)) (a₂ := (0, 2))
    (b₀ := (0, 3)) (b₁ := (1, 0)) (b₂ := (2, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- **The code encodes `8` logical qubits** (Bravyi et al., Table 1). -/
theorem numLogical : css.toStabCode.numLogical = 8 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-! ### The search -/

/-- The search from qubit `0`, from the chunks of the states at the leaves of the splitting. -/
theorem search0 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 1) (colCode 0) 8 =
    true :=
  SyndromeSearch.searchG_of_expandS (L₀ := searchList) (i := 1) (o := oracle0) rfl
    fun x hx => SyndromeSearch.forall_mem_of_chunks
      (P := fun x =>
        SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true)
      (F := frontier0) (a := 0)
      (bs := [8, 14, 17, 20, 31, 35, 41, 45, 53, 57, 65, 73, 76, 80, 83, 91, 96, 101, 106, 115,
        123, 133, 141, 145, 152, 156, 161, 167, 178, 186, 190, 195, 200, 203, 214, 225, 232, 236,
        242, 254, 262, 265, 267, 271])
      ⟨chunk0_0, chunk0_1, chunk0_2, chunk0_3, chunk0_4, chunk0_5, chunk0_6, chunk0_7, chunk0_8,
        chunk0_9, chunk0_10, chunk0_11, chunk0_12, chunk0_13, chunk0_14, chunk0_15, chunk0_16,
        chunk0_17, chunk0_18, chunk0_19, chunk0_20, chunk0_21, chunk0_22, chunk0_23, chunk0_24,
        chunk0_25, chunk0_26, chunk0_27, chunk0_28, chunk0_29, chunk0_30, chunk0_31, chunk0_32,
        chunk0_33, chunk0_34, chunk0_35, chunk0_36, chunk0_37, chunk0_38, chunk0_39, chunk0_40,
        chunk0_41, chunk0_42, chunk0_43, frontier0_drop⟩ x hx

/-- The search from qubit `1`, from the chunks of the states at the leaves of the splitting. -/
theorem search1 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 2) (colCode 1) 8 =
    true :=
  SyndromeSearch.searchG_of_expandS (L₀ := searchList) (i := 2) (o := oracle1) rfl
    fun x hx => SyndromeSearch.forall_mem_of_chunks
      (P := fun x =>
        SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true)
      (F := frontier1) (a := 0)
      (bs := [9, 14, 19, 21, 26, 33, 41, 46, 56, 63, 69, 79, 83, 91, 96, 102, 112, 122, 127, 130,
        139, 155, 159, 165, 168, 174, 181, 185, 193, 206, 216, 222, 225, 235, 239, 244])
      ⟨chunk1_0, chunk1_1, chunk1_2, chunk1_3, chunk1_4, chunk1_5, chunk1_6, chunk1_7, chunk1_8,
        chunk1_9, chunk1_10, chunk1_11, chunk1_12, chunk1_13, chunk1_14, chunk1_15, chunk1_16,
        chunk1_17, chunk1_18, chunk1_19, chunk1_20, chunk1_21, chunk1_22, chunk1_23, chunk1_24,
        chunk1_25, chunk1_26, chunk1_27, chunk1_28, chunk1_29, chunk1_30, chunk1_31, chunk1_32,
        chunk1_33, chunk1_34, chunk1_35, frontier1_drop⟩ x hx


/-! ### The code of a vector -/

theorem testBit_code (x : Fin 108 → F2) (j : ℕ) :
    (code x).testBit j = if h : j < 162 then decide ((kFin *ᵥ x) ⟨j, h⟩ = 1) else false :=
  SyndromePacking.testBit_bitmask_sum _ j

/-- A vector of the kernel of the `Z`-checks has no bit of the syndrome. -/
theorem code_and_synMask {v : (ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6) → F2}
    (hv : v ∈ css.C_Z.dual) : code (v ∘ qubitEquiv.symm) &&& synMask = 0 := by
  rw [css, CSSCode.bivariateBicycle, CSSCode.abelianTwoBlock, CSSCode.ofCommuting,
    CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hv
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, show synMask = 2 ^ 54 - 1 from rfl, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit, testBit_code]
  by_cases hj : j < 54
  · have hrow : (kFin *ᵥ (v ∘ qubitEquiv.symm)) ⟨j, by omega⟩ = 0 := by
      have h0 := congrFun hv ((gridEquiv 9 6).symm ⟨j, hj⟩)
      rw [Pi.zero_apply] at h0
      rw [← h0]
      simp only [kFin, Matrix.mulVec, dotProduct, Matrix.of_apply, hj, dite_true,
        Function.comp_apply]
      exact Fintype.sum_equiv qubitEquiv.symm _ _ fun _ => rfl
    rw [dite_eq_left_of_eq_true (eq_true (by omega)), hrow]
    simp
  · simp [hj]

/-- The bits of the code above the syndrome are the vector. -/
theorem testBit_code_shiftRight (x : Fin 108 → F2) (q : Fin 108) :
    (code x >>> 54).testBit q.val = decide (x q = 1) := by
  have hrow : (kFin *ᵥ x) ⟨54 + q.val, by omega⟩ = x q := by
    simp only [kFin, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single q]
    · have h2 : 54 + q.val = q.val + 54 := by omega
      simp [h2]
    · intro q' _ hq'
      have h1 : ¬ (54 + q.val < 54) := by omega
      have h2 : ¬ (54 + q.val = q'.val + 54) := fun h => hq' (Fin.ext (by omega))
      simp [h1, h2]
    · simp
  rw [Nat.testBit_shiftRight, testBit_code, dite_eq_left_of_eq_true (eq_true (by omega)), hrow]

/-- The `X`-checks through the origin are stabilizers. -/
theorem allowed_mem : ∀ a ∈ allowed,
    (fun p => if a.testBit (qubitEquiv p) then (1 : F2) else 0) ∈ css.C_X := by
  have hrow : ∀ h, (bbHX 9 6 A B).row h ∈ css.C_X := fun h =>
    LinearCode.mem_ofGenerator.2 ⟨Pi.single h 1, Matrix.single_one_vecMul h _⟩
  intro a ha
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · convert hrow (0, 1) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (3, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (0, 2) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (1, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (2, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (0, 3) using 1
    funext p
    revert p
    decide +kernel

/-- **Every `X`-logical operator outside the stabilizer has weight at least `10`.** -/
theorem xDistGE : css.XDistGE 10 := by
  intro u hu hw
  by_contra hX
  have hne : ∃ q, u q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hX (by rw [show u = 0 from funext h]; exact zero_mem _)
  obtain ⟨q, hq⟩ := hne
  obtain ⟨g, hg⟩ : ∃ g : ZMod 9 × ZMod 6,
      u (twoBlockShift g (Sum.inl 0)) ≠ 0 ∨ u (twoBlockShift g (Sum.inr 0)) ≠ 0 := by
    rcases q with g | g
    · exact ⟨g, Or.inl (by simpa [twoBlockShift] using hq)⟩
    · exact ⟨g, Or.inr (by simpa [twoBlockShift] using hq)⟩
  set v := u ∘ twoBlockShift g with hvdef
  have hv : v ∈ css.C_Z.dual := CSSCode.abelianTwoBlock_dual_C_Z_shift _ _ g hu
  have hvX : v ∉ css.C_X := fun h => hX (CSSCode.abelianTwoBlock_C_X_of_shift _ _ g h)
  set x := v ∘ qubitEquiv.symm with hxdef
  have hq0 : qubitEquiv.symm 0 = Sum.inl 0 := by
    rw [Equiv.symm_apply_eq]
    decide +kernel
  have hq1 : qubitEquiv.symm 1 = Sum.inr 0 := by
    rw [Equiv.symm_apply_eq]
    decide +kernel
  have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    simp only [hxdef, hvdef, Function.comp_apply, hq0, hq1]
    exact hg
  have hF0 := code_and_synMask hv
  have hbad : bad (code x) = true := by
    rw [bad, hF0, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    rw [Bool.not_eq_true']
    by_contra hc
    rw [Bool.not_eq_false, List.contains_iff_mem] at hc
    have hvx : v = fun p => if (code x >>> 54).testBit (qubitEquiv p) then (1 : F2) else 0 := by
      funext p
      rw [testBit_code_shiftRight]
      simp only [hxdef, Function.comp_apply, Equiv.symm_apply_apply]
      rcases F2.eq_zero_or_eq_one (v p) with h | h <;> simp [h]
    exact hvX (hvx ▸ allowed_mem _ hc)
  have hs0 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 1) (code (Pi.single 0 1)) 8 =
      true := by
    rw [code_single]
    exact search0
  have hs1 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 2) (code (Pi.single 1 1)) 8 =
      true := by
    rw [code_single]
    exact search1
  have hlt := SyndromeSearch.lt_hammingNorm_of_searchG code_add searchList_eq
    (by decide : synMask < 2 ^ 54) searchList_valid searchList_bound hs0 hs1 x h01 hbad hF0
  rw [hxdef, hammingNorm_comp_equiv, hvdef, hammingNorm_comp_equiv] at hlt
  omega

/-! ### A logical operator of weight `10` -/

/-- A weight-`10` `X`-logical operator. -/
def logicalX : (ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (1, 1), (3, 4), (7, 3)})
    (finsetIndicator {(0, 4), (3, 1), (3, 2), (5, 4), (6, 5), (8, 2)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6) → F2 :=
  Sum.elim (finsetIndicator
    {(0, 0), (0, 2), (0, 3), (0, 5), (3, 0), (3, 2),
      (3, 3), (3, 5), (6, 0), (6, 2), (6, 3), (6, 5)}) 0

/-- **The `X`-distance is `10`.** -/
theorem xDistance : css.xDistance = 10 := by
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 9 6 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 10 := by decide +kernel
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance is `10`. -/
theorem zDistance : css.zDistance = 10 := by
  rw [css, ← CSSCode.xDistance_eq_zDistance_bivariateBicycle 9 6 A B]
  exact xDistance

/-- **The distance is `10`**, which certifies `[[108, 8, 10]]`. -/
theorem distance : css.toStabCode.distance = 10 := by
  rw [css, CSSCode.distance_bivariateBicycle 9 6 A B]
  exact xDistance

end BB108
