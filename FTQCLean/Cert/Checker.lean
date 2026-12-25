/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem
import FTQCLean.Classical.Certificate
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Codes.Quantum.SurfaceCodes
import FTQCLean.FT.AFT
import FTQCLean.Stabilizer.BivariateBicycle

/-!
# Bit-packed binary linear algebra and kernel-sound certificate checkers

This module implements the executable bit-packed `F2` matrix engine (`PMat`) and kernel-sound
executable certificate checkers for Formats 1–6 (rank lower bounds, kernel bases, CSS orthogonality,
non-membership in a row space, logical-weight upper bounds, and distance / fault-distance lower
bounds), together with kernel-checked concrete certifications for `Steane713` (`[[7, 1, 3]]`),
`BB18` (`[[18, 4, 4]]`), `rotatedSurfaceCode 1` (`[[9, 1, 3]]`), and the `d = 3` surface-code
phenomenological Detector Error Model (`AFT.surfaceCodeAFTDem 2 1`, `faultMinWt = 3`).

All executable checkers use structural recursion over `List ℕ` and `ℕ` with native GMP bitwise
operations (`Nat.xor`, `Nat.land`, `Nat.lor`, `Nat.shiftLeft`), carrying no proof terms inside
inner loops so that every concrete certificate reduces directly in the Lean kernel
(`decide +kernel`, with zero `native_decide`, `bv_decide`, `sorry`, or axioms). Each packed
matrix is tied to the library's abstract code or DEM by an entrywise bridge (`CSSBridge`,
`DistBridge`), itself checked by kernel evaluation of the library definitions.

Sources:
* `docs/definitions.md` §3.1 (`PMat`, `PMat.toMatrix`, `PMat.mul_sound`);
* `docs/architecture.md` §5.3 (Certificate Formats 1–6);
* `docs/roadmap.md` B1–B2 (kernel-checked code and DEM fault-distance certification);
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Sections 4.2, 5.1;
* P.-J. H. S. Derks et al., *Designing fault-tolerant circuits using detector error models*
  (`2407.13826v3`), Section 2;
* M. E. Beverland, S. Huang, and V. Kliuchnikov, *Fault tolerance of stabilizer channels*
  (`2401.12017v2`), Section III.

## Main definitions

* **Part 1 (Bit-packed `F2` linear algebra)**:
  `bitAt`, `vecOfMask`, `maskOfVec`, `popcountNat`, `parityNat`, `dotNat`,
  `PMat`, `PMat.row`, `PMat.toMatrix`, `PMat.ofMatrix`, `PMat.mulVecNat`,
  `PMat.mulTranspose`, `PMat.transpose`, `PMat.mul`, `PMat.allZero`, `PMat.isIdentity`,
  `PMat.toDistProblem`, `checkEntries`.
* **Part 2 (Certificate Formats 1–6 & bridges)**:
  - Format 1: `RankCert`, `checkRankLower`, `checkFullRowRank`.
  - Format 2: `KernelCert`, `checkKernelBasis`.
  - Format 3: `CSSCert`, `checkCSS`.
  - Format 4: `NotInSpanCert`, `checkNotInSpan`.
  - Format 5: `UpperBoundCert`, `checkUpperBound`.
  - Format 6: `LowerBoundCert`, `checkAllWeightLt`, `checkDistLower`, `checkDistLowerMask`,
    `checkDistLowerFromKernel`.
  - Bridges: `DistBridge`, `CSSBridge`, `checkCSSLogicalFrame`.
* **Part 3 (Kernel-certified concrete benchmarks)**:
  - `Steane713` (`[[7, 1, 3]]`): CSS, `rank = 3`, `k = 1`, `d_X = d_Z = d = 3`.
  - `BB18` (`[[18, 4, 4]]`): CSS, `rank HX = rank HZ = 7`, `k = 4`, `d_X = d_Z = d = 4`.
  - `rotatedSurfaceCode 1` (`[[9, 1, 3]]`): CSS, `rank HX = rank HZ = 4`, `k = 1`,
    `d_X = d_Z = d = 3`.
  - `AFT.surfaceCodeAFTDem 2 1` (`d = 3` surface-code phenomenological DEM, `24 × 90`):
    exact spacetime `faultMinWt = 3` certified via `checkDistLower_sound` + `checkUpperBound_sound`.

## Main statements

* `bitAt_xor`, `bitAt_land`, `popcountNat_eq_hammingNorm`, `parityNat_eq_sum`,
  `dotNat_eq_dotProduct`.
* `PMat.mulVecNat_sound`, `PMat.mulTranspose_sound`, `PMat.transpose_sound`, `PMat.mul_sound`.
* `checkRankLower_sound`, `checkKernelBasis_sound`, `checkCSS_sound`, `checkNotInSpan_sound`,
  `checkUpperBound_sound`, `checkAllWeightLt_sound`, `checkDistLower_sound`,
  `checkDistLowerMask_sound`, `checkDistLowerFromKernel_sound`, `checkCSSLogicalFrame_sound`.
* `CSSBridge.certify_css_params`, `DistBridge.faultMinWt_eq_of_certs`.
* `CertBench.steane713_certified`, `CertBench.bb18_certified`,
  `CertBench.rotatedSurfaceCode1_certified`, `CertBench.surfaceCodeAFTDem_d3_faultMinWt_eq_three`.
-/

open Finset Matrix Module

namespace FTQCLean.Cert

/-! ## Part 1: Executable Bit-Packed Binary Linear Algebra Engine (`PMat`) -/

section BitPrimitives

/-- Extract bit `j` of natural-number bitmask `x` as an element of `F2`. -/
def bitAt (x j : ℕ) : F2 :=
  if Nat.testBit x j then 1 else 0

/-- Decode the lowest `n` bits of `x` into a binary vector `Fin n → F2`. -/
def vecOfMask (n x : ℕ) : Fin n → F2 :=
  fun j => bitAt x j.val

/-- Encode a binary vector `v : Fin n → F2` into an `n`-bit natural number. -/
def maskOfVec {n : ℕ} (v : Fin n → F2) : ℕ :=
  ∑ j : Fin n, (v j).val * 2 ^ j.val

/-- Popcount of the lowest `fuel` bits of `x`, using structural recursion on `fuel` with
short-circuiting on `x == 0`. -/
def popcountNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if x == 0 then 0 else (x % 2) + popcountNat k (x / 2)

/-- Parity (XOR of bits) of the lowest `fuel` bits of `x`, using structural recursion on `fuel`
with short-circuiting on `x == 0`. -/
def parityNat : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => if x == 0 then false else xor (x % 2 == 1) (parityNat k (x / 2))

/-- Bit-packed binary inner product of the lowest `n` bits of `x` and `y`. -/
def dotNat (n x y : ℕ) : Bool :=
  parityNat n (x &&& y)

@[simp] theorem bitAt_zero (j : ℕ) : bitAt 0 j = 0 := by
  simp [bitAt]

theorem bitAt_eq_zero_iff {x j : ℕ} : bitAt x j = 0 ↔ x.testBit j = false := by
  simp only [bitAt]
  cases x.testBit j <;> decide

theorem bitAt_eq_one_iff {x j : ℕ} : bitAt x j = 1 ↔ x.testBit j = true := by
  simp only [bitAt]
  cases x.testBit j <;> decide

theorem bitAt_ne_zero_iff {x j : ℕ} : bitAt x j ≠ 0 ↔ x.testBit j = true := by
  simp only [bitAt]
  cases x.testBit j <;> decide

/-- Bitwise XOR corresponds to addition in `F2`. -/
theorem bitAt_xor (x y j : ℕ) : bitAt (x ^^^ y) j = bitAt x j + bitAt y j := by
  simp only [bitAt, Nat.testBit_xor]
  cases x.testBit j <;> cases y.testBit j <;> decide

/-- Bitwise AND corresponds to multiplication in `F2`. -/
theorem bitAt_land (x y j : ℕ) : bitAt (x &&& y) j = bitAt x j * bitAt y j := by
  simp only [bitAt, Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> decide

/-- Bitwise `1 <<< k` has bit `1` solely at position `k`. -/
theorem bitAt_shiftLeft_one (k j : ℕ) : bitAt (1 <<< k) j = if k = j then 1 else 0 := by
  have h1 : (1 <<< k : ℕ) = 2 ^ k := by
    rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, bitAt, Nat.testBit_two_pow]
  by_cases h : k = j <;> simp [h]

theorem bitAt_two_pow (k j : ℕ) : bitAt (2 ^ k) j = if k = j then 1 else 0 := by
  rw [bitAt, Nat.testBit_two_pow]
  by_cases h : k = j <;> simp [h]

theorem bitAt_eq_zero_of_lt {x j : ℕ} (h : x < 2 ^ j) : bitAt x j = 0 := by
  rw [bitAt, Nat.testBit_eq_false_of_lt h]
  rfl

theorem bitAt_div_two (x j : ℕ) : bitAt (x / 2) j = bitAt x (j + 1) := by
  have h : (x / 2).testBit j = x.testBit (j + 1) := by
    rw [← Nat.shiftRight_eq_div_pow x 1, Nat.testBit_shiftRight]
    congr 1
    omega
  simp [bitAt, h]

theorem bitAt_zero_eq_mod_two (x : ℕ) : bitAt x 0 = if x % 2 == 1 then 1 else 0 := by
  simp [bitAt, Nat.testBit_zero]

private theorem testBit_bitAt_cons (b : Bool) (r j : ℕ) :
    ((if b then 1 else 0) + 2 * r).testBit j =
      match j with
      | 0 => b
      | j' + 1 => r.testBit j' := by
  have hlt : (if b then 1 else 0) < 2 ^ 1 := by cases b <;> decide
  cases j with
  | zero =>
    rw [Nat.testBit_zero]
    cases b <;> simp [Nat.add_mod, Nat.mul_mod_right]
  | succ j' =>
    have hdiv : ((if b then 1 else 0) + 2 * r) / 2 = r := by
      cases b <;> omega
    have ht : ((if b then 1 else 0) + 2 * r).testBit (j' + 1) =
        (((if b then 1 else 0) + 2 * r) / 2).testBit j' := by
      rw [← Nat.shiftRight_eq_div_pow _ 1, Nat.testBit_shiftRight]
      congr 1
      omega
    rw [ht, hdiv]

theorem maskOfVec_lt {n : ℕ} (v : Fin n → F2) : maskOfVec v < 2 ^ n :=
  SyndromePacking.bitmask_sum_lt_two_pow v

theorem vecOfMask_maskOfVec {n : ℕ} (v : Fin n → F2) : vecOfMask n (maskOfVec v) = v := by
  funext j
  simp only [vecOfMask, bitAt, maskOfVec, SyndromePacking.testBit_bitmask_sum, j.isLt, dite_true]
  generalize v j = a
  revert a
  decide

theorem vecOfMask_eq_zero_iff {n x : ℕ} (hx : x < 2 ^ n) :
    vecOfMask n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.zero_testBit]
    by_cases hj : j < n
    · have h0 := congrFun h ⟨j, hj⟩
      exact bitAt_eq_zero_iff.1 h0
    · have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hle)
  · rintro rfl
    funext j
    exact bitAt_zero j.val

theorem vecOfMask_xor (n x y : ℕ) :
    vecOfMask n (x ^^^ y) = vecOfMask n x + vecOfMask n y := by
  funext j
  exact bitAt_xor x y j.val

/-- Exact correspondence between `popcountNat n x` and the Hamming weight of `vecOfMask n x`
(holding unconditionally for all `x : ℕ`). -/
theorem popcountNat_eq_hammingNorm (n x : ℕ) :
    popcountNat n x = hammingNorm (fun j : Fin n => bitAt x j.val) := by
  induction n generalizing x with
  | zero =>
    simp [popcountNat, hammingNorm]
  | succ k ih =>
    by_cases hx : x = 0
    · subst hx
      have h0 : (fun j : Fin (k + 1) => bitAt 0 j.val) = 0 := funext fun j => bitAt_zero _
      rw [h0, hammingNorm_zero]
      rfl
    · have hxB : (x == 0) = false := beq_false_of_ne hx
      simp only [popcountNat, hxB, Bool.false_eq_true, ↓reduceIte]
      rw [ih (x / 2), hammingNorm_fin_succ]
      congr 1
      · simp only [Fin.val_zero, bitAt, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
      · congr 1
        funext j
        exact bitAt_div_two x j.val

/-- Exact correspondence between `parityNat n x` and the `F2` sum of the lowest `n` bits of `x`
(holding unconditionally for all `x : ℕ`). -/
theorem parityNat_eq_sum (n x : ℕ) :
    (if parityNat n x then (1 : F2) else 0) = ∑ j : Fin n, bitAt x j.val := by
  induction n generalizing x with
  | zero =>
    simp [parityNat]
  | succ k ih =>
    simp only [parityNat]
    by_cases hx : x = 0
    · subst hx
      simp [bitAt_zero]
    · have hxB : (x == 0) = false := beq_false_of_ne hx
      simp only [hxB, Bool.false_eq_true, ↓reduceIte]
      rw [Fin.sum_univ_succ]
      have hxor : ∀ a b : Bool,
          (if xor a b then (1 : F2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
        decide
      rw [hxor, ih (x / 2), Fin.val_zero, bitAt_zero_eq_mod_two]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact bitAt_div_two x j.val

/-- Exact correspondence between `dotNat n x y` and the `F2` dot product of `vecOfMask n x` and
`vecOfMask n y` (holding unconditionally for all `x y : ℕ`). -/
theorem dotNat_eq_dotProduct (n x y : ℕ) :
    (if dotNat n x y then (1 : F2) else 0) =
      (fun j : Fin n => bitAt x j.val) ⬝ᵥ (fun j : Fin n => bitAt y j.val) := by
  rw [dotNat, parityNat_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact bitAt_land x y j.val

end BitPrimitives

/-! ### Bit-packed binary matrices (`PMat`) -/

/-- A bit-packed `m × n` binary matrix over `F2`: `rows` holds `m` natural-number bitmasks whose
lowest `n` bits encode each row. Inner loops recurse structurally over `rows : List ℕ` with no
proof terms, enabling fast kernel reduction. -/
structure PMat (m n : ℕ) where
  /-- The list of `m` packed row bitmasks. -/
  rows : List ℕ
  /-- Length invariant ensuring `rows` has exactly `m` rows. -/
  length_rows : rows.length = m

namespace PMat

/-- Row `i` of a packed matrix `A`, read via `List.getD` without proof overhead. -/
def row {m n : ℕ} (A : PMat m n) (i : Fin m) : ℕ :=
  A.rows.getD i.val 0

/-- Construct a packed matrix directly from a literal list of row bitmasks. -/
def ofRows (n : ℕ) (rs : List ℕ) : PMat rs.length n :=
  ⟨rs, rfl⟩

/-- Decode a packed matrix `A : PMat m n` to its mathematical `Matrix (Fin m) (Fin n) F2`. -/
def toMatrix {m n : ℕ} (A : PMat m n) : Matrix (Fin m) (Fin n) F2 :=
  Matrix.of fun i j => bitAt (A.row i) j.val

@[simp] theorem toMatrix_apply {m n : ℕ} (A : PMat m n) (i : Fin m) (j : Fin n) :
    A.toMatrix i j = bitAt (A.row i) j.val :=
  rfl

/-- Encode any `Matrix (Fin m) (Fin n) F2` into a packed matrix `PMat m n`. -/
def ofMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) F2) : PMat m n where
  rows := List.ofFn fun i : Fin m => maskOfVec (M.row i)
  length_rows := List.length_ofFn

private theorem getD_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (d : α) (i : Fin m) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]

@[simp] theorem toMatrix_ofMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) F2) :
    (ofMatrix M).toMatrix = M := by
  ext i j
  simp only [toMatrix_apply, ofMatrix, row, getD_ofFn]
  have hv := congrFun (vecOfMask_maskOfVec (M.row i)) j
  simpa [vecOfMask, Matrix.row] using hv

/-- Structural list helper computing the packed bitmask of `rs *ᵥ v` over width `n`. -/
def mulVecRows (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: rs, v => (if dotNat n r v then 1 else 0) + 2 * mulVecRows n rs v

theorem mulVecRows_lt (n : ℕ) : ∀ (rs : List ℕ) (v : ℕ), mulVecRows n rs v < 2 ^ rs.length
  | [], _ => by simp [mulVecRows]
  | r :: rs, v => by
    have ih := mulVecRows_lt n rs v
    simp only [mulVecRows, List.length_cons, pow_succ]
    have hb : (if dotNat n r v = true then 1 else 0) ≤ 1 := by split <;> omega
    omega

theorem testBit_mulVecRows (n : ℕ) :
    ∀ (rs : List ℕ) (v i : ℕ), i < rs.length →
      (mulVecRows n rs v).testBit i = dotNat n (rs.getD i 0) v
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | r :: rs, v, 0, _ => by
    simp only [mulVecRows, List.getD_cons_zero]
    exact testBit_bitAt_cons _ _ 0
  | r :: rs, v, i + 1, hi => by
    simp only [mulVecRows, testBit_bitAt_cons, List.getD_cons_succ]
    exact testBit_mulVecRows n rs v i (Nat.lt_of_succ_lt_succ hi)

/-- Matrix-vector product `A *ᵥ v` directly on a packed bitmask `v : ℕ`, returning an `m`-bit
syndrome mask (`< 2 ^ m`). -/
def mulVecNat {m n : ℕ} (A : PMat m n) (v : ℕ) : ℕ :=
  mulVecRows n A.rows v

theorem mulVecNat_lt {m n : ℕ} (A : PMat m n) (v : ℕ) : A.mulVecNat v < 2 ^ m := by
  have h := mulVecRows_lt n A.rows v
  rwa [A.length_rows] at h

/-- Soundness of packed matrix-vector multiplication `PMat.mulVecNat`. -/
theorem mulVecNat_sound {m n : ℕ} (A : PMat m n) (v : ℕ) (i : Fin m) :
    bitAt (A.mulVecNat v) i.val = (A.toMatrix *ᵥ vecOfMask n v) i := by
  have hi : i.val < A.rows.length := by rw [A.length_rows]; exact i.isLt
  rw [mulVecNat, bitAt, testBit_mulVecRows n A.rows v i.val hi, dotNat_eq_dotProduct]
  rfl

theorem vecOfMask_mulVecNat {m n : ℕ} (A : PMat m n) (v : ℕ) :
    vecOfMask m (A.mulVecNat v) = A.toMatrix *ᵥ vecOfMask n v :=
  funext fun i => A.mulVecNat_sound v i

theorem mulVecNat_eq_zero_iff {m n : ℕ} (A : PMat m n) (v : ℕ) :
    A.mulVecNat v = 0 ↔ A.toMatrix *ᵥ vecOfMask n v = 0 := by
  rw [← A.vecOfMask_mulVecNat v, vecOfMask_eq_zero_iff (A.mulVecNat_lt v)]

/-- Packed multiplication `A * Bᵀ` by direct row-row `dotNat` with zero transpose overhead. -/
def mulTranspose {m n p : ℕ} (A : PMat m n) (B : PMat p n) : PMat m p where
  rows := A.rows.map fun r => mulVecRows n B.rows r
  length_rows := by simp [A.length_rows]

private theorem getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) (d₁ : α) (d₂ : β)
    {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d₂ = f (l.getD i d₁) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]

/-- Soundness of `PMat.mulTranspose`: `(A.mulTranspose B).toMatrix = A.toMatrix * B.toMatrixᵀ`. -/
theorem mulTranspose_sound {m n p : ℕ} (A : PMat m n) (B : PMat p n) :
    (A.mulTranspose B).toMatrix = A.toMatrix * B.toMatrixᵀ := by
  ext i k
  have hi : i.val < A.rows.length := by rw [A.length_rows]; exact i.isLt
  have hk : k.val < B.rows.length := by rw [B.length_rows]; exact k.isLt
  simp only [toMatrix_apply, mulTranspose, row, getD_map_of_lt _ _ 0 0 hi]
  rw [bitAt, testBit_mulVecRows n B.rows _ k.val hk, dotNat_eq_dotProduct, dotProduct_comm]
  rfl

/-- Structural helper packing bit `j` across all rows of `rs` into one column bitmask. -/
def packColBit (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => (if r.testBit j then 1 else 0) + 2 * packColBit j rs

theorem packColBit_lt (j : ℕ) : ∀ rs : List ℕ, packColBit j rs < 2 ^ rs.length
  | [] => by simp [packColBit]
  | r :: rs => by
    have ih := packColBit_lt j rs
    simp only [packColBit, List.length_cons, pow_succ]
    have hb : (if r.testBit j = true then 1 else 0) ≤ 1 := by split <;> omega
    omega

theorem testBit_packColBit (j : ℕ) :
    ∀ (rs : List ℕ) (i : ℕ), i < rs.length →
      (packColBit j rs).testBit i = (rs.getD i 0).testBit j
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | r :: rs, 0, _ => by
    simp only [packColBit, List.getD_cons_zero]
    exact testBit_bitAt_cons _ _ 0
  | r :: rs, i + 1, hi => by
    simp only [packColBit, testBit_bitAt_cons, List.getD_cons_succ]
    exact testBit_packColBit j rs i (Nat.lt_of_succ_lt_succ hi)

/-- Structural helper building the `k` transposed rows starting from column index `j₀`. -/
def transposeRows : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, j₀, rs => packColBit j₀ rs :: transposeRows k (j₀ + 1) rs

theorem length_transposeRows (k j₀ : ℕ) (rs : List ℕ) :
    (transposeRows k j₀ rs).length = k := by
  induction k generalizing j₀ with
  | zero => rfl
  | succ k ih => simp [transposeRows, ih]

theorem getD_transposeRows (k j₀ : ℕ) (rs : List ℕ) {t : ℕ} (ht : t < k) :
    (transposeRows k j₀ rs).getD t 0 = packColBit (j₀ + t) rs := by
  induction k generalizing j₀ t with
  | zero => exact absurd ht (Nat.not_lt_zero _)
  | succ k ih =>
    cases t with
    | zero => simp [transposeRows]
    | succ t' =>
      simp only [transposeRows, List.getD_cons_succ]
      rw [ih (j₀ + 1) (Nat.lt_of_succ_lt_succ ht)]
      congr 1
      omega

/-- Packed matrix transpose `Aᵀ : PMat n m`. -/
def transpose {m n : ℕ} (A : PMat m n) : PMat n m where
  rows := transposeRows n 0 A.rows
  length_rows := length_transposeRows n 0 A.rows

theorem transpose_row_lt {m n : ℕ} (A : PMat m n) (j : Fin n) :
    A.transpose.row j < 2 ^ m := by
  rw [transpose, row, getD_transposeRows n 0 A.rows j.isLt, zero_add]
  have h := packColBit_lt j.val A.rows
  rwa [A.length_rows] at h

/-- Soundness of `PMat.transpose`: `A.transpose.toMatrix = A.toMatrixᵀ`. -/
theorem transpose_sound {m n : ℕ} (A : PMat m n) :
    A.transpose.toMatrix = A.toMatrixᵀ := by
  ext j i
  have hi : i.val < A.rows.length := by rw [A.length_rows]; exact i.isLt
  simp only [toMatrix_apply, transpose, row, getD_transposeRows n 0 A.rows j.isLt, zero_add,
    Matrix.transpose_apply]
  rw [bitAt, testBit_packColBit j.val A.rows i.val hi]
  rfl

/-- Packed matrix multiplication `A * B`, implemented as `A.mulTranspose B.transpose`. -/
def mul {m n p : ℕ} (A : PMat m n) (B : PMat n p) : PMat m p :=
  A.mulTranspose B.transpose

/-- Soundness of `PMat.mul`: `(A.mul B).toMatrix = A.toMatrix * B.toMatrix`. -/
theorem mul_sound {m n p : ℕ} (A : PMat m n) (B : PMat n p) :
    (A.mul B).toMatrix = A.toMatrix * B.toMatrix := by
  rw [mul, mulTranspose_sound, transpose_sound, Matrix.transpose_transpose]

/-- Check whether every packed row bitmask of `A` is `0`. -/
def allZero {m n : ℕ} (A : PMat m n) : Bool :=
  A.rows.all fun r => r == 0

theorem allZero_sound {m n : ℕ} {A : PMat m n} (h : A.allZero = true) :
    A.toMatrix = 0 := by
  rw [allZero, List.all_eq_true] at h
  ext i j
  have hi : i.val < A.rows.length := by rw [A.length_rows]; exact i.isLt
  have hmem : A.row i ∈ A.rows := by
    rw [row, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hr0 : A.row i = 0 := beq_iff_eq.1 (h (A.row i) hmem)
  simp [toMatrix_apply, hr0]

/-- Check whether a list of row bitmasks equals `1 <<< idx, 1 <<< (idx + 1), …`. -/
def isIdRows : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, r :: rs => (r == (1 <<< idx)) && isIdRows (idx + 1) rs

theorem isIdRows_sound :
    ∀ (idx : ℕ) (rs : List ℕ), isIdRows idx rs = true →
      ∀ t, t < rs.length → rs.getD t 0 = 1 <<< (idx + t)
  | _, [], _, _, ht => absurd ht (Nat.not_lt_zero _)
  | idx, r :: rs, h, t, ht => by
    simp only [isIdRows, Bool.and_eq_true, beq_iff_eq] at h
    cases t with
    | zero => simpa using h.1
    | succ t' =>
      simp only [List.getD_cons_succ]
      rw [isIdRows_sound (idx + 1) rs h.2 t' (Nat.lt_of_succ_lt_succ ht)]
      congr 1
      omega

/-- Check whether a square packed matrix `A : PMat r r` equals the `r × r` identity matrix. -/
def isIdentity {r : ℕ} (A : PMat r r) : Bool :=
  isIdRows 0 A.rows

theorem isIdentity_sound {r : ℕ} {A : PMat r r} (h : A.isIdentity = true) :
    A.toMatrix = 1 := by
  ext i j
  have hi : i.val < A.rows.length := by rw [A.length_rows]; exact i.isLt
  have hr : A.row i = 1 <<< i.val := by
    simpa [row] using isIdRows_sound 0 A.rows h i.val hi
  simp only [toMatrix_apply, hr, bitAt_shiftLeft_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    simp [hij, hne]

/-- Convert a pair of packed matrices `(H, L)` into a binary distance problem `DistProblem`. -/
def toDistProblem {m l n : ℕ} (H : PMat m n) (L : PMat l n) :
    DistProblem (Fin m) (Fin l) (Fin n) where
  H := H.toMatrix
  L := L.toMatrix

end PMat

/-! ### Fast executable matrix-entry agreement checker -/

/-- Check that bit `j` of row `r` equals `f i j` for all `j ∈ {j₀, …, j₀ + rem - 1}`. -/
def checkRowEntries (f : ℕ → ℕ → Bool) (i r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, j₀ => (r.testBit j₀ == f i j₀) && checkRowEntries f i r rem (j₀ + 1)

theorem checkRowEntries_sound (f : ℕ → ℕ → Bool) (i r : ℕ) :
    ∀ (rem j₀ : ℕ), checkRowEntries f i r rem j₀ = true →
      ∀ t, t < rem → r.testBit (j₀ + t) = f i (j₀ + t)
  | 0, _, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | rem + 1, j₀, h, t, ht => by
    simp only [checkRowEntries, Bool.and_eq_true, beq_iff_eq] at h
    cases t with
    | zero => simpa using h.1
    | succ t' =>
      have ih := checkRowEntries_sound f i r rem (j₀ + 1) h.2 t' (Nat.lt_of_succ_lt_succ ht)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

/-- Check that all rows of `rs` agree entrywise with `f : ℕ → ℕ → Bool` on `n` columns. -/
def checkRowsEntries (f : ℕ → ℕ → Bool) (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i₀, r :: rs => checkRowEntries f i₀ r n 0 && checkRowsEntries f n (i₀ + 1) rs

theorem checkRowsEntries_sound (f : ℕ → ℕ → Bool) (n : ℕ) :
    ∀ (i₀ : ℕ) (rs : List ℕ), checkRowsEntries f n i₀ rs = true →
      ∀ (t : ℕ), t < rs.length → ∀ (j : ℕ), j < n →
        (rs.getD t 0).testBit j = f (i₀ + t) j
  | _, [], _, _, ht, _, _ => absurd ht (Nat.not_lt_zero _)
  | i₀, r :: rs, h, t, ht, j, hj => by
    simp only [checkRowsEntries, Bool.and_eq_true] at h
    cases t with
    | zero =>
      simpa using checkRowEntries_sound f i₀ r n 0 h.1 j hj
    | succ t' =>
      simp only [List.getD_cons_succ]
      have ih := checkRowsEntries_sound f n (i₀ + 1) rs h.2 t' (Nat.lt_of_succ_lt_succ ht) j hj
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

/-- Fast kernel checker verifying that `A : PMat m n` agrees entrywise with a boolean oracle
`f : ℕ → ℕ → Bool`. -/
def checkEntries {m n : ℕ} (f : ℕ → ℕ → Bool) (A : PMat m n) : Bool :=
  checkRowsEntries f n 0 A.rows

theorem checkEntries_sound {m n : ℕ} {f : ℕ → ℕ → Bool} {A : PMat m n}
    (h : checkEntries f A = true) (i : Fin m) (j : Fin n) :
    (if f i.val j.val then (1 : F2) else 0) = A.toMatrix i j := by
  have hi : i.val < A.rows.length := by rw [A.length_rows]; exact i.isLt
  have hbit := checkRowsEntries_sound f n 0 A.rows h i.val hi j.val j.isLt
  simp only [Nat.zero_add] at hbit
  simp only [PMat.toMatrix_apply, PMat.row, bitAt, hbit]

/-! ## Part 2: Kernel-Sound Executable Certificate Checkers (Formats 1–6) -/

/-- Row space of a binary matrix `H`, defined as `LinearCode.ofGenerator H`. -/
abbrev rowSpace {κ ι : Type*} (H : Matrix κ ι F2) : LinearCode F2 ι :=
  LinearCode.ofGenerator H

/-! ### Format 1: Rank lower bound (`RankCert`, `checkRankLower`) -/

/-- Format 1 certificate (`RankCert`): witnesses `r ≤ H.toMatrix.rank` via `r` selected row
indices `rowSel` (each `< m`) and a right-inverse witness `rightInv : PMat r n` whose rows satisfy
`H_sub * rightInvᵀ = I_r`. -/
structure RankCert (m n r : ℕ) where
  /-- Indices of `r` linearly independent rows of `H`. -/
  rowSel : List ℕ
  /-- Length invariant `rowSel.length = r`. -/
  length_rowSel : rowSel.length = r
  /-- Right-inverse witness whose `r` rows pair with the selected rows of `H` to `I_r`. -/
  rightInv : PMat r n

/-- Extract the rows of `Hrows` indexed by `sel`. -/
def selectRows (Hrows : List ℕ) (sel : List ℕ) : List ℕ :=
  sel.map fun i => Hrows.getD i 0

/-- Format 1 checker (`checkRankLower`): verifies that `sel` selects `r` in-bounds rows of `H`
whose inner products with the `r` rows of `R` form the `r × r` identity matrix `I_r`. -/
def checkRankLower {m n r : ℕ} (H : PMat m n) (sel : List ℕ) (R : PMat r n) : Bool :=
  (sel.length == r) &&
    sel.all (fun i => decide (i < m)) &&
    PMat.isIdRows 0 ((selectRows H.rows sel).map fun row => PMat.mulVecRows n R.rows row)

/-- Executable check for a bundled `RankCert`. -/
def RankCert.check {m n r : ℕ} (H : PMat m n) (cert : RankCert m n r) : Bool :=
  checkRankLower H cert.rowSel cert.rightInv

/-- Soundness of Format 1 (`checkRankLower`): if `checkRankLower H sel R = true`, then
`sel.length ≤ H.toMatrix.rank`. -/
theorem checkRankLower_sound {m n r : ℕ} {H : PMat m n} {sel : List ℕ} {R : PMat r n}
    (h : checkRankLower H sel R = true) :
    sel.length ≤ H.toMatrix.rank := by
  simp only [checkRankLower, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlen, hbounds⟩, hid⟩
  have hlt : ∀ k : Fin r, sel.getD k.val 0 < m := fun k => by
    have hk : k.val < sel.length := hlen ▸ k.isLt
    have hmem : sel.getD k.val 0 ∈ sel := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    exact hbounds _ hmem
  let f : Fin r → Fin m := fun k => ⟨sel.getD k.val 0, hlt k⟩
  let Hsub : Matrix (Fin r) (Fin n) F2 := H.toMatrix.submatrix f id
  have hmul : Hsub * R.toMatrixᵀ = 1 := by
    let P : PMat r n := ⟨selectRows H.rows sel, by simp [selectRows, hlen]⟩
    have hPeq : P.toMatrix = Hsub := by
      ext k j
      have hk : k.val < sel.length := hlen ▸ k.isLt
      simp only [PMat.toMatrix_apply, P, PMat.row, selectRows, Hsub, Matrix.submatrix_apply, id_eq,
        f]
      rw [PMat.getD_map_of_lt _ _ 0 0 hk]
    have hPid : (P.mulTranspose R).isIdentity = true := hid
    have h1 := PMat.isIdentity_sound hPid
    rw [PMat.mulTranspose_sound, hPeq] at h1
    exact h1
  have hr : Hsub.rank = r := by
    simpa [Fintype.card_fin] using Matrix.rank_eq_card_of_mul_eq_one hmul
  rw [hlen, ← hr]
  exact Matrix.rank_submatrix_le H.toMatrix f id

theorem checkRankLower_sound_r {m n r : ℕ} {H : PMat m n} {sel : List ℕ} {R : PMat r n}
    (h : checkRankLower H sel R = true) :
    r ≤ H.toMatrix.rank := by
  have hlen : sel.length = r := by
    simp only [checkRankLower, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  rw [← hlen]
  exact checkRankLower_sound h

theorem RankCert.sound {m n r : ℕ} {H : PMat m n} {cert : RankCert m n r}
    (h : cert.check H = true) :
    r ≤ H.toMatrix.rank :=
  checkRankLower_sound_r h

/-- Convenience full-row-rank check: verifies `H * Rᵀ = I_m` directly without a row selector. -/
def checkFullRowRank {m n : ℕ} (H : PMat m n) (R : PMat m n) : Bool :=
  (H.mulTranspose R).isIdentity

theorem checkFullRowRank_sound {m n : ℕ} {H : PMat m n} {R : PMat m n}
    (h : checkFullRowRank H R = true) :
    H.toMatrix.rank = m := by
  have h1 : H.toMatrix * R.toMatrixᵀ = 1 := by
    rw [← PMat.mulTranspose_sound]
    exact PMat.isIdentity_sound h
  simpa [Fintype.card_fin] using Matrix.rank_eq_card_of_mul_eq_one h1

/-! ### Format 2: Kernel basis (`KernelCert`, `checkKernelBasis`) -/

/-- Format 2 certificate (`KernelCert`): witnesses `k` linearly independent vectors in
`ker H.toMatrix` via `basis : PMat k n` and dual pivot witness `dual : PMat k n` satisfying
`H * basisᵀ = 0` and `basis * dualᵀ = I_k`. -/
structure KernelCert (n k : ℕ) where
  /-- Candidate kernel basis vectors (stored as rows). -/
  basis : PMat k n
  /-- Dual pivot witness matrix certifying `basis * dualᵀ = I_k`. -/
  dual : PMat k n

/-- Format 2 checker (`checkKernelBasis`): verifies `H * Kᵀ = 0` and `K * Dᵀ = I_k`. -/
def checkKernelBasis {m n k : ℕ} (H : PMat m n) (K D : PMat k n) : Bool :=
  (H.mulTranspose K).allZero && (K.mulTranspose D).isIdentity

/-- Executable check for a bundled `KernelCert`. -/
def KernelCert.check {m n k : ℕ} (H : PMat m n) (cert : KernelCert n k) : Bool :=
  checkKernelBasis H cert.basis cert.dual

/-- Soundness of Format 2 (`checkKernelBasis`): every row of `K` lies in `ker H.toMatrix`, the
rows of `K` are linearly independent, `k ≤ finrank (ker H.toMatrix)`, and
`H.toMatrix.rank + k ≤ n`. -/
theorem checkKernelBasis_sound {m n k : ℕ} {H : PMat m n} {K D : PMat k n}
    (h : checkKernelBasis H K D = true) :
    (∀ i : Fin k, K.toMatrix.row i ∈ LinearMap.ker H.toMatrix.mulVecLin) ∧
      LinearIndependent F2 K.toMatrix.row ∧
      k ≤ Module.finrank F2 (LinearMap.ker H.toMatrix.mulVecLin) ∧
      H.toMatrix.rank + k ≤ n := by
  simp only [checkKernelBasis, Bool.and_eq_true] at h
  have hHK : H.toMatrix * K.toMatrixᵀ = 0 := by
    rw [← PMat.mulTranspose_sound]
    exact PMat.allZero_sound h.1
  have hKD : K.toMatrix * D.toMatrixᵀ = 1 := by
    rw [← PMat.mulTranspose_sound]
    exact PMat.isIdentity_sound h.2
  have hle : LinearCode.ofGenerator K.toMatrix ≤ LinearCode.ofCheck H.toMatrix :=
    LinearCode.ofGenerator_le_ofCheck_iff.2 hHK
  have hmem : ∀ i : Fin k, K.toMatrix.row i ∈ LinearMap.ker H.toMatrix.mulVecLin :=
    fun i => hle (LinearCode.row_mem_ofGenerator K.toMatrix i)
  have hli : LinearIndependent F2 K.toMatrix.row :=
    Matrix.linearIndependent_row_of_mul_eq_one hKD
  have hfinK : Module.finrank F2 (LinearCode.ofGenerator K.toMatrix) = k := by
    simpa [Fintype.card_fin] using LinearCode.finrank_ofGenerator_of_mul_eq_one hKD
  have hker : k ≤ Module.finrank F2 (LinearMap.ker H.toMatrix.mulVecLin) := by
    rw [← hfinK]
    exact Submodule.finrank_mono hle
  have hnull := Matrix.finrank_ker_mulVecLin_add_rank H.toMatrix
  rw [Fintype.card_fin] at hnull
  exact ⟨hmem, hli, hker, by omega⟩

theorem KernelCert.sound {m n k : ℕ} {H : PMat m n} {cert : KernelCert n k}
    (h : cert.check H = true) :
    (∀ i : Fin k, cert.basis.toMatrix.row i ∈ LinearMap.ker H.toMatrix.mulVecLin) ∧
      LinearIndependent F2 cert.basis.toMatrix.row ∧
      k ≤ Module.finrank F2 (LinearMap.ker H.toMatrix.mulVecLin) ∧
      H.toMatrix.rank + k ≤ n :=
  checkKernelBasis_sound h

/-- Combining Format 1 (`checkRankLower`) and Format 2 (`checkKernelBasis`) with `r + k = n`
certifies exact rank `r`, exact kernel dimension `k`, and exact equality
`ofGenerator K = ofCheck H`. -/
theorem exact_rank_and_kernel_of_certs {m n r k : ℕ} {H : PMat m n}
    {sel : List ℕ} {R : PMat r n} {K D : PMat k n} (hrk : r + k = n)
    (hRank : checkRankLower H sel R = true) (hKer : checkKernelBasis H K D = true) :
    H.toMatrix.rank = r ∧
      Module.finrank F2 (LinearMap.ker H.toMatrix.mulVecLin) = k ∧
      LinearCode.ofGenerator K.toMatrix = LinearCode.ofCheck H.toMatrix := by
  have hr_ge : r ≤ H.toMatrix.rank := checkRankLower_sound_r hRank
  obtain ⟨_, _, hk_le, hrk_le⟩ := checkKernelBasis_sound hKer
  have hnull := Matrix.finrank_ker_mulVecLin_add_rank H.toMatrix
  rw [Fintype.card_fin] at hnull
  have hr_eq : H.toMatrix.rank = r := by omega
  have hk_eq : Module.finrank F2 (LinearMap.ker H.toMatrix.mulVecLin) = k := by omega
  simp only [checkKernelBasis, Bool.and_eq_true] at hKer
  have hHK : H.toMatrix * K.toMatrixᵀ = 0 := by
    rw [← PMat.mulTranspose_sound]
    exact PMat.allZero_sound hKer.1
  have hKD : K.toMatrix * D.toMatrixᵀ = 1 := by
    rw [← PMat.mulTranspose_sound]
    exact PMat.isIdentity_sound hKer.2
  have hfinK : Module.finrank F2 (LinearCode.ofGenerator K.toMatrix) = k := by
    simpa [Fintype.card_fin] using LinearCode.finrank_ofGenerator_of_mul_eq_one hKD
  have hEq : LinearCode.ofGenerator K.toMatrix = LinearCode.ofCheck H.toMatrix :=
    Submodule.eq_of_le_of_finrank_eq (LinearCode.ofGenerator_le_ofCheck_iff.2 hHK)
      (by rw [hfinK, LinearCode.ofCheck, hk_eq])
  exact ⟨hr_eq, hk_eq, hEq⟩

/-! ### Format 3: CSS / chain-complex orthogonality (`CSSCert`, `checkCSS`) -/

/-- Format 3 certificate (`CSSCert`): packages a packed CSS check pair `(HX, HZ)` for direct
orthogonality checking (`HX * HZᵀ = 0`). -/
structure CSSCert (mX mZ n : ℕ) where
  /-- Packed `X`-check matrix. -/
  HX : PMat mX n
  /-- Packed `Z`-check matrix. -/
  HZ : PMat mZ n

/-- Format 3 checker (`checkCSS`): verifies `HX * HZᵀ = 0` via packed row-row dot products. -/
def checkCSS {mX mZ n : ℕ} (HX : PMat mX n) (HZ : PMat mZ n) : Bool :=
  (HX.mulTranspose HZ).allZero

/-- Executable check for a bundled `CSSCert`. -/
def CSSCert.check {mX mZ n : ℕ} (cert : CSSCert mX mZ n) : Bool :=
  checkCSS cert.HX cert.HZ

/-- Soundness of Format 3 (`checkCSS`): `HX.toMatrix * HZ.toMatrixᵀ = 0`. -/
theorem checkCSS_sound {mX mZ n : ℕ} {HX : PMat mX n} {HZ : PMat mZ n}
    (h : checkCSS HX HZ = true) :
    HX.toMatrix * HZ.toMatrixᵀ = 0 := by
  rw [← PMat.mulTranspose_sound]
  exact PMat.allZero_sound h

theorem CSSCert.sound {mX mZ n : ℕ} {cert : CSSCert mX mZ n} (h : cert.check = true) :
    cert.HX.toMatrix * cert.HZ.toMatrixᵀ = 0 :=
  checkCSS_sound h

/-! ### Format 4: Non-membership in row space (`NotInSpanCert`, `checkNotInSpan`) -/

/-- Format 4 certificate (`NotInSpanCert`): dual witness bitmask `dual` proving a vector does not
belong to `rowSpace H.toMatrix` via `H *ᵥ dual = 0` and `v ⬝ᵥ dual = 1`. -/
structure NotInSpanCert where
  /-- Dual witness bitmask `w` satisfying `H *ᵥ w = 0` and `v ⬝ᵥ w = 1`. -/
  dual : ℕ

/-- Format 4 checker (`checkNotInSpan`): verifies `H *ᵥ w = 0` and `v ⬝ᵥ w = 1`. -/
def checkNotInSpan {m n : ℕ} (H : PMat m n) (v w : ℕ) : Bool :=
  (H.mulVecNat w == 0) && dotNat n v w

/-- Executable check for a bundled `NotInSpanCert`. -/
def NotInSpanCert.check {m n : ℕ} (H : PMat m n) (v : ℕ) (cert : NotInSpanCert) : Bool :=
  checkNotInSpan H v cert.dual

/-- Soundness of Format 4 (`checkNotInSpan`): `vecOfMask n v ∉ rowSpace H.toMatrix`. -/
theorem checkNotInSpan_sound {m n : ℕ} {H : PMat m n} {v w : ℕ}
    (h : checkNotInSpan H v w = true) :
    (fun j : Fin n => bitAt v j.val) ∉ rowSpace H.toMatrix := by
  simp only [checkNotInSpan, Bool.and_eq_true, beq_iff_eq] at h
  have hHw : H.toMatrix *ᵥ vecOfMask n w = 0 := (H.mulVecNat_eq_zero_iff w).1 h.1
  have hw_dual : vecOfMask n w ∈ (rowSpace H.toMatrix).dual := by
    rw [rowSpace, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hHw
  have hdot : (fun j : Fin n => bitAt v j.val) ⬝ᵥ vecOfMask n w = 1 := by
    have hd := dotNat_eq_dotProduct n v w
    rw [h.2] at hd
    exact hd.symm
  intro hmem
  have h0 : (fun j : Fin n => bitAt v j.val) ⬝ᵥ vecOfMask n w = 0 :=
    LinearCode.mem_dual.1 hw_dual _ hmem
  rw [hdot] at h0
  exact one_ne_zero h0

theorem NotInSpanCert.sound {m n : ℕ} {H : PMat m n} {v : ℕ} {cert : NotInSpanCert}
    (h : cert.check H v = true) :
    vecOfMask n v ∉ rowSpace H.toMatrix :=
  checkNotInSpan_sound h

/-! ### Format 5: Logical-weight upper bound (`UpperBoundCert`, `checkUpperBound`) -/

/-- Format 5 certificate (`UpperBoundCert`): explicit logical operator / fault bitmask `witness`
certifying `∃ f, P.IsLogical f ∧ hammingNorm f ≤ d`. -/
structure UpperBoundCert where
  /-- Bitmask of the logical operator / undetectable logical fault witness. -/
  witness : ℕ

/-- Format 5 checker (`checkUpperBound`): verifies `H *ᵥ v = 0`, `L *ᵥ v ≠ 0`, and
`popcountNat n v ≤ d`. -/
def checkUpperBound {m l n : ℕ} (H : PMat m n) (L : PMat l n) (v d : ℕ) : Bool :=
  (H.mulVecNat v == 0) && (L.mulVecNat v != 0) && decide (popcountNat n v ≤ d)

/-- Executable check for a bundled `UpperBoundCert`. -/
def UpperBoundCert.check {m l n : ℕ} (H : PMat m n) (L : PMat l n) (d : ℕ)
    (cert : UpperBoundCert) : Bool :=
  checkUpperBound H L cert.witness d

/-- Soundness of Format 5 (`checkUpperBound`): exhibits a nontrivial logical vector `f` of
`PMat.toDistProblem H L` with `hammingNorm f ≤ d`. -/
theorem checkUpperBound_sound {m l n : ℕ} {H : PMat m n} {L : PMat l n} {v d : ℕ}
    (h : checkUpperBound H L v d = true) :
    ∃ f : Fin n → F2, (PMat.toDistProblem H L).IsLogical f ∧ hammingNorm f ≤ d := by
  simp only [checkUpperBound, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ⟨⟨hH, hL⟩, hwt⟩
  refine ⟨vecOfMask n v, ⟨(H.mulVecNat_eq_zero_iff v).1 hH, ?_⟩, ?_⟩
  · intro hL0
    exact hL ((L.mulVecNat_eq_zero_iff v).2 hL0)
  · have hpc := popcountNat_eq_hammingNorm n v
    rw [hpc] at hwt
    exact hwt

theorem UpperBoundCert.sound {m l n : ℕ} {H : PMat m n} {L : PMat l n} {d : ℕ}
    {cert : UpperBoundCert} (h : cert.check H L d = true) :
    ∃ f : Fin n → F2, (PMat.toDistProblem H L).IsLogical f ∧ hammingNorm f ≤ d :=
  checkUpperBound_sound h

/-! ### Format 6: Distance lower bound (`LowerBoundCert`, `checkAllWeightLt`, `checkDistLower`,
`checkDistLowerFromKernel`) -/

/-- Recursive subset-weight enumerator testing `pred` on all bitmasks obtained from `acc` by
setting at most `maxW` bits in `{idx, …, idx + rem - 1}`, short-circuiting immediately when
`maxW = 0`. -/
def checkAllWeightLeAux (pred : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, 0, acc => pred acc
  | 0, _, _, acc => pred acc
  | rem + 1, idx, w + 1, acc =>
    checkAllWeightLeAux pred rem (idx + 1) (w + 1) acc &&
      checkAllWeightLeAux pred rem (idx + 1) w (acc ||| (1 <<< idx))

/-- Enumerate all `n`-bit masks `v < 2 ^ n` with Hamming weight strictly less than `d`, visiting
only `∑ j < d, n.choose j` bitmasks. -/
def checkAllWeightLt (n d : ℕ) (pred : ℕ → Bool) : Bool :=
  match d with
  | 0 => true
  | w + 1 => checkAllWeightLeAux pred n 0 w 0

private theorem card_filter_testBit_succ (v idx rem : ℕ) :
    (Finset.univ.filter fun t : Fin (rem + 1) => v.testBit (idx + t.val) = true).card =
      (if v.testBit idx = true then 1 else 0) +
        (Finset.univ.filter fun t : Fin rem => v.testBit (idx + 1 + t.val) = true).card := by
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.val_zero, add_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : idx + (t.val + 1) = idx + 1 + t.val := by omega
  simp only [h]

private theorem checkAllWeightLeAux_sound (pred : ℕ → Bool) :
    ∀ (rem idx maxW acc : ℕ), checkAllWeightLeAux pred rem idx maxW acc = true →
      (∀ j, idx ≤ j → acc.testBit j = false) →
      ∀ v : ℕ,
        (∀ j, j < idx → v.testBit j = acc.testBit j) →
        (∀ j, idx + rem ≤ j → v.testBit j = false) →
        (Finset.univ.filter fun t : Fin rem => v.testBit (idx + t.val) = true).card ≤ maxW →
        pred v = true
  | rem, idx, 0, acc, h, hacc, v, hlo, hhi, hcard => by
    simp only [checkAllWeightLeAux] at h
    have hv_eq : v = acc := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj1 : j < idx
      · exact hlo j hj1
      · by_cases hj2 : j < idx + rem
        · have h0 : (Finset.univ.filter fun t : Fin rem =>
              v.testBit (idx + t.val) = true) = ∅ :=
            Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
          have hfalse : v.testBit j = false := by
            by_contra hne
            have htrue : v.testBit j = true := by
              cases hb : v.testBit j <;> simp [hb] at hne ⊢
            have hmem : (⟨j - idx, by omega⟩ : Fin rem) ∈
                Finset.univ.filter (fun t : Fin rem => v.testBit (idx + t.val) = true) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : idx + (j - idx) = j := by omega
              rwa [heq]
            rw [h0] at hmem
            exact Finset.notMem_empty _ hmem
          rw [hfalse, hacc j (by omega)]
        · rw [hhi j (by omega), hacc j (by omega)]
    rwa [hv_eq]
  | 0, idx, w + 1, acc, h, hacc, v, hlo, hhi, _ => by
    simp only [checkAllWeightLeAux] at h
    have hv_eq : v = acc := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < idx
      · exact hlo j hj
      · rw [hhi j (by omega), hacc j (by omega)]
    rwa [hv_eq]
  | rem + 1, idx, w + 1, acc, h, hacc, v, hlo, hhi, hcard => by
    simp only [checkAllWeightLeAux, Bool.and_eq_true] at h
    rw [card_filter_testBit_succ] at hcard
    cases hbit : v.testBit idx
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, zero_add] at hcard
      refine checkAllWeightLeAux_sound pred rem (idx + 1) (w + 1) acc h.1
        (fun j hj => hacc j (by omega)) v ?_ ?_ hcard
      · intro j hj
        by_cases hj' : j < idx
        · exact hlo j hj'
        · have heq : j = idx := by omega
          subst heq
          rw [hbit, hacc j le_rfl]
      · intro j hj
        exact hhi j (by omega)
    · simp only [hbit, ↓reduceIte] at hcard
      have h1 : (1 <<< idx : ℕ) = 2 ^ idx := by rw [Nat.shiftLeft_eq, one_mul]
      refine checkAllWeightLeAux_sound pred rem (idx + 1) w (acc ||| (1 <<< idx)) h.2 ?_ v ?_ ?_
        (by omega)
      · intro j hj
        rw [Nat.testBit_or, hacc j (by omega), h1, Nat.testBit_two_pow]
        have hne : idx ≠ j := by omega
        simp [hne]
      · intro j hj
        rw [Nat.testBit_or, h1, Nat.testBit_two_pow]
        by_cases hj' : j < idx
        · have hne : idx ≠ j := by omega
          simp [hne, hlo j hj']
        · have heq : j = idx := by omega
          subst heq
          simp [hbit]
      · intro j hj
        exact hhi j (by omega)

/-- Soundness of `checkAllWeightLt`: if `checkAllWeightLt n d pred = true`, then `pred v = true`
for every `v < 2 ^ n` with `popcountNat n v < d`. -/
theorem checkAllWeightLt_sound {n d : ℕ} {pred : ℕ → Bool}
    (h : checkAllWeightLt n d pred = true) {v : ℕ} (hv : v < 2 ^ n) (hw : popcountNat n v < d) :
    pred v = true := by
  cases d with
  | zero => exact absurd hw (Nat.not_lt_zero _)
  | succ w =>
    simp only [checkAllWeightLt] at h
    refine checkAllWeightLeAux_sound pred n 0 w 0 h (fun _ _ => Nat.zero_testBit _) v
      (fun _ hj => absurd hj (Nat.not_lt_zero _)) ?_ ?_
    · intro j hj
      have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv hle)
    · have hcard : (Finset.univ.filter fun t : Fin n => v.testBit (0 + t.val) = true).card =
          popcountNat n v := by
        rw [popcountNat_eq_hammingNorm, hammingNorm]
        congr 1
        ext t
        simp [bitAt_ne_zero_iff]
      rw [hcard]
      exact Nat.lt_succ_iff.1 hw

/-- Direct mask-based Format 6 checker built on `checkAllWeightLt` and `PMat.mulVecNat`. -/
def checkDistLowerMask {m l n : ℕ} (H : PMat m n) (L : PMat l n) (d : ℕ) : Bool :=
  checkAllWeightLt n d fun v => (H.mulVecNat v != 0) || (L.mulVecNat v == 0)

/-- Soundness of `checkDistLowerMask`: certifies `(PMat.toDistProblem H L).DistGE d`. -/
theorem checkDistLowerMask_sound {m l n d : ℕ} {H : PMat m n} {L : PMat l n}
    (h : checkDistLowerMask H L d = true) :
    (PMat.toDistProblem H L).DistGE d := by
  intro f ⟨hH, hL⟩
  by_contra hlt
  have hw : popcountNat n (maskOfVec f) < d := by
    rw [popcountNat_eq_hammingNorm]
    have hvec : (fun j : Fin n => bitAt (maskOfVec f) j.val) = f := vecOfMask_maskOfVec f
    rw [hvec]
    exact Nat.lt_of_not_ge hlt
  have hok := checkAllWeightLt_sound h (maskOfVec_lt f) hw
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hok
  have hH0 : H.mulVecNat (maskOfVec f) = 0 :=
    (H.mulVecNat_eq_zero_iff (maskOfVec f)).2 (by rw [vecOfMask_maskOfVec]; exact hH)
  rcases hok with hne | hL0
  · exact hne hH0
  · have hL0' := (L.mulVecNat_eq_zero_iff (maskOfVec f)).1 hL0
    rw [vecOfMask_maskOfVec] at hL0'
    exact hL hL0'

/-- Fast column-XOR depth-first checker over supports of weight at most `maxW` on column pairs
`(hCol, lCol)` of `(Hᵀ, Lᵀ)`, updating packed syndromes in `O(1)` via two native `Nat.xor`s and
short-circuiting immediately at `maxW = 0`. -/
def checkDistColsAux : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | _, 0, synH, synL => (synH != 0) || (synL == 0)
  | [], _, synH, synL => (synH != 0) || (synL == 0)
  | (hc, lc) :: cs, w + 1, synH, synL =>
    checkDistColsAux cs (w + 1) synH synL &&
      checkDistColsAux cs w (synH ^^^ hc) (synL ^^^ lc)

/-- Format 6 checker (`checkDistLower`): certifies `(PMat.toDistProblem H L).DistGE d` in
`∑ j < d, n.choose j` steps with `O(1)` column-XOR syndrome accumulation per node. -/
def checkDistLower {m l n : ℕ} (H : PMat m n) (L : PMat l n) (d : ℕ) : Bool :=
  match d with
  | 0 => true
  | w + 1 => checkDistColsAux (List.zip H.transpose.rows L.transpose.rows) w 0 0

/-- Packed syndrome accumulated along a binary vector `f` over column pairs `cols`. -/
private def xorCols : (cols : List (ℕ × ℕ)) → (Fin cols.length → F2) → ℕ × ℕ
  | [], _ => (0, 0)
  | (hc, lc) :: cs, f =>
    let p := xorCols cs fun i => f i.succ
    if f 0 = 0 then p else (p.1 ^^^ hc, p.2 ^^^ lc)

private theorem xorCols_zero : ∀ cols : List (ℕ × ℕ), xorCols cols 0 = (0, 0)
  | [] => rfl
  | (_, _) :: cs => by
    have h := xorCols_zero cs
    simp only [xorCols, Pi.zero_apply, ↓reduceIte]
    exact h

private theorem checkDistColsAux_sound :
    ∀ (cols : List (ℕ × ℕ)) (maxW synH synL : ℕ),
      checkDistColsAux cols maxW synH synL = true →
      ∀ f : Fin cols.length → F2, hammingNorm f ≤ maxW →
        synH ^^^ (xorCols cols f).1 ≠ 0 ∨ synL ^^^ (xorCols cols f).2 = 0
  | cols, 0, synH, synL, h, f, hf => by
    simp only [checkDistColsAux, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    have hf0 : f = 0 := hammingNorm_eq_zero.1 (Nat.eq_zero_of_le_zero hf)
    subst hf0
    simpa [xorCols_zero] using h
  | [], w + 1, synH, synL, h, f, _ => by
    simp only [checkDistColsAux, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    simpa [xorCols] using h
  | (hc, lc) :: cs, w + 1, synH, synL, h, f, hf => by
    simp only [checkDistColsAux, Bool.and_eq_true] at h
    rw [hammingNorm_fin_succ] at hf
    by_cases hf0 : f 0 = 0
    · simp only [hf0, ↓reduceIte, zero_add] at hf
      have ih := checkDistColsAux_sound cs (w + 1) synH synL h.1 (fun i => f i.succ) hf
      simpa [xorCols, hf0] using ih
    · simp only [hf0, ↓reduceIte] at hf
      have ih := checkDistColsAux_sound cs w (synH ^^^ hc) (synL ^^^ lc) h.2
        (fun i => f i.succ) (by omega)
      have h1 : (synH ^^^ hc) ^^^ (xorCols cs fun i => f i.succ).1 =
          synH ^^^ ((xorCols cs fun i => f i.succ).1 ^^^ hc) := by
        rw [Nat.xor_assoc, Nat.xor_comm hc]
      have h2 : (synL ^^^ lc) ^^^ (xorCols cs fun i => f i.succ).2 =
          synL ^^^ ((xorCols cs fun i => f i.succ).2 ^^^ lc) := by
        rw [Nat.xor_assoc, Nat.xor_comm lc]
      rw [h1, h2] at ih
      simpa [xorCols, hf0] using ih

private theorem xorCols_fst_lt (m : ℕ) :
    ∀ (cols : List (ℕ × ℕ)) (f : Fin cols.length → F2),
      (∀ p ∈ cols, p.1 < 2 ^ m) → (xorCols cols f).1 < 2 ^ m
  | [], _, _ => by simp [xorCols]
  | (hc, lc) :: cs, f, hlt => by
    have hhc : hc < 2 ^ m := hlt (hc, lc) List.mem_cons_self
    have hcs : (xorCols cs fun i => f i.succ).1 < 2 ^ m :=
      xorCols_fst_lt m cs (fun i => f i.succ) fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    simp only [xorCols]
    split_ifs
    · exact hcs
    · exact Nat.xor_lt_two_pow hcs hhc

private theorem bitAt_xorCols_fst (i : ℕ) :
    ∀ (cols : List (ℕ × ℕ)) (f : Fin cols.length → F2),
      bitAt (xorCols cols f).1 i =
        ∑ j : Fin cols.length, bitAt (cols.getD j.val (0, 0)).1 i * f j
  | [], _ => by simp [xorCols]
  | (hc, lc) :: cs, f => by
    change _ = ∑ j : Fin (cs.length + 1), bitAt (((hc, lc) :: cs).getD j.val (0, 0)).1 i * f j
    rw [Fin.sum_univ_succ]
    simp only [xorCols, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
    by_cases hf0 : f 0 = 0
    · simp only [hf0, ↓reduceIte, mul_zero, zero_add]
      exact bitAt_xorCols_fst i cs (fun j => f j.succ)
    · have hf1 : f 0 = 1 := F2.eq_one_of_ne_zero hf0
      simp only [hf1, one_ne_zero, ↓reduceIte, mul_one]
      rw [bitAt_xor, bitAt_xorCols_fst i cs (fun j => f j.succ), add_comm]

private theorem bitAt_xorCols_snd (o : ℕ) :
    ∀ (cols : List (ℕ × ℕ)) (f : Fin cols.length → F2),
      bitAt (xorCols cols f).2 o =
        ∑ j : Fin cols.length, bitAt (cols.getD j.val (0, 0)).2 o * f j
  | [], _ => by simp [xorCols]
  | (hc, lc) :: cs, f => by
    change _ = ∑ j : Fin (cs.length + 1), bitAt (((hc, lc) :: cs).getD j.val (0, 0)).2 o * f j
    rw [Fin.sum_univ_succ]
    simp only [xorCols, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
    by_cases hf0 : f 0 = 0
    · simp only [hf0, ↓reduceIte, mul_zero, zero_add]
      exact bitAt_xorCols_snd o cs (fun j => f j.succ)
    · have hf1 : f 0 = 1 := F2.eq_one_of_ne_zero hf0
      simp only [hf1, one_ne_zero, ↓reduceIte, mul_one]
      rw [bitAt_xor, bitAt_xorCols_snd o cs (fun j => f j.succ), add_comm]

private theorem getD_zip_of_lt {α β : Type*} (l₁ : List α) (l₂ : List β) (d₁ : α) (d₂ : β)
    {j : ℕ} (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    (List.zip l₁ l₂).getD j (d₁, d₂) = (l₁.getD j d₁, l₂.getD j d₂) := by
  have hz : j < (List.zip l₁ l₂).length := by simp [h₁, h₂]
  rw [List.getD_eq_getElem _ _ hz, List.getElem_zip, List.getD_eq_getElem _ _ h₁,
    List.getD_eq_getElem _ _ h₂]

/-- Soundness of Format 6 (`checkDistLower`): certifies `(PMat.toDistProblem H L).DistGE d`. -/
theorem checkDistLower_sound {m l n d : ℕ} {H : PMat m n} {L : PMat l n}
    (h : checkDistLower H L d = true) :
    (PMat.toDistProblem H L).DistGE d := by
  cases d with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ w =>
    simp only [checkDistLower] at h
    set cols := List.zip H.transpose.rows L.transpose.rows with hcols_def
    have hlen : cols.length = n := by
      simp [hcols_def, H.transpose.length_rows, L.transpose.length_rows]
    let e : Fin cols.length ≃ Fin n := finCongr hlen
    intro f ⟨hH, hL⟩
    by_contra hlt
    have hw : hammingNorm (f ∘ e) ≤ w := by
      rw [hammingNorm_comp_equiv]
      omega
    have hok := checkDistColsAux_sound cols w 0 0 h (f ∘ e) hw
    simp only [Nat.zero_xor] at hok
    have hcol_getD : ∀ j : Fin cols.length,
        cols.getD j.val (0, 0) = (H.transpose.row (e j), L.transpose.row (e j)) := fun j => by
      have hj1 : j.val < H.transpose.rows.length := by
        rw [H.transpose.length_rows]; exact (e j).isLt
      have hj2 : j.val < L.transpose.rows.length := by
        rw [L.transpose.length_rows]; exact (e j).isLt
      simpa [hcols_def, PMat.row, e] using
        getD_zip_of_lt H.transpose.rows L.transpose.rows 0 0 hj1 hj2
    have hlt_fst : ∀ p ∈ cols, p.1 < 2 ^ m := fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
      have hj_eq : cols[j]'hj = cols.getD j (0, 0) := (List.getD_eq_getElem _ _ hj).symm
      rw [hj_eq, hcol_getD ⟨j, hj⟩]
      exact H.transpose_row_lt (e ⟨j, hj⟩)
    have hfst_vec : vecOfMask m (xorCols cols (f ∘ e)).1 = H.toMatrix *ᵥ f := by
      funext i
      rw [vecOfMask, bitAt_xorCols_fst]
      simp only [hcol_getD, Function.comp_apply]
      have htr : ∀ j : Fin cols.length,
          bitAt (H.transpose.row (e j)) i.val = H.toMatrix i (e j) := fun j => by
        have ht := congrFun (congrFun H.transpose_sound (e j)) i
        simpa [PMat.toMatrix_apply] using ht
      simp_rw [htr]
      exact Fintype.sum_equiv e (fun j => H.toMatrix i (e j) * f (e j))
        (fun j => H.toMatrix i j * f j) (fun _ => rfl)
    have hsnd_vec : vecOfMask l (xorCols cols (f ∘ e)).2 = L.toMatrix *ᵥ f := by
      funext o
      rw [vecOfMask, bitAt_xorCols_snd]
      simp only [hcol_getD, Function.comp_apply]
      have htr : ∀ j : Fin cols.length,
          bitAt (L.transpose.row (e j)) o.val = L.toMatrix o (e j) := fun j => by
        have ht := congrFun (congrFun L.transpose_sound (e j)) o
        simpa [PMat.toMatrix_apply] using ht
      simp_rw [htr]
      exact Fintype.sum_equiv e (fun j => L.toMatrix o (e j) * f (e j))
        (fun j => L.toMatrix o j * f j) (fun _ => rfl)
    have hsh0 : (xorCols cols (f ∘ e)).1 = 0 :=
      (vecOfMask_eq_zero_iff (xorCols_fst_lt m cols (f ∘ e) hlt_fst)).1 (hfst_vec.trans hH)
    rcases hok with hne | hsl0
    · exact hne hsh0
    · apply hL
      change L.toMatrix *ᵥ f = 0
      rw [← hsnd_vec, hsl0]
      funext o
      exact bitAt_zero o.val

/-- Enumerate all `2 ^ k` linear combinations of `(K.rows, (K.mulTranspose L).rows)` incrementally
by XORing `(vAcc, synAcc)`, checking `synAcc = 0 ∨ d ≤ popcountNat n vAcc`. -/
def checkKernelCombosAux (n d : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], vAcc, synAcc => (synAcc == 0) || decide (d ≤ popcountNat n vAcc)
  | (kv, lv) :: rest, vAcc, synAcc =>
    checkKernelCombosAux n d rest vAcc synAcc &&
      checkKernelCombosAux n d rest (vAcc ^^^ kv) (synAcc ^^^ lv)

/-- Enumerate all `2 ^ k` combinations of a kernel basis `K : PMat k n` against observable matrix
`L : PMat l n`, checking that every combination with nonzero observable syndrome has weight at
least `d`. -/
def checkKernelCombos {l n k : ℕ} (K : PMat k n) (L : PMat l n) (d : ℕ) : Bool :=
  checkKernelCombosAux n d (List.zip K.rows (K.mulTranspose L).rows) 0 0

private theorem checkKernelCombosAux_sound (n d : ℕ) :
    ∀ (pairs : List (ℕ × ℕ)) (vAcc synAcc : ℕ),
      checkKernelCombosAux n d pairs vAcc synAcc = true →
      ∀ c : Fin pairs.length → F2,
        synAcc ^^^ (xorCols pairs c).2 = 0 ∨
          d ≤ popcountNat n (vAcc ^^^ (xorCols pairs c).1)
  | [], vAcc, synAcc, h, _ => by
    simp only [checkKernelCombosAux, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simpa [xorCols] using h
  | (kv, lv) :: rest, vAcc, synAcc, h, c => by
    simp only [checkKernelCombosAux, Bool.and_eq_true] at h
    by_cases hc0 : c 0 = 0
    · have ih := checkKernelCombosAux_sound n d rest vAcc synAcc h.1 (fun i => c i.succ)
      simpa [xorCols, hc0] using ih
    · have ih := checkKernelCombosAux_sound n d rest (vAcc ^^^ kv) (synAcc ^^^ lv) h.2
        (fun i => c i.succ)
      have h1 : (vAcc ^^^ kv) ^^^ (xorCols rest fun i => c i.succ).1 =
          vAcc ^^^ ((xorCols rest fun i => c i.succ).1 ^^^ kv) := by
        rw [Nat.xor_assoc, Nat.xor_comm kv]
      have h2 : (synAcc ^^^ lv) ^^^ (xorCols rest fun i => c i.succ).2 =
          synAcc ^^^ ((xorCols rest fun i => c i.succ).2 ^^^ lv) := by
        rw [Nat.xor_assoc, Nat.xor_comm lv]
      rw [h1, h2] at ih
      simpa [xorCols, hc0] using ih

/-- Soundness of `checkKernelCombos` given that `K` generates `ker H`. -/
theorem checkKernelCombos_sound {m l n k d : ℕ} {H : PMat m n} {L : PMat l n} {K : PMat k n}
    (hker : LinearCode.ofGenerator K.toMatrix = LinearCode.ofCheck H.toMatrix)
    (h : checkKernelCombos K L d = true) :
    (PMat.toDistProblem H L).DistGE d := by
  set pairs := List.zip K.rows (K.mulTranspose L).rows with hpairs_def
  have hlen : pairs.length = k := by
    simp [hpairs_def, K.length_rows, (K.mulTranspose L).length_rows]
  let e : Fin pairs.length ≃ Fin k := finCongr hlen
  have hpair_getD : ∀ i : Fin pairs.length,
      pairs.getD i.val (0, 0) = (K.row (e i), (K.mulTranspose L).row (e i)) := fun i => by
    have hi1 : i.val < K.rows.length := by rw [K.length_rows]; exact (e i).isLt
    have hi2 : i.val < (K.mulTranspose L).rows.length := by
      rw [(K.mulTranspose L).length_rows]; exact (e i).isLt
    simpa [hpairs_def, PMat.row, e] using
      getD_zip_of_lt K.rows (K.mulTranspose L).rows 0 0 hi1 hi2
  intro f ⟨hH, hL⟩
  have hf_mem : f ∈ LinearCode.ofGenerator K.toMatrix := by
    rw [hker, LinearCode.mem_ofCheck]
    exact hH
  obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hf_mem
  have hok := checkKernelCombosAux_sound n d pairs 0 0 h (c ∘ e)
  simp only [Nat.zero_xor] at hok
  have hvec : vecOfMask n (xorCols pairs (c ∘ e)).1 = c ᵥ* K.toMatrix := by
    funext j
    rw [vecOfMask, bitAt_xorCols_fst]
    simp only [hpair_getD, Function.comp_apply, Matrix.vecMul, dotProduct]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [mul_comm]
    rfl
  have hsyn : vecOfMask l (xorCols pairs (c ∘ e)).2 = L.toMatrix *ᵥ (c ᵥ* K.toMatrix) := by
    funext o
    rw [vecOfMask, bitAt_xorCols_snd]
    simp only [hpair_getD, Function.comp_apply]
    have hKL : ∀ i : Fin pairs.length,
        bitAt ((K.mulTranspose L).row (e i)) o.val = (K.toMatrix * L.toMatrixᵀ) (e i) o :=
      fun i => congrFun (congrFun (K.mulTranspose_sound L) (e i)) o
    simp_rw [hKL]
    have hsum :
        ∑ i : Fin pairs.length, (K.toMatrix * L.toMatrixᵀ) (e i) o * c (e i) =
          (c ᵥ* (K.toMatrix * L.toMatrixᵀ)) o := by
      simp only [Matrix.vecMul, dotProduct]
      refine Fintype.sum_equiv e _ _ fun i => ?_
      rw [mul_comm]
    rw [hsum, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  rcases hok with hsyn0 | hwt
  · exfalso
    apply hL
    change L.toMatrix *ᵥ (c ᵥ* K.toMatrix) = 0
    rw [← hsyn, hsyn0]
    funext o
    exact bitAt_zero o.val
  · rw [popcountNat_eq_hammingNorm] at hwt
    simpa [vecOfMask] using hvec ▸ hwt

/-- Self-contained Format 6 checker from a kernel basis: verifies Format 1 (`rank ≥ n - k`),
Format 2 (`K` is a `k`-dimensional kernel basis), and checks all `2 ^ k` combinations of `K`
against `L`. -/
def checkDistLowerFromKernel {m l n k : ℕ} (H : PMat m n) (L : PMat l n)
    (sel : List ℕ) (R : PMat (n - k) n) (K D : PMat k n) (d : ℕ) : Bool :=
  checkRankLower H sel R && checkKernelBasis H K D && checkKernelCombos K L d

/-- Soundness of `checkDistLowerFromKernel`: certifies `(PMat.toDistProblem H L).DistGE d`. -/
theorem checkDistLowerFromKernel_sound {m l n k d : ℕ} {H : PMat m n} {L : PMat l n}
    {sel : List ℕ} {R : PMat (n - k) n} {K D : PMat k n} (hkn : k ≤ n)
    (h : checkDistLowerFromKernel H L sel R K D d = true) :
    (PMat.toDistProblem H L).DistGE d := by
  simp only [checkDistLowerFromKernel, Bool.and_eq_true] at h
  rcases h with ⟨⟨hRank, hKer⟩, hCombos⟩
  have hEq := (exact_rank_and_kernel_of_certs (Nat.sub_add_cancel hkn) hRank hKer).2.2
  exact checkKernelCombos_sound hEq hCombos

/-- Format 6 certificate (`LowerBoundCert`): either a direct support-enumeration lower bound
(`direct`, visiting `∑ j < d, n.choose j` supports via `checkDistLower`) or a kernel-basis
enumeration lower bound (`fromKernel`, visiting `2 ^ k` kernel combinations via
`checkDistLowerFromKernel`). -/
inductive LowerBoundCert (m n : ℕ) where
  /-- Direct low-weight support enumeration (`checkDistLower`). -/
  | direct : LowerBoundCert m n
  /-- Kernel-basis enumeration (`checkDistLowerFromKernel`) with kernel dimension `k ≤ n`. -/
  | fromKernel (k : ℕ) (hkn : k ≤ n) (sel : List ℕ) (R : PMat (n - k) n) (K D : PMat k n) :
      LowerBoundCert m n

/-- Executable check for a bundled `LowerBoundCert`. -/
def LowerBoundCert.check {m l n : ℕ} (H : PMat m n) (L : PMat l n) (d : ℕ) :
    LowerBoundCert m n → Bool
  | .direct => checkDistLower H L d
  | .fromKernel _ _ sel R K D => checkDistLowerFromKernel H L sel R K D d

theorem LowerBoundCert.sound {m l n d : ℕ} {H : PMat m n} {L : PMat l n}
    {cert : LowerBoundCert m n} (h : cert.check H L d = true) :
    (PMat.toDistProblem H L).DistGE d := by
  cases cert with
  | direct => exact checkDistLower_sound h
  | fromKernel k hkn sel R K D => exact checkDistLowerFromKernel_sound hkn h

/-! ### Bridges to abstract `DistProblem`, `dem` / `faultMinWt`, and `CSSCode` -/

/-- Equivalence witness identifying an abstract `DistProblem Con Obs ι` with a packed pair
`(H : PMat m n, L : PMat l n)` along index bijections `eCon`, `eObs`, `eVar`. -/
structure DistBridge {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    (P : DistProblem Con Obs ι) (m l n : ℕ) where
  /-- Packed check matrix. -/
  H : PMat m n
  /-- Packed observable matrix. -/
  L : PMat l n
  /-- Bijection between abstract constraints and `Fin m`. -/
  eCon : Con ≃ Fin m
  /-- Bijection between abstract observables and `Fin l`. -/
  eObs : Obs ≃ Fin l
  /-- Bijection between abstract coordinates (qubits or fault mechanisms) and `Fin n`. -/
  eVar : ι ≃ Fin n
  /-- Entrywise agreement of `P.H` with `H.toMatrix`. -/
  H_eq : ∀ c i, P.H c i = H.toMatrix (eCon c) (eVar i)
  /-- Entrywise agreement of `P.L` with `L.toMatrix`. -/
  L_eq : ∀ o i, P.L o i = L.toMatrix (eObs o) (eVar i)

namespace DistBridge

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
variable {P : DistProblem Con Obs ι} {m l n : ℕ}

theorem mulVec_H_eq (B : DistBridge P m l n) (f : ι → F2) (c : Con) :
    (P.H *ᵥ f) c = (B.H.toMatrix *ᵥ (f ∘ B.eVar.symm)) (B.eCon c) := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  refine Fintype.sum_equiv B.eVar _ _ fun i => ?_
  rw [B.H_eq c i, Equiv.symm_apply_apply]

theorem mulVec_L_eq (B : DistBridge P m l n) (f : ι → F2) (o : Obs) :
    (P.L *ᵥ f) o = (B.L.toMatrix *ᵥ (f ∘ B.eVar.symm)) (B.eObs o) := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  refine Fintype.sum_equiv B.eVar _ _ fun i => ?_
  rw [B.L_eq o i, Equiv.symm_apply_apply]

theorem isLogical_iff (B : DistBridge P m l n) (f : ι → F2) :
    P.IsLogical f ↔ (PMat.toDistProblem B.H B.L).IsLogical (f ∘ B.eVar.symm) := by
  simp only [DistProblem.IsLogical, PMat.toDistProblem]
  constructor
  · rintro ⟨hH, hL⟩
    refine ⟨funext fun c' => ?_, fun hL0 => hL (funext fun o => ?_)⟩
    · have hc := congrFun hH (B.eCon.symm c')
      rw [B.mulVec_H_eq f (B.eCon.symm c'), Equiv.apply_symm_apply] at hc
      exact hc
    · rw [B.mulVec_L_eq f o, hL0]
      rfl
  · rintro ⟨hH, hL⟩
    refine ⟨funext fun c => ?_, fun hL0 => hL (funext fun o' => ?_)⟩
    · rw [B.mulVec_H_eq f c, hH]
      rfl
    · have ho := congrFun hL0 (B.eObs.symm o')
      rw [B.mulVec_L_eq f (B.eObs.symm o'), Equiv.apply_symm_apply] at ho
      exact ho

theorem distGE_iff (B : DistBridge P m l n) (d : ℕ) :
    P.DistGE d ↔ (PMat.toDistProblem B.H B.L).DistGE d := by
  simp only [DistProblem.DistGE]
  constructor
  · intro h g hg
    have hf : P.IsLogical (g ∘ B.eVar) := by
      rw [B.isLogical_iff]
      have hcomp : (g ∘ B.eVar) ∘ B.eVar.symm = g := funext fun j => by simp
      rwa [hcomp]
    have hle := h (g ∘ B.eVar) hf
    rwa [hammingNorm_comp_equiv] at hle
  · intro h f hf
    have hle := h (f ∘ B.eVar.symm) ((B.isLogical_iff f).1 hf)
    rwa [hammingNorm_comp_equiv] at hle

/-- Transport Format 5 (`checkUpperBound`) across `DistBridge`. -/
theorem checkUpperBound_sound (B : DistBridge P m l n) {v d : ℕ}
    (h : checkUpperBound B.H B.L v d = true) :
    ∃ f : ι → F2, P.IsLogical f ∧ hammingNorm f ≤ d := by
  obtain ⟨g, hg, hwt⟩ := FTQCLean.Cert.checkUpperBound_sound h
  refine ⟨g ∘ B.eVar, ?_, by rwa [hammingNorm_comp_equiv]⟩
  rw [B.isLogical_iff]
  have hcomp : (g ∘ B.eVar) ∘ B.eVar.symm = g := funext fun j => by simp
  rwa [hcomp]

/-- Transport Format 6 (`checkDistLower`) across `DistBridge`. -/
theorem checkDistLower_sound (B : DistBridge P m l n) {d : ℕ}
    (h : checkDistLower B.H B.L d = true) :
    P.DistGE d :=
  (B.distGE_iff d).2 (FTQCLean.Cert.checkDistLower_sound h)

/-- Transport Format 6 (`LowerBoundCert`) across `DistBridge`. -/
theorem lowerBoundCert_sound (B : DistBridge P m l n) {d : ℕ} {cert : LowerBoundCert m n}
    (h : cert.check B.H B.L d = true) :
    P.DistGE d :=
  (B.distGE_iff d).2 (LowerBoundCert.sound h)

/-- Certify an upper bound `faultMinWt c δ Λ ≤ d` on a circuit DEM via Format 5. -/
theorem faultMinWt_le_of_checkUpperBound {ι' D O : Type*} [Fintype ι'] [DecidableEq ι']
    [Fintype D] [Fintype O] {c : FlatCircuit ι'} {δ : DetectorData c D O} {Λ : FaultModel c}
    (B : DistBridge (dem c δ Λ) m l n) {v d : ℕ}
    (h : checkUpperBound B.H B.L v d = true) :
    faultMinWt c δ Λ ≤ d := by
  obtain ⟨f, hf, hwt⟩ := B.checkUpperBound_sound h
  exact (faultMinWt_le_of_isLogical hf).trans (Nat.cast_le.2 hwt)

/-- Certify a lower bound `(d : ℕ∞) ≤ faultMinWt c δ Λ` on a circuit DEM via Format 6. -/
theorem le_faultMinWt_of_checkDistLower {ι' D O : Type*} [Fintype ι'] [DecidableEq ι']
    [Fintype D] [Fintype O] {c : FlatCircuit ι'} {δ : DetectorData c D O} {Λ : FaultModel c}
    (B : DistBridge (dem c δ Λ) m l n) {d : ℕ}
    (h : checkDistLower B.H B.L d = true) :
    (d : ℕ∞) ≤ faultMinWt c δ Λ :=
  (le_faultMinWt_iff c δ Λ).2 (B.checkDistLower_sound h)

/-- Certify exact spacetime `faultMinWt c δ Λ = d` on a circuit DEM by combining Format 5 and
Format 6. -/
theorem faultMinWt_eq_of_certs {ι' D O : Type*} [Fintype ι'] [DecidableEq ι']
    [Fintype D] [Fintype O] {c : FlatCircuit ι'} {δ : DetectorData c D O} {Λ : FaultModel c}
    (B : DistBridge (dem c δ Λ) m l n) {v d : ℕ}
    (hLo : checkDistLower B.H B.L d = true) (hHi : checkUpperBound B.H B.L v d = true) :
    faultMinWt c δ Λ = d :=
  le_antisymm (B.faultMinWt_le_of_checkUpperBound hHi) (B.le_faultMinWt_of_checkDistLower hLo)

end DistBridge

/-! ### CSS logical-frame certificate (`checkCSSLogicalFrame`) and CSS bridge -/

/-- Executable CSS logical-frame certificate: checks CSS orthogonality `HX * HZᵀ = 0`, logical
commutation `HX * LZᵀ = 0` and `HZ * LXᵀ = 0`, symplectic logical pairing `LX * LZᵀ = I_k`, and
rank lower bounds `rX ≤ rank HX` and `rZ ≤ rank HZ`. When `rX + rZ + k = n`, this certifies exact
ranks, exact `k`, and reduces `XDistGE` / `ZDistGE` to the packed `DistProblem`s `(HZ, LZ)` and
`(HX, LX)`. -/
def checkCSSLogicalFrame {mX mZ k rX rZ n : ℕ}
    (HX : PMat mX n) (HZ : PMat mZ n) (LX LZ : PMat k n)
    (selX : List ℕ) (RX : PMat rX n) (selZ : List ℕ) (RZ : PMat rZ n) : Bool :=
  checkCSS HX HZ &&
    checkCSS HX LZ &&
    checkCSS HZ LX &&
    (LX.mulTranspose LZ).isIdentity &&
    checkRankLower HX selX RX &&
    checkRankLower HZ selZ RZ

private theorem mulVec_eq_zero_iff_mem_ofGenerator_of_pairing {mX mZ k rX rZ n : ℕ}
    {HX : Matrix (Fin mX) (Fin n) F2} {HZ : Matrix (Fin mZ) (Fin n) F2}
    {LX LZ : Matrix (Fin k) (Fin n) F2}
    (hCSS : HX * HZᵀ = 0) (hXLZ : HX * LZᵀ = 0) (hZLX : HZ * LXᵀ = 0)
    (hPair : LX * LZᵀ = 1) (hrX : rX ≤ HX.rank) (hrZ : rZ ≤ HZ.rank) (hdim : rX + rZ + k = n) :
    HX.rank = rX ∧
      HZ.rank = rZ ∧
      (∀ x : Fin n → F2, HZ *ᵥ x = 0 → (LZ *ᵥ x = 0 ↔ x ∈ LinearCode.ofGenerator HX)) := by
  have hPairT : LZ * LXᵀ = 1 := by
    have ht := congrArg Matrix.transpose hPair
    simpa [Matrix.transpose_mul, Matrix.transpose_one] using ht
  have hZHT : HZ * HXᵀ = 0 := by
    have ht := congrArg Matrix.transpose hCSS
    simpa [Matrix.transpose_mul, Matrix.transpose_zero] using ht
  have hLZHX : LZ * HXᵀ = 0 := by
    have ht := congrArg Matrix.transpose hXLZ
    simpa [Matrix.transpose_mul, Matrix.transpose_zero] using ht
  have hHX_le_kerLZ : LinearCode.ofGenerator HX ≤ LinearCode.ofCheck LZ :=
    LinearCode.ofGenerator_le_ofCheck_iff.2 hLZHX
  have hHX_le_kerHZ : LinearCode.ofGenerator HX ≤ LinearCode.ofCheck HZ :=
    LinearCode.ofGenerator_le_ofCheck_iff.2 hZHT
  have hLX_le_kerHZ : LinearCode.ofGenerator LX ≤ LinearCode.ofCheck HZ :=
    LinearCode.ofGenerator_le_ofCheck_iff.2 hZLX
  have hsup_le : LinearCode.ofGenerator HX ⊔ LinearCode.ofGenerator LX ≤ LinearCode.ofCheck HZ :=
    sup_le hHX_le_kerHZ hLX_le_kerHZ
  have hdisj : Disjoint (LinearCode.ofGenerator HX) (LinearCode.ofGenerator LX) := by
    rw [Submodule.disjoint_def]
    intro x hxHX hxLX
    have hLZx : LZ *ᵥ x = 0 := LinearCode.mem_ofCheck.1 (hHX_le_kerLZ hxHX)
    obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hxLX
    have hc : c = 0 := by
      have h1 : LZ *ᵥ (LXᵀ *ᵥ c) = c := by
        rw [Matrix.mulVec_mulVec, hPairT, Matrix.one_mulVec]
      have hvec : LXᵀ *ᵥ c = c ᵥ* LX := by
        ext j
        simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      rw [← hvec, h1] at hLZx
      exact hLZx
    rw [hc, Matrix.zero_vecMul]
  have hfin_LX : Module.finrank F2 (LinearCode.ofGenerator LX) = k := by
    simpa [Fintype.card_fin] using LinearCode.finrank_ofGenerator_of_mul_eq_one hPair
  have hfin_sup :
      Module.finrank F2 ↥(LinearCode.ofGenerator HX ⊔ LinearCode.ofGenerator LX) = HX.rank + k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearCode.ofGenerator HX) (LinearCode.ofGenerator LX)
    rw [disjoint_iff.1 hdisj, finrank_bot, add_zero, LinearCode.finrank_ofGenerator, hfin_LX] at h
    exact h
  have hfin_le : HX.rank + k ≤ Module.finrank F2 (LinearCode.ofCheck HZ) := by
    rw [← hfin_sup]
    exact Submodule.finrank_mono hsup_le
  have hnull := LinearCode.finrank_ofCheck_add_rank HZ
  rw [Fintype.card_fin] at hnull
  have hrX_eq : HX.rank = rX := by omega
  have hrZ_eq : HZ.rank = rZ := by omega
  have hsup_eq : LinearCode.ofGenerator HX ⊔ LinearCode.ofGenerator LX = LinearCode.ofCheck HZ :=
    Submodule.eq_of_le_of_finrank_eq hsup_le (by omega)
  refine ⟨hrX_eq, hrZ_eq, fun x hx => ?_⟩
  constructor
  · intro hLZx
    have hx_sup : x ∈ LinearCode.ofGenerator HX ⊔ LinearCode.ofGenerator LX := by
      rw [hsup_eq, LinearCode.mem_ofCheck]
      exact hx
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.1 hx_sup
    obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hu
    have hLZs : LZ *ᵥ s = 0 := LinearCode.mem_ofCheck.1 (hHX_le_kerLZ hs)
    have hc : c = 0 := by
      have hvec : LXᵀ *ᵥ c = c ᵥ* LX := by
        ext j
        simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      rw [Matrix.mulVec_add, hLZs, zero_add, ← hvec, Matrix.mulVec_mulVec, hPairT,
        Matrix.one_mulVec] at hLZx
      exact hLZx
    rw [hc, Matrix.zero_vecMul, add_zero]
    exact hs
  · intro hxHX
    exact LinearCode.mem_ofCheck.1 (hHX_le_kerLZ hxHX)

/-- Soundness of `checkCSSLogicalFrame`: certifies exact `HX.rank`, `HZ.rank`, `numLogical = k`,
and exact equivalence between the CSS `X`- and `Z`-distances and the packed `DistProblem`s
`(HZ, LZ)` and `(HX, LX)`. -/
theorem checkCSSLogicalFrame_sound {mX mZ k rX rZ n : ℕ}
    {HX : PMat mX n} {HZ : PMat mZ n} {LX LZ : PMat k n}
    {selX : List ℕ} {RX : PMat rX n} {selZ : List ℕ} {RZ : PMat rZ n}
    (hdim : rX + rZ + k = n)
    (h : checkCSSLogicalFrame HX HZ LX LZ selX RX selZ RZ = true) :
    ∃ hCSS : HX.toMatrix * HZ.toMatrixᵀ = 0,
      HX.toMatrix.rank = rX ∧
      HZ.toMatrix.rank = rZ ∧
      (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).toStabCode.numLogical = k ∧
      (∀ x : Fin n → F2, (PMat.toDistProblem HZ LZ).IsLogical x ↔
        x ∈ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_Z.dual ∧
          x ∉ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_X) ∧
      (∀ z : Fin n → F2, (PMat.toDistProblem HX LX).IsLogical z ↔
        z ∈ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_X.dual ∧
          z ∉ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_Z) ∧
      (∀ d : ℕ, (PMat.toDistProblem HZ LZ).DistGE d ↔
        (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).XDistGE d) ∧
      (∀ d : ℕ, (PMat.toDistProblem HX LX).DistGE d ↔
        (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).ZDistGE d) := by
  simp only [checkCSSLogicalFrame, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hCSS_b, hXLZ_b⟩, hZLX_b⟩, hPair_b⟩, hRX_b⟩, hRZ_b⟩
  have hCSS : HX.toMatrix * HZ.toMatrixᵀ = 0 := checkCSS_sound hCSS_b
  have hXLZ : HX.toMatrix * LZ.toMatrixᵀ = 0 := checkCSS_sound hXLZ_b
  have hZLX : HZ.toMatrix * LX.toMatrixᵀ = 0 := checkCSS_sound hZLX_b
  have hPair : LX.toMatrix * LZ.toMatrixᵀ = 1 := by
    rw [← PMat.mulTranspose_sound]
    exact PMat.isIdentity_sound hPair_b
  have hrX : rX ≤ HX.toMatrix.rank := checkRankLower_sound_r hRX_b
  have hrZ : rZ ≤ HZ.toMatrix.rank := checkRankLower_sound_r hRZ_b
  obtain ⟨hrX_eq, hrZ_eq, hXiff⟩ :=
    mulVec_eq_zero_iff_mem_ofGenerator_of_pairing hCSS hXLZ hZLX hPair hrX hrZ hdim
  have hCSST : HZ.toMatrix * HX.toMatrixᵀ = 0 := by
    have ht := congrArg Matrix.transpose hCSS
    simpa [Matrix.transpose_mul, Matrix.transpose_zero] using ht
  have hPairT : LZ.toMatrix * LX.toMatrixᵀ = 1 := by
    have ht := congrArg Matrix.transpose hPair
    simpa [Matrix.transpose_mul, Matrix.transpose_one] using ht
  obtain ⟨_, _, hZiff⟩ :=
    mulVec_eq_zero_iff_mem_ofGenerator_of_pairing hCSST hZLX hXLZ hPairT hrZ hrX (by omega)
  have hnumLog : (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).toStabCode.numLogical = k := by
    have hadd := CSSCode.numLogical_ofCheck_add HX.toMatrix HZ.toMatrix hCSS
    rw [hrX_eq, hrZ_eq, Fintype.card_fin] at hadd
    omega
  have hXlog : ∀ x : Fin n → F2, (PMat.toDistProblem HZ LZ).IsLogical x ↔
      x ∈ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_Z.dual ∧
        x ∉ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_X := by
    intro x
    simp only [DistProblem.IsLogical, PMat.toDistProblem, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z,
      LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    constructor
    · rintro ⟨hx, hL⟩
      exact ⟨hx, fun hmem => hL ((hXiff x hx).2 hmem)⟩
    · rintro ⟨hx, hnot⟩
      exact ⟨hx, fun hL => hnot ((hXiff x hx).1 hL)⟩
  have hZlog : ∀ z : Fin n → F2, (PMat.toDistProblem HX LX).IsLogical z ↔
      z ∈ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_X.dual ∧
        z ∉ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_Z := by
    intro z
    simp only [DistProblem.IsLogical, PMat.toDistProblem, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z,
      LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    constructor
    · rintro ⟨hz, hL⟩
      exact ⟨hz, fun hmem => hL ((hZiff z hz).2 hmem)⟩
    · rintro ⟨hz, hnot⟩
      exact ⟨hz, fun hL => hnot ((hZiff z hz).1 hL)⟩
  refine ⟨hCSS, hrX_eq, hrZ_eq, hnumLog, hXlog, hZlog, fun d => ?_, fun d => ?_⟩
  · simp only [DistProblem.DistGE, hXlog, CSSCode.XDistGE]
    constructor
    · intro hd x hx hlt
      by_contra hnot
      exact absurd (hd x ⟨hx, hnot⟩) (not_le.2 hlt)
    · intro hd x ⟨hx, hnot⟩
      by_contra hlt
      exact hnot (hd x hx (Nat.lt_of_not_ge hlt))
  · simp only [DistProblem.DistGE, hZlog, CSSCode.ZDistGE]
    constructor
    · intro hd z hz hlt
      by_contra hnot
      exact absurd (hd z ⟨hz, hnot⟩) (not_le.2 hlt)
    · intro hd z ⟨hz, hnot⟩
      by_contra hlt
      exact hnot (hd z hz (Nat.lt_of_not_ge hlt))

/-- Equivalence witness identifying an abstract CSS code `CSSCode.ofCheck HX₀ HZ₀ h₀` with packed
check matrices `(HX : PMat mX n, HZ : PMat mZ n)` along index bijections. -/
structure CSSBridge {ρX ρZ ι : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ι]
    (HX₀ : Matrix ρX ι F2) (HZ₀ : Matrix ρZ ι F2) (mX mZ n : ℕ) where
  /-- Packed `X`-check matrix. -/
  HX : PMat mX n
  /-- Packed `Z`-check matrix. -/
  HZ : PMat mZ n
  /-- Bijection between abstract `X`-check indices and `Fin mX`. -/
  eX : ρX ≃ Fin mX
  /-- Bijection between abstract `Z`-check indices and `Fin mZ`. -/
  eZ : ρZ ≃ Fin mZ
  /-- Bijection between abstract qubit indices and `Fin n`. -/
  eQ : ι ≃ Fin n
  /-- Entrywise agreement of `HX₀` with `HX.toMatrix`. -/
  HX_eq : ∀ r q, HX₀ r q = HX.toMatrix (eX r) (eQ q)
  /-- Entrywise agreement of `HZ₀` with `HZ.toMatrix`. -/
  HZ_eq : ∀ r q, HZ₀ r q = HZ.toMatrix (eZ r) (eQ q)

namespace CSSBridge

variable {ρX ρZ ι : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ι]
variable {HX₀ : Matrix ρX ι F2} {HZ₀ : Matrix ρZ ι F2} {mX mZ n : ℕ}

private theorem rank_eq_of_equiv {α β α' β' : Type*} [Finite β] [Finite β']
    (M : Matrix α β F2) (N : Matrix α' β' F2) (e₁ : α ≃ α') (e₂ : β ≃ β')
    (heq : ∀ r c, M r c = N (e₁ r) (e₂ c)) : M.rank = N.rank := by
  have hsub : M = N.submatrix e₁ e₂ := Matrix.ext fun r c => heq r c
  rw [hsub]
  refine le_antisymm (Matrix.rank_submatrix_le N e₁ e₂) ?_
  have hback := Matrix.rank_submatrix_le (N.submatrix e₁ e₂) e₁.symm e₂.symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at hback
  exact hback

theorem rank_HX_eq (B : CSSBridge HX₀ HZ₀ mX mZ n) : HX₀.rank = B.HX.toMatrix.rank :=
  rank_eq_of_equiv HX₀ B.HX.toMatrix B.eX B.eQ B.HX_eq

theorem rank_HZ_eq (B : CSSBridge HX₀ HZ₀ mX mZ n) : HZ₀.rank = B.HZ.toMatrix.rank :=
  rank_eq_of_equiv HZ₀ B.HZ.toMatrix B.eZ B.eQ B.HZ_eq

theorem css_orth_of_checkCSS (B : CSSBridge HX₀ HZ₀ mX mZ n) (h : checkCSS B.HX B.HZ = true) :
    HX₀ * HZ₀ᵀ = 0 := by
  have hP := checkCSS_sound h
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hsum :
      ∑ q : ι, HX₀ r q * HZ₀ s q =
        (B.HX.toMatrix * B.HZ.toMatrixᵀ) (B.eX r) (B.eZ s) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Fintype.sum_equiv B.eQ _ _ fun q => ?_
    rw [B.HX_eq r q, B.HZ_eq s q]
  rw [hsum, hP, Matrix.zero_apply]

private theorem mem_ofGenerator_iff (B : CSSBridge HX₀ HZ₀ mX mZ n) (x : ι → F2) :
    (x ∈ LinearCode.ofGenerator HX₀ ↔ x ∘ B.eQ.symm ∈ LinearCode.ofGenerator B.HX.toMatrix) ∧
      (x ∈ LinearCode.ofGenerator HZ₀ ↔ x ∘ B.eQ.symm ∈ LinearCode.ofGenerator B.HZ.toMatrix) := by
  constructor
  · simp only [LinearCode.mem_ofGenerator]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ B.eX.symm, funext fun j => ?_⟩
      have hq := congrFun hc (B.eQ.symm j)
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply] at hq ⊢
      rw [← hq]
      refine (Fintype.sum_equiv B.eX _ _ fun r => ?_).symm
      rw [Equiv.symm_apply_apply, B.HX_eq r (B.eQ.symm j), Equiv.apply_symm_apply]
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ B.eX, funext fun q => ?_⟩
      have hj := congrFun hc (B.eQ q)
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Equiv.symm_apply_apply] at hj ⊢
      rw [← hj]
      refine Fintype.sum_equiv B.eX _ _ fun r => ?_
      rw [B.HX_eq r q]
  · simp only [LinearCode.mem_ofGenerator]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ B.eZ.symm, funext fun j => ?_⟩
      have hq := congrFun hc (B.eQ.symm j)
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply] at hq ⊢
      rw [← hq]
      refine (Fintype.sum_equiv B.eZ _ _ fun r => ?_).symm
      rw [Equiv.symm_apply_apply, B.HZ_eq r (B.eQ.symm j), Equiv.apply_symm_apply]
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ B.eZ, funext fun q => ?_⟩
      have hj := congrFun hc (B.eQ q)
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Equiv.symm_apply_apply] at hj ⊢
      rw [← hj]
      refine Fintype.sum_equiv B.eZ _ _ fun r => ?_
      rw [B.HZ_eq r q]

private theorem mulVec_eq_zero_iff (B : CSSBridge HX₀ HZ₀ mX mZ n) (x : ι → F2) :
    (HX₀ *ᵥ x = 0 ↔ B.HX.toMatrix *ᵥ (x ∘ B.eQ.symm) = 0) ∧
      (HZ₀ *ᵥ x = 0 ↔ B.HZ.toMatrix *ᵥ (x ∘ B.eQ.symm) = 0) := by
  have hX : ∀ r, (HX₀ *ᵥ x) r = (B.HX.toMatrix *ᵥ (x ∘ B.eQ.symm)) (B.eX r) := fun r => by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    refine Fintype.sum_equiv B.eQ _ _ fun q => ?_
    rw [B.HX_eq r q, Equiv.symm_apply_apply]
  have hZ : ∀ r, (HZ₀ *ᵥ x) r = (B.HZ.toMatrix *ᵥ (x ∘ B.eQ.symm)) (B.eZ r) := fun r => by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    refine Fintype.sum_equiv B.eQ _ _ fun q => ?_
    rw [B.HZ_eq r q, Equiv.symm_apply_apply]
  constructor
  · constructor
    · intro h0
      funext r'
      have h := congrFun h0 (B.eX.symm r')
      rw [hX, Equiv.apply_symm_apply] at h
      exact h
    · intro h0
      funext r
      rw [hX, h0]
      rfl
  · constructor
    · intro h0
      funext r'
      have h := congrFun h0 (B.eZ.symm r')
      rw [hZ, Equiv.apply_symm_apply] at h
      exact h
    · intro h0
      funext r
      rw [hZ, h0]
      rfl

/-- Complete CSS code certification across `CSSBridge`: from `checkCSSLogicalFrame`, Format 5
upper bounds, and Format 6 lower bounds, certifies exact `HX₀.rank`, `HZ₀.rank`, `numLogical`,
`xDistance`, `zDistance`, and stabilizer `distance` of `CSSCode.ofCheck HX₀ HZ₀ h₀`. -/
theorem certify_css_params (B : CSSBridge HX₀ HZ₀ mX mZ n) (h₀ : HX₀ * HZ₀ᵀ = 0)
    {k rX rZ dX dZ : ℕ} {LX LZ : PMat k n}
    {selX : List ℕ} {RX : PMat rX n} {selZ : List ℕ} {RZ : PMat rZ n}
    {vX vZ : ℕ} (hdim : rX + rZ + k = n)
    (hFrame : checkCSSLogicalFrame B.HX B.HZ LX LZ selX RX selZ RZ = true)
    (hLoX : checkDistLower B.HZ LZ dX = true) (hHiX : checkUpperBound B.HZ LZ vX dX = true)
    (hLoZ : checkDistLower B.HX LX dZ = true) (hHiZ : checkUpperBound B.HX LX vZ dZ = true) :
    HX₀.rank = rX ∧
      HZ₀.rank = rZ ∧
      (CSSCode.ofCheck HX₀ HZ₀ h₀).toStabCode.numLogical = k ∧
      (CSSCode.ofCheck HX₀ HZ₀ h₀).xDistance = dX ∧
      (CSSCode.ofCheck HX₀ HZ₀ h₀).zDistance = dZ ∧
      (CSSCode.ofCheck HX₀ HZ₀ h₀).toStabCode.distance = min (dX : ℕ∞) dZ := by
  obtain ⟨hCSS, hrX, hrZ, _, hXlog, hZlog, hXdist, hZdist⟩ :=
    checkCSSLogicalFrame_sound hdim hFrame
  have hRX₀ : HX₀.rank = rX := B.rank_HX_eq.trans hrX
  have hRZ₀ : HZ₀.rank = rZ := B.rank_HZ_eq.trans hrZ
  have hnum : (CSSCode.ofCheck HX₀ HZ₀ h₀).toStabCode.numLogical = k := by
    have hadd := CSSCode.numLogical_ofCheck_add HX₀ HZ₀ h₀
    rw [hRX₀, hRZ₀, Fintype.card_congr B.eQ, Fintype.card_fin] at hadd
    omega
  have hxDistGE : (CSSCode.ofCheck HX₀ HZ₀ h₀).XDistGE dX := by
    rw [CSSCode.xDistGE_ofCheck_iff]
    intro x hx hwt
    have hP : (CSSCode.ofCheck B.HX.toMatrix B.HZ.toMatrix hCSS).XDistGE dX :=
      (hXdist dX).1 (checkDistLower_sound hLoX)
    rw [CSSCode.xDistGE_ofCheck_iff] at hP
    have hmem := hP (x ∘ B.eQ.symm) ((B.mulVec_eq_zero_iff x).2.1 hx)
      (by rwa [hammingNorm_comp_equiv])
    exact (B.mem_ofGenerator_iff x).1.2 hmem
  have hzDistGE : (CSSCode.ofCheck HX₀ HZ₀ h₀).ZDistGE dZ := by
    rw [CSSCode.zDistGE_ofCheck_iff]
    intro z hz hwt
    have hP : (CSSCode.ofCheck B.HX.toMatrix B.HZ.toMatrix hCSS).ZDistGE dZ :=
      (hZdist dZ).1 (checkDistLower_sound hLoZ)
    rw [CSSCode.zDistGE_ofCheck_iff] at hP
    have hmem := hP (z ∘ B.eQ.symm) ((B.mulVec_eq_zero_iff z).1.1 hz)
      (by rwa [hammingNorm_comp_equiv])
    exact (B.mem_ofGenerator_iff z).2.2 hmem
  have hxLe : (CSSCode.ofCheck HX₀ HZ₀ h₀).xDistance ≤ dX := by
    obtain ⟨g, hg, hwt⟩ := checkUpperBound_sound hHiX
    obtain ⟨hgZ, hgX⟩ := (hXlog g).1 hg
    rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hgZ
    rw [CSSCode.ofCheck_C_X] at hgX
    have hcomp : (g ∘ B.eQ) ∘ B.eQ.symm = g := funext fun j => by simp
    have hxZ : g ∘ B.eQ ∈ (CSSCode.ofCheck HX₀ HZ₀ h₀).C_Z.dual := by
      rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
        (B.mulVec_eq_zero_iff (g ∘ B.eQ)).2, hcomp]
      exact hgZ
    have hxX : g ∘ B.eQ ∉ (CSSCode.ofCheck HX₀ HZ₀ h₀).C_X := by
      rw [CSSCode.ofCheck_C_X, (B.mem_ofGenerator_iff (g ∘ B.eQ)).1, hcomp]
      exact hgX
    have hinf := iInf_le
      (fun y : {y : ι → F2 // y ∈ (CSSCode.ofCheck HX₀ HZ₀ h₀).C_Z.dual ∧
        y ∉ (CSSCode.ofCheck HX₀ HZ₀ h₀).C_X} => (hammingNorm y.val : ℕ∞)) ⟨g ∘ B.eQ, hxZ, hxX⟩
    have hnorm : hammingNorm (g ∘ B.eQ) ≤ dX := by rwa [hammingNorm_comp_equiv]
    exact hinf.trans (Nat.cast_le.2 hnorm)
  have hzLe : (CSSCode.ofCheck HX₀ HZ₀ h₀).zDistance ≤ dZ := by
    obtain ⟨g, hg, hwt⟩ := checkUpperBound_sound hHiZ
    obtain ⟨hgX, hgZ⟩ := (hZlog g).1 hg
    rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hgX
    rw [CSSCode.ofCheck_C_Z] at hgZ
    have hcomp : (g ∘ B.eQ) ∘ B.eQ.symm = g := funext fun j => by simp
    have hzX : g ∘ B.eQ ∈ (CSSCode.ofCheck HX₀ HZ₀ h₀).C_X.dual := by
      rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
        (B.mulVec_eq_zero_iff (g ∘ B.eQ)).1, hcomp]
      exact hgX
    have hzZ : g ∘ B.eQ ∉ (CSSCode.ofCheck HX₀ HZ₀ h₀).C_Z := by
      rw [CSSCode.ofCheck_C_Z, (B.mem_ofGenerator_iff (g ∘ B.eQ)).2, hcomp]
      exact hgZ
    have hinf := iInf_le
      (fun y : {y : ι → F2 // y ∈ (CSSCode.ofCheck HX₀ HZ₀ h₀).C_X.dual ∧
        y ∉ (CSSCode.ofCheck HX₀ HZ₀ h₀).C_Z} => (hammingNorm y.val : ℕ∞)) ⟨g ∘ B.eQ, hzX, hzZ⟩
    have hnorm : hammingNorm (g ∘ B.eQ) ≤ dZ := by rwa [hammingNorm_comp_equiv]
    exact hinf.trans (Nat.cast_le.2 hnorm)
  have hxEq : (CSSCode.ofCheck HX₀ HZ₀ h₀).xDistance = dX :=
    le_antisymm hxLe (CSSCode.le_xDistance_iff.2 hxDistGE)
  have hzEq : (CSSCode.ofCheck HX₀ HZ₀ h₀).zDistance = dZ :=
    le_antisymm hzLe (CSSCode.le_zDistance_iff.2 hzDistGE)
  have hdEq : (CSSCode.ofCheck HX₀ HZ₀ h₀).toStabCode.distance = min (dX : ℕ∞) dZ := by
    rw [CSSCode.distance_toStabCode, hxEq, hzEq]
  exact ⟨hRX₀, hRZ₀, hnum, hxEq, hzEq, hdEq⟩

end CSSBridge

/-! ## Part 3: Kernel-certified concrete benchmarks -/

namespace CertBench

/-! ### `Steane713` (`[[7, 1, 3]]`) -/

/-- Packed Hamming check matrix `(4.6)`: `HX = HZ` of the Steane code. -/
def steaneH : PMat 3 7 := ⟨[15, 51, 85], rfl⟩

/-- Right-inverse rank witness for `steaneH`. -/
def steaneR : PMat 3 7 := ⟨[7, 5, 3], rfl⟩

/-- Logical frame `LX = LZ` of the Steane code. -/
def steaneL : PMat 1 7 := ⟨[22], rfl⟩

private theorem steaneH_eq : Hamming743.checkMatrix = steaneH.toMatrix := by
  decide +kernel

/-- Packed bridge from `Hamming743.checkMatrix` (as both `HX₀` and `HZ₀`) to `steaneH`. -/
def steaneBridge :
    CSSBridge Hamming743.checkMatrix Hamming743.checkMatrix 3 3 7 where
  HX := steaneH
  HZ := steaneH
  eX := Equiv.refl _
  eZ := Equiv.refl _
  eQ := Equiv.refl _
  HX_eq r q := congrFun (congrFun steaneH_eq r) q
  HZ_eq r q := congrFun (congrFun steaneH_eq r) q

theorem steane_checkMatrix_orth :
    Hamming743.checkMatrix * Hamming743.checkMatrixᵀ = 0 := by
  decide

theorem steane_css_eq_ofCheck :
    Steane713.css =
      CSSCode.ofCheck Hamming743.checkMatrix Hamming743.checkMatrix steane_checkMatrix_orth := by
  ext x
  · rw [Steane713.css, CSSCode.ofWeaklySelfDual_C_X, CSSCode.ofCheck_C_X, Hamming743.dual_code]
  · rw [Steane713.css, CSSCode.ofWeaklySelfDual_C_Z, CSSCode.ofCheck_C_Z, Hamming743.dual_code]

theorem steane_frame :
    checkCSSLogicalFrame steaneH steaneH steaneL steaneL [0, 1, 2] steaneR [0, 1, 2] steaneR =
      true := by
  decide +kernel

theorem steane_lower : checkDistLower steaneH steaneL 3 = true := by
  decide +kernel

theorem steane_upper : checkUpperBound steaneH steaneL 67 3 = true := by
  decide +kernel

/-- **Kernel-checked `[[7, 1, 3]]` certification of `Steane713`**: rank `3` checks of each type,
`k = 1`, and `d_X = d_Z = d = 3`, via Formats 1, 3, 5 and 6. -/
theorem steane713_certified :
    Hamming743.checkMatrix.rank = 3 ∧
      Steane713.css.toStabCode.numLogical = 1 ∧
      Steane713.css.xDistance = 3 ∧
      Steane713.css.zDistance = 3 ∧
      Steane713.code.distance = 3 := by
  obtain ⟨hr, -, hk, hx, hz, hd⟩ :=
    steaneBridge.certify_css_params steane_checkMatrix_orth (LX := steaneL) (LZ := steaneL)
      (selX := [0, 1, 2]) (RX := steaneR) (selZ := [0, 1, 2]) (RZ := steaneR)
      (vX := 67) (vZ := 67) (dX := 3) (dZ := 3) rfl steane_frame steane_lower steane_upper
      steane_lower steane_upper
  rw [← steane_css_eq_ofCheck] at hk hx hz hd
  refine ⟨hr, hk, by exact_mod_cast hx, by exact_mod_cast hz, ?_⟩
  rw [Steane713.code, hd, min_self]
  rfl

/-! ### `BB18` (`[[18, 4, 4]]`) -/

/-- Flattening of the `18` qubits of `BB18` to `Fin 18`. -/
def bb18QubitEquiv : ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) ≃ Fin 18 :=
  (Equiv.sumCongr (gridEquiv 3 3) (gridEquiv 3 3)).trans finSumFinEquiv

/-- Packed check matrix `HX = HZ` of `BB18`. -/
def bb18H : PMat 9 18 :=
  ⟨[5701, 11395, 19206, 45097, 90138, 151604, 99144, 197840, 166304], rfl⟩

/-- Right-inverse rank witness for the first `7` rows of `bb18H`. -/
def bb18R : PMat 7 18 := ⟨[120, 110, 75, 23, 39, 55, 56], rfl⟩

/-- Logical `X` frame of `BB18`. -/
def bb18LX : PMat 4 18 := ⟨[238, 371, 523, 1046], rfl⟩

/-- Logical `Z` frame of `BB18`, symplectically paired with `bb18LX`. -/
def bb18LZ : PMat 4 18 := ⟨[371, 238, 1046, 523], rfl⟩

private theorem bb18HX_eq :
    bbHX 3 3 BB18.A BB18.B = bb18H.toMatrix.submatrix (gridEquiv 3 3) bb18QubitEquiv := by
  decide +kernel

private theorem bb18HZ_eq :
    bbHZ 3 3 BB18.A BB18.B = bb18H.toMatrix.submatrix (gridEquiv 3 3) bb18QubitEquiv := by
  decide +kernel

/-- Packed bridge from `bbHX 3 3 A B`, `bbHZ 3 3 A B` to `bb18H`. -/
def bb18Bridge :
    CSSBridge (bbHX 3 3 BB18.A BB18.B) (bbHZ 3 3 BB18.A BB18.B) 9 9 18 where
  HX := bb18H
  HZ := bb18H
  eX := gridEquiv 3 3
  eZ := gridEquiv 3 3
  eQ := bb18QubitEquiv
  HX_eq r q := congrFun (congrFun bb18HX_eq r) q
  HZ_eq r q := congrFun (congrFun bb18HZ_eq r) q

theorem bb18_frame :
    checkCSSLogicalFrame bb18H bb18H bb18LX bb18LZ [0, 1, 2, 3, 4, 5, 6] bb18R
      [0, 1, 2, 3, 4, 5, 6] bb18R = true := by
  decide +kernel

theorem bb18_lowerX : checkDistLower bb18H bb18LZ 4 = true := by
  decide +kernel

theorem bb18_upperX : checkUpperBound bb18H bb18LZ 523 4 = true := by
  decide +kernel

theorem bb18_lowerZ : checkDistLower bb18H bb18LX 4 = true := by
  decide +kernel

theorem bb18_upperZ : checkUpperBound bb18H bb18LX 523 4 = true := by
  decide +kernel

/-- **Kernel-checked `[[18, 4, 4]]` certification of `BB18`**: `rank HX = rank HZ = 7`, `k = 4`,
and `d_X = d_Z = d = 4`, via Formats 1, 3, 5 and 6. -/
theorem bb18_certified :
    (bbHX 3 3 BB18.A BB18.B).rank = 7 ∧
      (bbHZ 3 3 BB18.A BB18.B).rank = 7 ∧
      BB18.css.toStabCode.numLogical = 4 ∧
      BB18.css.xDistance = 4 ∧
      BB18.css.zDistance = 4 ∧
      BB18.css.toStabCode.distance = 4 := by
  obtain ⟨hrX, hrZ, hk, hx, hz, hd⟩ :=
    bb18Bridge.certify_css_params (bbHX_mul_bbHZ_transpose 3 3 BB18.A BB18.B)
      (LX := bb18LX) (LZ := bb18LZ) (selX := [0, 1, 2, 3, 4, 5, 6]) (RX := bb18R)
      (selZ := [0, 1, 2, 3, 4, 5, 6]) (RZ := bb18R) (vX := 523) (vZ := 523) (dX := 4) (dZ := 4)
      rfl bb18_frame bb18_lowerX bb18_upperX bb18_lowerZ bb18_upperZ
  refine ⟨hrX, hrZ, hk, by exact_mod_cast hx, by exact_mod_cast hz, ?_⟩
  change (CSSCode.ofCheck _ _ (bbHX_mul_bbHZ_transpose 3 3 BB18.A BB18.B)).toStabCode.distance = 4
  rw [hd, min_self]
  rfl

/-! ### `rotatedSurfaceCode 1` (`[[9, 1, 3]]`) -/

/-- Flattening of the check indices of `rotatedSurfaceCode 1` to `Fin 4`. -/
def rot1CheckEquiv : (Fin (2 * 1 + 2) × Fin 1) ≃ Fin 4 :=
  finProdFinEquiv

/-- Flattening of the `3 × 3` qubit grid of `rotatedSurfaceCode 1` to `Fin 9`. -/
def rot1QubitEquiv : (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ≃ Fin 9 :=
  finProdFinEquiv

/-- Packed `X`-check matrix of `rotatedSurfaceCode 1`. -/
def rot1HX : PMat 4 9 := ⟨[6, 27, 432, 192], rfl⟩

/-- Packed `Z`-check matrix of `rotatedSurfaceCode 1`. -/
def rot1HZ : PMat 4 9 := ⟨[9, 216, 54, 288], rfl⟩

/-- Right-inverse rank witness for `rot1HX`. -/
def rot1RX : PMat 4 9 := ⟨[3, 1, 17, 64], rfl⟩

/-- Right-inverse rank witness for `rot1HZ`. -/
def rot1RZ : PMat 4 9 := ⟨[1, 9, 2, 34], rfl⟩

/-- Logical `X` frame of `rotatedSurfaceCode 1`. -/
def rot1LX : PMat 1 9 := ⟨[73], rfl⟩

/-- Logical `Z` frame of `rotatedSurfaceCode 1`. -/
def rot1LZ : PMat 1 9 := ⟨[7], rfl⟩

private theorem rot1HX_eq : rotHX 1 = rot1HX.toMatrix.submatrix rot1CheckEquiv rot1QubitEquiv := by
  decide +kernel

private theorem rot1HZ_eq : rotHZ 1 = rot1HZ.toMatrix.submatrix rot1CheckEquiv rot1QubitEquiv := by
  decide +kernel

/-- Packed bridge from `rotHX 1`, `rotHZ 1` to `rot1HX`, `rot1HZ`. -/
def rot1Bridge : CSSBridge (rotHX 1) (rotHZ 1) 4 4 9 where
  HX := rot1HX
  HZ := rot1HZ
  eX := rot1CheckEquiv
  eZ := rot1CheckEquiv
  eQ := rot1QubitEquiv
  HX_eq r q := congrFun (congrFun rot1HX_eq r) q
  HZ_eq r q := congrFun (congrFun rot1HZ_eq r) q

theorem rot1_frame :
    checkCSSLogicalFrame rot1HX rot1HZ rot1LX rot1LZ [0, 1, 2, 3] rot1RX [0, 1, 2, 3] rot1RZ =
      true := by
  decide +kernel

theorem rot1_lowerX : checkDistLower rot1HZ rot1LZ 3 = true := by
  decide +kernel

theorem rot1_upperX : checkUpperBound rot1HZ rot1LZ 73 3 = true := by
  decide +kernel

theorem rot1_lowerZ : checkDistLower rot1HX rot1LX 3 = true := by
  decide +kernel

theorem rot1_upperZ : checkUpperBound rot1HX rot1LX 7 3 = true := by
  decide +kernel

/-- **Kernel-checked `[[9, 1, 3]]` certification of `rotatedSurfaceCode 1`**:
`rank HX = rank HZ = 4`, `k = 1`, and `d_X = d_Z = d = 3`, via Formats 1, 3, 5 and 6. -/
theorem rotatedSurfaceCode1_certified :
    (rotHX 1).rank = 4 ∧
      (rotHZ 1).rank = 4 ∧
      (rotatedSurfaceCode 1).toStabCode.numLogical = 1 ∧
      (rotatedSurfaceCode 1).xDistance = 3 ∧
      (rotatedSurfaceCode 1).zDistance = 3 ∧
      (rotatedSurfaceCode 1).toStabCode.distance = 3 := by
  obtain ⟨hrX, hrZ, hk, hx, hz, hd⟩ :=
    rot1Bridge.certify_css_params (rotHX_mul_rotHZ_transpose 1)
      (LX := rot1LX) (LZ := rot1LZ) (selX := [0, 1, 2, 3]) (RX := rot1RX)
      (selZ := [0, 1, 2, 3]) (RZ := rot1RZ) (vX := 73) (vZ := 7) (dX := 3) (dZ := 3)
      rfl rot1_frame rot1_lowerX rot1_upperX rot1_lowerZ rot1_upperZ
  refine ⟨hrX, hrZ, hk, by exact_mod_cast hx, by exact_mod_cast hz, ?_⟩
  change (CSSCode.ofCheck _ _ (rotHX_mul_rotHZ_transpose 1)).toStabCode.distance = 3
  rw [hd, min_self]
  rfl

/-! ### `d = 3` surface-code phenomenological DEM (`AFT.surfaceCodeAFTDem 2 1`) -/

/-- Syndrome bit of a single-qubit Pauli error `τ` on qubit `q` against the `i`-th check of
`AFT.surfaceCodeChecks m`: `X`-checks detect `Z`/`Y` errors and `Z`-checks detect `X`/`Y` errors. -/
theorem syndrome_surfaceCodeChecks_toPauli (m : ℕ) (q : AFT.SurfaceQubit m)
    (τ : SinglePauliType) (i : Fin (AFT.surfaceNumChecks m)) :
    Pauli.syndrome (AFT.surfaceCodeChecks m) (τ.toPauli q) i =
      Fin.addCases (fun a => if τ = .Z ∨ τ = .Y then AFT.surfaceCodeHX m a q else 0)
        (fun b => if τ = .X ∨ τ = .Y then AFT.surfaceCodeHZ m b q else 0) i := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [Fin.addCases_left]
    cases τ with
    | X =>
      simp [Pauli.syndrome_apply, AFT.surfaceCodeChecks, SinglePauliType.toPauli,
        GenPauli.X_def, GenPauli.toSymp_ofX]
    | Z =>
      simp [Pauli.syndrome_apply, AFT.surfaceCodeChecks, SinglePauliType.toPauli,
        GenPauli.Z_def, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofX, Matrix.row]
    | Y =>
      simp [Pauli.syndrome_apply, AFT.surfaceCodeChecks, SinglePauliType.toPauli,
        Symp.form_apply, GenPauli.toSymp, Matrix.row]
  · rw [Fin.addCases_right]
    cases τ with
    | X =>
      simp [Pauli.syndrome_apply, AFT.surfaceCodeChecks, SinglePauliType.toPauli,
        GenPauli.X_def, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Matrix.row]
    | Z =>
      simp [Pauli.syndrome_apply, AFT.surfaceCodeChecks, SinglePauliType.toPauli,
        GenPauli.Z_def, GenPauli.toSymp_ofZ]
    | Y =>
      simp [Pauli.syndrome_apply, AFT.surfaceCodeChecks, SinglePauliType.toPauli,
        Symp.form_apply, GenPauli.toSymp, Matrix.row]

/-- Enumeration `X ↦ 0`, `Z ↦ 1`, `Y ↦ 2` of the single-qubit Pauli error types. -/
def singlePauliTypeEquiv : SinglePauliType ≃ Fin 3 where
  toFun
    | .X => 0
    | .Z => 1
    | .Y => 2
  invFun i := if i = 0 then .X else if i = 1 then .Z else .Y
  left_inv τ := by cases τ <;> rfl
  right_inv := by decide

/-- Flattening of the `13` qubits of `surfaceCode 2` to `Fin 13`. -/
def surface2QubitEquiv : AFT.SurfaceQubit 2 ≃ Fin 13 :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- Flattening of the `24` detectors `(v, i)` of `AFT.surfaceCodeAFTDem 2 1` to `Fin 24`
(`(v, i) ↦ i + 12 v`). -/
def demConEquiv : (Fin (1 + 1) × Fin (AFT.surfaceNumChecks 2)) ≃ Fin 24 :=
  finProdFinEquiv

/-- Flattening of the `90` fault mechanisms of `AFT.surfaceCodePhenomFaultModel 2 1` to `Fin 90`:
data faults `(u, q, τ) ↦ τ + 3 q + 39 u` and readout faults `(0, j) ↦ 78 + j`. -/
def demVarEquiv : (AFT.surfaceCodePhenomFaultModel 2 1).Mech ≃ Fin 90 :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl (Fin (1 + 1)))
      ((Equiv.prodCongr surface2QubitEquiv singlePauliTypeEquiv).trans finProdFinEquiv)).trans
      finProdFinEquiv)
    (finProdFinEquiv : (Fin 1 × Fin (AFT.surfaceNumChecks 2)) ≃ Fin 12)).trans
    finSumFinEquiv

/-- Packed `24 × 90` check matrix of `AFT.surfaceCodeAFTDem 2 1`. -/
def demH : PMat 24 90 :=
  ⟨[302231454903658098985990, 604462909807321835135024, 1208925819614635617354112,
    2417851639229309890595840, 4835703278458980567900160, 9671406556917445815369728,
    19342813113834067466387501, 38685626227668138959307112, 77371252455336310801979904,
    154742504910672883328667648, 309485009821345111686250496, 618970019642690481141317632,
    302674178453574718062592, 608447420064423011680256, 1212467702774278698041344,
    2446186704506454536093696, 5090717999573304063557632, 9898135596413388553453568,
    19343182048740279997956096, 38688577706917839211855872, 77395233235298463550275584,
    154934351150370105315033088, 309508628138942880364363776, 619158966183472630566223872], rfl⟩

/-- Packed `1 × 90` observable matrix of `AFT.surfaceCodeAFTDem 2 1`. -/
def demL : PMat 1 90 := ⟨[721986064043215365], rfl⟩

private theorem demH_data :
    ∀ (v : Fin (1 + 1)) (i : Fin (AFT.surfaceNumChecks 2)) (u : Fin (1 + 1))
      (q : AFT.SurfaceQubit 2) (τ : SinglePauliType),
      (if v = u then
          Fin.addCases (fun a => if τ = .Z ∨ τ = .Y then AFT.surfaceCodeHX 2 a q else 0)
            (fun b => if τ = .X ∨ τ = .Y then AFT.surfaceCodeHZ 2 b q else 0) i
        else 0) =
        demH.toMatrix (demConEquiv (v, i)) (demVarEquiv (AFT.surfaceCodeDataMech 2 1 u q τ)) := by
  decide +kernel

private theorem demH_ro :
    ∀ (v : Fin (1 + 1)) (i : Fin (AFT.surfaceNumChecks 2)) (t : Fin 1)
      (j : Fin (AFT.surfaceNumChecks 2)),
      (if i = j then
          (if v.val = t.val then (1 : F2) else 0) + (if v.val = t.val + 1 then 1 else 0)
        else 0) =
        demH.toMatrix (demConEquiv (v, i)) (demVarEquiv (AFT.surfaceCodeRoMech 2 1 t j)) := by
  decide +kernel

private theorem demL_data :
    ∀ (u : Fin (1 + 1)) (q : AFT.SurfaceQubit 2) (τ : SinglePauliType),
      (if τ = .X ∨ τ = .Y then AFT.surfaceCodeZLog 2 q else 0) =
        demL.toMatrix (finOneEquiv.symm ()) (demVarEquiv (AFT.surfaceCodeDataMech 2 1 u q τ)) := by
  decide +kernel

private theorem demL_ro :
    ∀ (t : Fin 1) (j : Fin (AFT.surfaceNumChecks 2)),
      (0 : F2) =
        demL.toMatrix (finOneEquiv.symm ()) (demVarEquiv (AFT.surfaceCodeRoMech 2 1 t j)) := by
  decide +kernel

/-- Packed bridge from the `d = 3` surface-code phenomenological DEM to `(demH, demL)`. -/
def demBridge : DistBridge (AFT.surfaceCodeAFTDem 2 1) 24 1 90 where
  H := demH
  L := demL
  eCon := demConEquiv
  eObs := finOneEquiv.symm
  eVar := demVarEquiv
  H_eq := by
    rintro ⟨v, i⟩ (⟨u, q, τ⟩ | ⟨t, j⟩)
    · have h := AFT.surfaceCodeAFTDem_H_data 2 1 u v q τ i
      rw [syndrome_surfaceCodeChecks_toPauli] at h
      exact h.trans (demH_data v i u q τ)
    · exact (AFT.surfaceCodeAFTDem_H_ro 2 1 t j i v).trans (demH_ro v i t j)
  L_eq := by
    rintro ⟨⟩ (⟨u, q, τ⟩ | ⟨t, j⟩)
    · exact (AFT.surfaceCodeAFTDem_L_data 2 1 u q τ).trans (demL_data u q τ)
    · exact (AFT.surfaceCodeAFTDem_L_ro 2 1 t j).trans (demL_ro t j)

theorem dem_lower : checkDistLower demH demL 3 = true := by
  decide +kernel

theorem dem_upper : checkUpperBound demH demL 73 3 = true := by
  decide +kernel

/-- **Kernel-checked exact spacetime fault distance of the `d = 3` surface-code
phenomenological DEM** (`24` detectors, `90` fault mechanisms): `faultMinWt = 3`, via Formats 5
and 6 transported along `demBridge`. -/
theorem surfaceCodeAFTDem_d3_faultMinWt_eq_three :
    faultMinWt (AFT.surfaceCodeMemoryCircuit 2 1) (AFT.surfaceCodeMemoryDetectors 2 1)
      (AFT.surfaceCodePhenomFaultModel 2 1) = 3 := by
  have h := DistBridge.faultMinWt_eq_of_certs (c := AFT.surfaceCodeMemoryCircuit 2 1)
    (δ := AFT.surfaceCodeMemoryDetectors 2 1) (Λ := AFT.surfaceCodePhenomFaultModel 2 1)
    demBridge dem_lower dem_upper
  exact_mod_cast h

end CertBench

end FTQCLean.Cert
