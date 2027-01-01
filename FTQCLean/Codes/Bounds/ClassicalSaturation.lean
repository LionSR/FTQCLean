/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Bounds.HammingAndGilbertVarshamov
import FTQCLean.Classical.Bounds.Griesmer
import FTQCLean.Classical.Bounds.Plotkin
import FTQCLean.Classical.Algebraic.ReedSolomon
import FTQCLean.Codes.Classical.Hamming743
/-!
# Classical codes that meet the Hamming, Singleton, Griesmer and Plotkin bounds

Which of the classical codes of the library meet the bounds of
`FTQCLean.Classical.Bounds.HammingAndGilbertVarshamov` (Hamming),
`FTQCLean.Classical.Bounds.Singleton` (Singleton), `FTQCLean.Classical.Bounds.Griesmer` (Griesmer)
and `FTQCLean.Classical.Bounds.Plotkin` (Plotkin) with equality.

* **Perfect codes** (`ClassicalCode.IsPerfect`): the binary repetition codes of odd length
  `2 t + 1` (radius `t`) and the binary Hamming codes (radius one, from
  `Matrix.IsHammingMatrix.isPerfect`).
* **MDS codes** (`LinearCode.IsMDS`): besides the repetition codes and the Reed-Solomon codes,
  the parity-check codes `[n, n - 1, 2]`, duals of the repetition codes.
* **Griesmer codes** (`LinearCode.MeetsGriesmer`, equality in the Griesmer bound): the
  repetition codes, the binary simplex codes `[2^r - 1, r, 2^(r - 1)]`, the `[7, 4, 3]` Hamming
  code, and every MDS code whose length is at most the size of the field (so every
  Reed-Solomon code).
* **The Plotkin bound** holds with equality for the `q`-ary repetition codes and for the binary
  simplex codes.

Source: F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 1,
§§5-6 (perfect codes), Ch. 2, §2 (Plotkin), Ch. 11, §2 (MDS codes), Ch. 17, §6 (Griesmer);
Gottesman, Sections 4.5.1 and 4.5.3 (Definition 4.14, Definition 4.15 and the examples after
them).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/perfect>

Error Correction Zoo: <https://errorcorrectionzoo.org/c/mds>

Error Correction Zoo: <https://errorcorrectionzoo.org/c/griesmer>

## Main definitions

* `LinearCode.MeetsGriesmer C`: `C` meets the Griesmer bound with equality.

## Main statements

* `LinearCode.isPerfect_repetitionCode`, `isPerfect_binaryHammingCode`.
* `LinearCode.isMDS_dual_repetitionCode`.
* `LinearCode.meetsGriesmer_repetitionCode`, `meetsGriesmer_dual_binaryHammingCode`,
  `Hamming743.meetsGriesmer`, `Hamming743.meetsGriesmer_dual`, `LinearCode.IsMDS.meetsGriesmer`,
  `meetsGriesmer_reedSolomon`.
* `LinearCode.plotkin_eq_repetitionCode`, `plotkin_eq_dual_binaryHammingCode`.
-/

open Finset Function Module

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι]

omit [DecidableEq K] [Fintype ι] in
/-- A linear code over a field with `q` elements has `q ^ k` words. -/
theorem ncard_eq_pow_finrank [Finite ι] (C : LinearCode K ι) :
    (C : Set (ι → K)).ncard = Fintype.card K ^ finrank K C := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Module.natCard_eq_pow_finrank (K := K) (V := C)

/-! ### Perfect codes -/

/-- **The binary repetition code of odd length `2 t + 1` is perfect** with radius `t`:
`2 ∑_{j ≤ t} (2 t + 1 choose j) = 2^(2 t + 1)` (MacWilliams-Sloane, Ch. 1, §5; Gottesman, text
after Definition 4.14, p. 73).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/repetition> -/
theorem isPerfect_repetitionCode {ι : Type*} [Fintype ι] {t : ℕ}
    (hn : Fintype.card ι = 2 * t + 1) :
    ClassicalCode.IsPerfect (repetitionCode (ZMod 2) ι : Set (ι → ZMod 2)) t := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨by rw [minDist_repetitionCode, hn], ?_⟩
  rw [ncard_eq_pow_finrank, finrank_repetitionCode, ZMod.card, hammingBallCard, hn]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, one_pow, one_mul]
  rw [Nat.sum_range_choose_halfway, pow_succ 2 (2 * t), pow_mul]
  norm_num [mul_comm]

/-! ### MDS codes -/

omit [Fintype K] in
/-- **The parity-check codes `[n, n - 1, 2]` are MDS**, as duals of the repetition codes
(MacWilliams-Sloane, Ch. 11, §2; Gottesman, Theorem 4.20, p. 75).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/q-ary_parity_check> -/
theorem isMDS_dual_repetitionCode (hn : 2 ≤ Fintype.card ι) :
    (repetitionCode K ι).dual.IsMDS := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact isMDS_repetitionCode.dual (by rw [finrank_repetitionCode]; omega)

/-! ### Griesmer codes -/

/-- The linear code `C` **meets the Griesmer bound** with equality: its distance `d` is finite
and `∑_{i < k} ⌈d / q^i⌉ = n` (MacWilliams-Sloane, Ch. 17, §6).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/griesmer> -/
def MeetsGriesmer (C : LinearCode K ι) : Prop :=
  ∃ d : ℕ, ClassicalCode.minDist (C : Set (ι → K)) = d ∧
    griesmerSum (Fintype.card K) (finrank K C) d = Fintype.card ι

theorem meetsGriesmer_of_hasParams {C : LinearCode K ι} {n k d : ℕ} (h : C.HasParams n k d)
    (hg : griesmerSum (Fintype.card K) k d = n) : C.MeetsGriesmer :=
  ⟨d, h.minDist_eq, by rw [h.finrank_eq, hg, h.card_index]⟩

/-- **The repetition codes `[n, 1, n]` meet the Griesmer bound.** -/
theorem meetsGriesmer_repetitionCode [Nonempty ι] : (repetitionCode K ι).MeetsGriesmer :=
  ⟨_, minDist_repetitionCode, by simp [griesmerSum, finrank_repetitionCode]⟩

theorem one_ceilDiv {a : ℕ} (ha : 0 < a) : 1 ⌈/⌉ a = 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel_left, Nat.div_self ha]

theorem ceilDiv_eq_one {a d : ℕ} (hd : 0 < d) (hda : d ≤ a) : d ⌈/⌉ a = 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem griesmerSum_one {q : ℕ} (hq : 0 < q) (k : ℕ) : griesmerSum q k 1 = k := by
  simp [griesmerSum, one_ceilDiv (pow_pos hq _)]

/-- **An MDS code of length at most `q` meets the Griesmer bound**: for `d ≤ q` the Griesmer
sum of an `[n, k, n - k + 1]` code is `d + (k - 1) = n`. -/
theorem IsMDS.meetsGriesmer {C : LinearCode K ι} (hC : C.IsMDS) (hC0 : C ≠ ⊥)
    (hq : Fintype.card ι ≤ Fintype.card K) : C.MeetsGriesmer := by
  obtain ⟨x, hx, hx0, hd⟩ := exists_hammingNorm_eq_minDist C hC0
  refine ⟨_, hd, ?_⟩
  have hmds : hammingNorm x + finrank K C = Fintype.card ι + 1 := by
    have := hC
    rw [IsMDS, hd] at this
    exact_mod_cast this
  have hk : 1 ≤ finrank K C := Nat.one_le_iff_ne_zero.2 fun h =>
    hC0 (Submodule.finrank_eq_zero.1 h)
  have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.2 hx0
  have hqpos : 0 < Fintype.card K := Fintype.card_pos
  obtain ⟨k, hk'⟩ : ∃ k, finrank K C = k + 1 := ⟨finrank K C - 1, by omega⟩
  rw [hk', griesmerSum_succ hqpos, ceilDiv_eq_one hpos (by omega), griesmerSum_one hqpos]
  omega

/-- **Reed-Solomon codes meet the Griesmer bound**: they are MDS and have length at most `q`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/reed_solomon> -/
theorem meetsGriesmer_reedSolomon {α : ι → K} (hα : Injective α) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) : (reedSolomon α k).MeetsGriesmer := by
  refine (isMDS_reedSolomon hα hk1 hk).meetsGriesmer (fun h => ?_)
    (Fintype.card_le_of_injective α hα)
  have := finrank_reedSolomon hα hk
  rw [h, finrank_bot] at this
  omega

/-! ### The Plotkin bound with equality -/

omit [DecidableEq K] in
/-- **The `q`-ary repetition code meets the Plotkin bound**: `q n (q - 1) = (q - 1) n q`. -/
theorem plotkin_eq_repetitionCode [Nonempty ι] :
    Fintype.card K * Fintype.card ι * ((repetitionCode K ι : Set (ι → K)).ncard - 1) =
      (Fintype.card K - 1) * Fintype.card ι * (repetitionCode K ι : Set (ι → K)).ncard := by
  rw [ncard_eq_pow_finrank, finrank_repetitionCode, pow_one]
  ring

end LinearCode

/-! ### Binary Hamming and simplex codes -/

section Hamming

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- **The binary Hamming codes are perfect** (MacWilliams-Sloane, Ch. 1, §7; Gottesman, text
after Definition 4.14, p. 73).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming> -/
theorem isPerfect_binaryHammingCode :
    ClassicalCode.IsPerfect (binaryHammingCode κ : Set ({v : κ → ZMod 2 // v ≠ 0} → ZMod 2)) 1 :=
  (isHammingMatrix_binaryHammingMatrix κ).isPerfect

/-- The Griesmer sum of the binary simplex code: `∑_{i ≤ r} ⌈2^r / 2^i⌉ + 1 = 2^(r + 1)`. -/
theorem griesmerSum_two_pow (r : ℕ) :
    LinearCode.griesmerSum 2 (r + 1) (2 ^ r) + 1 = 2 ^ (r + 1) := by
  induction r with
  | zero => simp [LinearCode.griesmerSum]
  | succ r ih =>
    rw [LinearCode.griesmerSum_succ (by norm_num),
      show 2 ^ (r + 1) ⌈/⌉ 2 = 2 ^ r by
        rw [Nat.ceilDiv_eq_add_pred_div, pow_succ]
        omega]
    rw [pow_succ 2 (r + 1)]
    omega

/-- **The binary simplex codes `[2^r - 1, r, 2^(r - 1)]` meet the Griesmer bound**
(MacWilliams-Sloane, Ch. 17, §6).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/simplex> -/
theorem meetsGriesmer_dual_binaryHammingCode [Nonempty κ] :
    (binaryHammingCode κ).dual.MeetsGriesmer := by
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card κ = r + 1 := ⟨Fintype.card κ - 1, by
    have := Fintype.card_pos (α := κ)
    omega⟩
  have h := griesmerSum_two_pow r
  refine LinearCode.meetsGriesmer_of_hasParams
    (hasParams_dual_binaryHammingCode κ (n := 2 ^ (r + 1) - 1) (d := 2 ^ r)
      (by rw [hr]; have := Nat.one_le_two_pow (n := r + 1); omega)
      (by rw [hr, pow_succ]; ring)) ?_
  rw [ZMod.card, hr]
  omega

/-- **The binary simplex codes meet the Plotkin bound**: with `K = 2^r` words of length
`2^r - 1` and distance `2^(r - 1)`, `2 · 2^(r - 1) (2^r - 1) = (2^r - 1) 2^r`. -/
theorem plotkin_eq_dual_binaryHammingCode [Nonempty κ] {n d : ℕ}
    (hn : n + 1 = 2 ^ Fintype.card κ) (hd : 2 * d = 2 ^ Fintype.card κ) :
    2 * d * (((binaryHammingCode κ).dual : Set ({v : κ → ZMod 2 // v ≠ 0} → ZMod 2)).ncard - 1) =
      (2 - 1) * n *
        ((binaryHammingCode κ).dual : Set ({v : κ → ZMod 2 // v ≠ 0} → ZMod 2)).ncard := by
  have h := hasParams_dual_binaryHammingCode κ hn hd
  rw [LinearCode.ncard_eq_pow_finrank, h.finrank_eq, ZMod.card, ← hd,
    show n = 2 * d - 1 by omega, show (2 : ℕ) - 1 = 1 from rfl, one_mul, mul_comm]

end Hamming

namespace Hamming743

/-- **The `[7, 4, 3]` Hamming code meets the Griesmer bound**: `3 + 2 + 1 + 1 = 7`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming743> -/
theorem meetsGriesmer : code.MeetsGriesmer :=
  LinearCode.meetsGriesmer_of_hasParams hasParams (by decide)

/-- The `[7, 3, 4]` simplex code meets the Griesmer bound: `4 + 2 + 1 = 7`. -/
theorem meetsGriesmer_dual : code.dual.MeetsGriesmer :=
  LinearCode.meetsGriesmer_of_hasParams hasParams_dual (by decide)

end Hamming743
