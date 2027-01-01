/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bounds.QuantumMDS
import FTQCLean.Codes.Quantum.Small.CanonicalCodes
import FTQCLean.Stabilizer.Qudit.PrimePower
import FTQCLean.Stabilizer.Qudit.CodeFamilies
/-!
# Quantum codes that meet the quantum Singleton and Hamming bounds

Which of the stabilizer codes of the library are quantum MDS (`StabCode.IsQuantumMDS`) or
perfect (`StabCode.IsQuantumPerfect`):

* the five-qubit code `[[5, 1, 3]]` is both quantum MDS and perfect, in its cyclic and in its
  `GF(4)` presentation;
* the `[[4, 2, 2]]` code and, more generally, the `[[n, n - 2, 2]]` codes for every even
  `n ≥ 4` are quantum MDS;
* the `GF(4)` quantum Hamming codes `[[(4^r - 1) / 3, (4^r - 1) / 3 - 2 r, 3]]` are perfect;
* the Steane code `[[7, 1, 3]]` and the Shor code `[[9, 1, 3]]` are neither: for the Steane
  code `(1 + 3 · 7) 2 = 44 < 2^7`.

Source: Gottesman, Section 7.2 (Theorems 7.2 and 7.3 and the examples after them),
pp. 111-113; Theorem 5.4 (p. 84) for the `GF(4)` Hamming codes; Calderbank-Rains-Shor-Sloane,
*Quantum error correction via codes over GF(4)* (1998), for perfect codes; Rains, *Nonbinary
quantum codes* (1999), for quantum MDS codes.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_mds>

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_perfect>

## Main statements

* `StabCode.IsQuantumPerfect.two_mul_add_one_le_distance`: the radius of a perfect code is
  bounded by its distance.
* `FiveQubit513.isQuantumMDS_cyclic`, `FiveQubit513.isQuantumPerfect_cyclic` (and the `ofGF4`
  versions and the Hilbert-space versions on the code space).
* `Code422.isQuantumMDS_code`, `EvenQubitDistTwo.isQuantumMDS_code`.
* `GF4Hamming.isQuantumPerfect_code`.
* `Steane713.not_isQuantumPerfect`, `Steane713.not_isQuantumMDS`,
  `Shor913.not_isQuantumPerfect`, `Shor913.not_isQuantumMDS`.
-/

open Finset

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The radius of a perfect code is bounded by its distance. -/
theorem IsQuantumPerfect.two_mul_add_one_le_distance {S : StabCode ι} {t : ℕ}
    (h : S.IsQuantumPerfect t) : ((2 * t + 1 : ℕ) : ℕ∞) ≤ S.distance :=
  le_distance_iff.2 h.1

/-- A stabilizer of distance three is perfect at most for radius one. -/
theorem IsQuantumPerfect.le_one_of_distance_eq_three {S : StabCode ι} {t : ℕ}
    (h : S.IsQuantumPerfect t) (hd : S.distance = 3) : t ≤ 1 := by
  have := h.two_mul_add_one_le_distance
  rw [hd] at this
  have : 2 * t + 1 ≤ 3 := by exact_mod_cast this
  omega

end StabCode

namespace FiveQubit513

/-- **The five-qubit code is quantum MDS**: `1 + 2 (3 - 1) = 5`
(Gottesman, text after Theorem 7.3, p. 112).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_5_1_3> -/
theorem isQuantumMDS_cyclic : cyclic.IsQuantumMDS :=
  ⟨by rw [numLogical_cyclic], 2, distGE_cyclic, singleton_bound_cyclic_eq⟩

/-- **The five-qubit code is perfect**: `(1 + 5 · 3) 2^1 = 2^5`
(Gottesman, text after Theorem 7.2, p. 111).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_5_1_3> -/
theorem isQuantumPerfect_cyclic : cyclic.IsQuantumPerfect 1 :=
  ⟨distGE_cyclic, hamming_bound_cyclic_eq⟩

/-- The `GF(4)` presentation of the five-qubit code is quantum MDS. -/
theorem isQuantumMDS_ofGF4 : ofGF4.IsQuantumMDS :=
  ⟨by rw [numLogical_ofGF4], 2, distGE_ofGF4, singleton_bound_ofGF4_eq⟩

/-- The `GF(4)` presentation of the five-qubit code is perfect. -/
theorem isQuantumPerfect_ofGF4 : ofGF4.IsQuantumPerfect 1 :=
  ⟨distGE_ofGF4, hamming_bound_ofGF4_eq⟩

/-- The code space of the five-qubit code is a quantum MDS `((5, 2, 3))` code. -/
theorem isQuantumMDS_codeSpace_cyclic : QCode.IsQuantumMDS (α := F2) cyclic.codeSpace :=
  (StabCode.isQuantumMDS_codeSpace_iff cyclic).2 isQuantumMDS_cyclic

/-- The code space of the five-qubit code is perfect for one error. -/
theorem isQuantumPerfect_codeSpace_cyclic :
    QCode.IsQuantumPerfect (α := F2) cyclic.codeSpace 1 :=
  (StabCode.isQuantumPerfect_codeSpace_iff cyclic 1).2 isQuantumPerfect_cyclic

end FiveQubit513

namespace Code422

/-- **The `[[4, 2, 2]]` code is quantum MDS**: `2 + 2 (2 - 1) = 4`
(Gottesman, Section 7.2, p. 113).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_4_2_2> -/
theorem isQuantumMDS_code : code.IsQuantumMDS :=
  ⟨by rw [numLogical_code]; omega, 1, distGE_code, singleton_bound_eq⟩

end Code422

namespace EvenQubitDistTwo

variable {ι : Type*} [Fintype ι]

/-- **The `[[n, n - 2, 2]]` codes are quantum MDS** for every even `n ≥ 4`:
`(n - 2) + 2 (2 - 1) = n` (Gottesman, Section 7.2, p. 113).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/iceberg> -/
theorem isQuantumMDS_code (hn : Even (Fintype.card ι)) (h4 : 4 ≤ Fintype.card ι) :
    (code hn).IsQuantumMDS := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hk := numLogical_code hn
  exact ⟨by omega, 1, distGE_two hn, by omega⟩

end EvenQubitDistTwo

namespace GF4Hamming

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {H : Matrix κ ι GF4}

/-- **The `GF(4)` quantum Hamming codes are perfect**: `(1 + 3 n) 2^(n - 2 r) = 4^r 2^(n - 2 r)
= 2^n` for `3 n + 1 = 4^r` (Gottesman, Theorem 5.4, p. 84, and Theorem 7.2, p. 111).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_perfect> -/
theorem isQuantumPerfect_code (hH : H.IsHammingMatrix) (hr : 2 ≤ Fintype.card κ) :
    (code hH hr).IsQuantumPerfect 1 := by
  refine ⟨StabCode.le_distance_iff.1 (by rw [distance_code hH hr]; rfl), ?_⟩
  have h1 := three_mul_card_add_one hH
  have h2 := numLogical_code hH hr
  have hsum : ∑ j ∈ range (1 + 1), (Fintype.card ι).choose j * 3 ^ j =
      4 ^ Fintype.card κ := by
    simp [sum_range_succ]
    omega
  rw [hsum, ← h2, pow_add, pow_mul, mul_comm]
  norm_num

end GF4Hamming

namespace Steane713

/-- **The Steane code is not perfect**: for one error `(1 + 3 · 7) 2 = 44 < 2^7`
(Gottesman, text after Theorem 7.2, p. 111).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/steane> -/
theorem not_isQuantumPerfect (t : ℕ) : ¬ code.IsQuantumPerfect t := by
  intro h
  have ht := h.le_one_of_distance_eq_three distance_code
  have h2 := h.2
  rw [numLogical_code, Fintype.card_fin] at h2
  interval_cases t <;> simp [sum_range_succ] at h2

/-- The Steane code is not quantum MDS: `1 + 2 (3 - 1) = 5 < 7`. -/
theorem not_isQuantumMDS : ¬ code.IsQuantumMDS := by
  rintro ⟨-, δ, hd, hk⟩
  rw [numLogical_code, Fintype.card_fin] at hk
  have := StabCode.le_distance_iff.2 hd
  rw [distance_code] at this
  have : δ + 1 ≤ 3 := by exact_mod_cast this
  omega

end Steane713

namespace Shor913

/-- The Shor code is not perfect: for one error `(1 + 3 · 9) 2 = 56 < 2^9`. -/
theorem not_isQuantumPerfect (t : ℕ) : ¬ code.IsQuantumPerfect t := by
  intro h
  have ht := h.le_one_of_distance_eq_three distance_code
  have h2 := h.2
  rw [numLogical_code, card_index] at h2
  interval_cases t <;> simp [sum_range_succ] at h2

/-- The Shor code is not quantum MDS: `1 + 2 (3 - 1) = 5 < 9`. -/
theorem not_isQuantumMDS : ¬ code.IsQuantumMDS := by
  rintro ⟨-, δ, hd, hk⟩
  rw [numLogical_code, card_index] at hk
  have := StabCode.le_distance_iff.2 hd
  rw [distance_code] at this
  have : δ + 1 ≤ 3 := by exact_mod_cast this
  omega

end Shor913
