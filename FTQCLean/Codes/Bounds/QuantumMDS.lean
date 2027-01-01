/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.Counting
import FTQCLean.Stabilizer.Hilbert.Detection
/-!
# Quantum MDS codes and perfect quantum codes

Codes that meet the quantum Singleton bound or the quantum Hamming bound with equality.

* A code `Q` on `n` sites of local dimension `q`, of dimension `K ≥ 2`, is **quantum MDS** if it
  has distance at least `δ + 1` with `K q^(2 δ) = q^n`; for `K = q^k` this is
  `k = n - 2 (d - 1)`. By the quantum Singleton bound (`QCode.singleton_bound`) its distance is
  then exactly `δ + 1` (`QCode.IsQuantumMDS.distance_eq`).
* A code is **perfect** for radius `t` if it has distance at least `2 t + 1` and
  `K ∑_{j ≤ t} (n choose j) (q² - 1)^j = q^n`: the images of the code under a basis of the
  errors on at most `t` sites fill the whole space. For codes that are not degenerate for these
  errors this is equality in the quantum Hamming bound (`QCode.hamming_bound`).

Both notions are stated once for general codes (`QCode`, any subspace of the register) and
once for qubit stabilizer codes (`StabCode`), where they read `k + 2 δ = n` and
`(∑_{j ≤ t} (n choose j) 3^j) 2^k = 2^n`; the two agree on the code space of a stabilizer.

Source: E. Knill and R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A 55
(1997), 900-911 (the quantum Singleton bound and quantum MDS codes); E. M. Rains, *Nonbinary
quantum codes*, IEEE Trans. Inform. Theory 45 (1999), 1827-1832 (quantum MDS codes);
Gottesman, Section 7.2 (Theorems 7.2 and 7.3), pp. 111-112; A. R. Calderbank, E. M. Rains,
P. W. Shor and N. J. A. Sloane, *Quantum error correction via codes over GF(4)*, IEEE Trans.
Inform. Theory 44 (1998), 1369-1387 (perfect codes).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_mds>

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_perfect>

## Main definitions

* `QCode.IsQuantumMDS Q`, `StabCode.IsQuantumMDS S`: equality in the quantum Singleton bound.
* `QCode.IsQuantumPerfect Q t`, `StabCode.IsQuantumPerfect S t`: equality in the quantum Hamming
  bound.

## Main statements

* `QCode.IsQuantumMDS.distance_eq`, `StabCode.IsQuantumMDS.distance_eq`: a quantum MDS code has
  distance exactly `δ + 1`.
* `StabCode.isQuantumMDS_codeSpace_iff`, `StabCode.isQuantumPerfect_codeSpace_iff`: the
  stabilizer and the Hilbert-space notions agree.
* `QCode.isQuantumPerfect_iff_le`, `StabCode.isQuantumPerfect_iff_le`: for a code that is not
  degenerate, perfect means that the quantum Hamming bound holds with equality.
-/

open Module

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

/-- The code `Q` on `n` sites of local dimension `q` is **quantum maximum distance separable**:
it has dimension `K ≥ 2` and distance at least `δ + 1` with `K q^(2 δ) = q^n`, equality in the
quantum Singleton bound `QCode.singleton_bound` (Knill-Laflamme 1997; Rains 1999; Gottesman,
Theorem 7.3, p. 112).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_mds> -/
def IsQuantumMDS (Q : QCode (ι → α)) : Prop :=
  2 ≤ finrank ℂ Q ∧ ∃ δ : ℕ, DistGE Q (δ + 1) ∧
    finrank ℂ Q * Fintype.card α ^ (2 * δ) = Fintype.card α ^ Fintype.card ι

/-- A quantum MDS code has distance exactly `δ + 1`: a larger distance would violate the
quantum Singleton bound. -/
theorem IsQuantumMDS.distance_eq {Q : QCode (ι → α)} (hQ : IsQuantumMDS Q) {δ : ℕ}
    (hd : DistGE Q (δ + 1))
    (hK : finrank ℂ Q * Fintype.card α ^ (2 * δ) = Fintype.card α ^ Fintype.card ι) :
    distance Q = ((δ + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (le_distance_iff.2 hd)
  by_contra hlt
  have h2 : DistGE Q (δ + 1 + 1) :=
    le_distance_iff.1 (Order.add_one_le_of_lt (not_le.1 hlt) |>.trans_eq' (by push_cast; rfl))
  have hs := singleton_bound hQ.1 h2
  rw [show 2 * (δ + 1) = 2 * δ + 2 by ring, pow_add, ← mul_assoc, hK] at hs
  have hKle : finrank ℂ Q ≤ Fintype.card α ^ Fintype.card ι := by
    simpa [finrank_fintype_fun_eq_card] using Submodule.finrank_le Q
  have h2K := hQ.1
  have hq : 2 ≤ Fintype.card α := by
    by_contra h
    have : Fintype.card α ^ Fintype.card ι ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
    omega
  have hq2 : 4 ≤ Fintype.card α ^ 2 := by nlinarith
  nlinarith

/-- The code `Q` on `n` sites of local dimension `q` is **perfect** for radius `t`: it has
distance at least `2 t + 1` and `K ∑_{j ≤ t} (n choose j) (q² - 1)^j = q^n`, so that the images
of the code under the errors on at most `t` sites fill the whole space. For codes that are not
degenerate for these errors this is equality in the quantum Hamming bound `QCode.hamming_bound`
(Gottesman, Theorem 7.2, p. 111; Calderbank-Rains-Shor-Sloane 1998).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_perfect> -/
def IsQuantumPerfect (Q : QCode (ι → α)) (t : ℕ) : Prop :=
  DistGE Q (2 * t + 1) ∧
    finrank ℂ Q * ∑ j ∈ Finset.range (t + 1),
      (Fintype.card ι).choose j * (Fintype.card α ^ 2 - 1) ^ j =
      Fintype.card α ^ Fintype.card ι

/-- A code of distance at least `2 t + 1` that is not degenerate for the errors on `t` sites
is perfect exactly when its dimension times the number of independent errors reaches `q^n`,
the quantum Hamming bound (`QCode.hamming_bound`) with equality. -/
theorem isQuantumPerfect_iff_le {Q : QCode (ι → α)} {t : ℕ} (h : DistGE Q (2 * t + 1))
    (hnd : ¬ IsDegenerateFor Q t) :
    IsQuantumPerfect Q t ↔ Fintype.card α ^ Fintype.card ι ≤ finrank ℂ Q *
      ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * (Fintype.card α ^ 2 - 1) ^ j :=
  ⟨fun hp => hp.2.ge, fun hle => ⟨h, le_antisymm (hamming_bound h hnd) hle⟩⟩

end QCode

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The qubit stabilizer `S` is **quantum MDS**: it encodes `k ≥ 1` qubits and has distance at
least `δ + 1` with `k + 2 δ = n`, equality in the quantum Singleton bound
(`StabCode.singleton_bound`; Gottesman, Theorem 7.3, p. 112; Rains 1999).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_mds> -/
def IsQuantumMDS (S : StabCode ι) : Prop :=
  1 ≤ S.numLogical ∧ ∃ δ : ℕ, S.DistGE (δ + 1) ∧ S.numLogical + 2 * δ = Fintype.card ι

/-- The qubit stabilizer `S` is **perfect** for radius `t`: it has distance at least `2 t + 1`
and `(∑_{j ≤ t} (n choose j) 3^j) 2^k = 2^n`, equality in the quantum Hamming bound
(`StabCode.hamming_bound`; Gottesman, Theorem 7.2, p. 111).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_perfect> -/
def IsQuantumPerfect (S : StabCode ι) (t : ℕ) : Prop :=
  S.DistGE (2 * t + 1) ∧
    (∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ S.numLogical =
      2 ^ Fintype.card ι

variable [DecidableEq ι]

/-- A stabilizer is quantum MDS exactly when its code space is. -/
theorem isQuantumMDS_codeSpace_iff (S : StabCode ι) :
    QCode.IsQuantumMDS (α := F2) S.codeSpace ↔ S.IsQuantumMDS := by
  simp only [QCode.IsQuantumMDS, IsQuantumMDS, S.finrank_codeSpace, ZMod.card,
    distGE_codeSpace_iff]
  refine and_congr ?_ (exists_congr fun δ => and_congr_right fun _ => ?_)
  · constructor
    · intro h
      by_contra h0
      rw [Nat.lt_one_iff.1 (not_le.1 h0)] at h
      simp at h
    · intro h
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ S.numLogical := Nat.pow_le_pow_right (by norm_num) h
  · rw [← pow_add]
    exact Nat.pow_right_inj (le_refl 2)

/-- A stabilizer is perfect for radius `t` exactly when its code space is. -/
theorem isQuantumPerfect_codeSpace_iff (S : StabCode ι) (t : ℕ) :
    QCode.IsQuantumPerfect (α := F2) S.codeSpace t ↔ S.IsQuantumPerfect t := by
  simp only [QCode.IsQuantumPerfect, IsQuantumPerfect, S.finrank_codeSpace, ZMod.card,
    distGE_codeSpace_iff]
  rw [mul_comm (2 ^ S.numLogical)]
  rfl

omit [DecidableEq ι] in
/-- A quantum MDS stabilizer has distance exactly `δ + 1`. -/
theorem IsQuantumMDS.distance_eq {S : StabCode ι} (hS : S.IsQuantumMDS) {δ : ℕ}
    (hd : S.DistGE (δ + 1)) (hk : S.numLogical + 2 * δ = Fintype.card ι) :
    S.distance = ((δ + 1 : ℕ) : ℕ∞) := by
  classical
  rw [← distance_codeSpace]
  refine ((isQuantumMDS_codeSpace_iff S).2 hS).distance_eq (distGE_codeSpace_iff.2 hd) ?_
  rw [S.finrank_codeSpace, ZMod.card, ← pow_add, hk]

omit [DecidableEq ι] in
/-- A stabilizer of distance at least `2 t + 1` that is not degenerate for the errors of
weight at most `t` is perfect exactly when `2^n ≤ (∑_{j ≤ t} (n choose j) 3^j) 2^k`, the
quantum Hamming bound (`StabCode.hamming_bound`) with equality. -/
theorem isQuantumPerfect_iff_le {S : StabCode ι} {t : ℕ} (h : S.DistGE (2 * t + 1))
    (hnd : ¬ S.IsDegenerateFor t) :
    S.IsQuantumPerfect t ↔ 2 ^ Fintype.card ι ≤
      (∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ S.numLogical :=
  ⟨fun hp => hp.2.ge, fun hle => ⟨h, le_antisymm (hamming_bound h hnd) hle⟩⟩

end StabCode
