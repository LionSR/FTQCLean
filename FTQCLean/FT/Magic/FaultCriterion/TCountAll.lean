/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.FaultCriterion.TCount
import FTQCLean.Quantum.Code.Rains.Final
import FTQCLean.Quantum.Code.Rains.EvenFinal
import FTQCLean.Quantum.Code.Rains.MoreoverAll
import FTQCLean.Stabilizer.Bounds.DegenerateHamming

/-!
# Unbounded-distance gate lower bounds for magic-state distillation and cultivation

`FTQCLean.FT.Magic.FaultCriterion.TCount` proved `FaultCriterion.card_gates_ge_rains` for
`1 ≤ t ≤ 7` (odd `d ≤ 15`: at least `3d − 4` gates; even `d ≤ 16`: at least `3d − 6` gates) using
the small shadow certificates of `FTQCLean.Stabilizer.Bounds.RainsSmall`.

Using the all-distance Rains Theorem 15 bounds (`QCode.six_mul_sub_one_le_card_of_distGE`,
`QCode.six_mul_add_four_le_card_of_distGE_even`, `QCode.not_distGE_of_card_eq_six_mul_sub_one`)
and the unrestricted quantum Hamming bound (`StabCode.hamming_bound_rank`), this file removes the
`d ≤ 16` ceiling completely and sharpens both the even-distance and multi-logical-qubit bounds
for Theorem 3 / Corollary 21 of arXiv:2611.24852:

* `FaultCriterion.card_gates_ge_rains_odd`: for **every** `t ≥ 1` (`d = 2t + 1`), at least
  `6t − 1 = 3d − 4` diagonal non-Clifford gates.
* `FaultCriterion.card_gates_ge_rains_even`: for **every** `t ≥ 0` (`d = 2t + 2`), at least
  `6t + 4 = 3d − 2` diagonal non-Clifford gates (improving `3d − 6` by `+4` gates at every even
  distance).
* `FaultCriterion.card_gates_ge_rains_multiLogical`: for **every** `t ≥ 1` and `k ≥ 2` encoded
  qubits (`K ≥ 4`), at least `6t = 3d − 3` diagonal non-Clifford gates (via Rains' "Moreover"
  exclusion of `((6t − 1, K ≥ 3, 2t + 1))`).
* `FaultCriterion.hamming_bound_gates`: for **every** `t ≥ 0` and `k ≥ 1` encoded qubits,
  `2 ^ k * QCode.volume t (Fintype.card κ) ≤ 2 ^ Fintype.card κ`, holding even when the
  associated gate stabilizer code is degenerate.
-/

open Matrix Pauli

namespace FaultCriterion

variable {β κ : Type*} [Fintype β] [DecidableEq β] [Fintype κ]

/-- **All-distance odd-distance gate lower bound (`3d − 4`)**: for every `t ≥ 1`, a circuit for
at least one encoded qubit that tolerates `Z` faults after any `2t` diagonal non-Clifford gates
(fault distance `d = 2t + 1`) requires at least `6t − 1` (`3d − 4`) gates (arXiv:2611.24852,
Theorem 3 / Corollary 21, for all odd `d ≥ 3`). -/
theorem card_gates_ge_rains_odd (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ))
    (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (hQ : 1 ≤ Q.numLogical)
    (τ : (β → F2) → ℂ) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) (t : ℕ) (ht : 1 ≤ t)
    (hd : ∀ a : κ → F2, hammingNorm a ≤ 2 * t → Harmless g cs Q τ (zFaults cs a)) :
    6 * t - 1 ≤ Fintype.card κ := by
  classical
  obtain ⟨C, hk, hC⟩ := exists_code_of_harmless g hg cs hnd hall Q τ hkept hτ (d := 2 * t + 1)
    (fun a ha => hd a (Nat.lt_succ_iff.1 ha)) (by omega)
  have hK : 2 ≤ Module.finrank ℂ C.codeSpace := by
    rw [C.finrank_codeSpace, hk]
    exact Nat.pow_le_pow_right two_pos hQ
  exact C.codeSpace.six_mul_sub_one_le_card_of_distGE t ht hK
    (StabCode.distGE_codeSpace_iff.2 hC)

/-- **All-distance sharpened even-distance gate lower bound (`3d − 2`)**: for every `t ≥ 0`, a
circuit for at least one encoded qubit that tolerates `Z` faults after any `2t + 1` diagonal
non-Clifford gates (fault distance `d = 2t + 2`) requires at least `6t + 4` (`3d − 2`) gates,
sharpening `card_gates_ge_rains` by `+4` gates and removing `t ≤ 7`. -/
theorem card_gates_ge_rains_even (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ))
    (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (hQ : 1 ≤ Q.numLogical)
    (τ : (β → F2) → ℂ) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) (t : ℕ)
    (hd : ∀ a : κ → F2, hammingNorm a ≤ 2 * t + 1 → Harmless g cs Q τ (zFaults cs a)) :
    6 * t + 4 ≤ Fintype.card κ := by
  classical
  obtain ⟨C, hk, hC⟩ := exists_code_of_harmless g hg cs hnd hall Q τ hkept hτ (d := 2 * t + 2)
    (fun a ha => hd a (Nat.lt_succ_iff.1 ha)) (by omega)
  have hK : 2 ≤ Module.finrank ℂ C.codeSpace := by
    rw [C.finrank_codeSpace, hk]
    exact Nat.pow_le_pow_right two_pos hQ
  exact C.codeSpace.six_mul_add_four_le_card_of_distGE_even t hK
    (StabCode.distGE_codeSpace_iff.2 hC)

/-- **Unified all-distance Rains gate lower bound**: for every `t ≥ 1`, odd fault distance
`2t + 1` needs at least `6t − 1` (`3d − 4`) gates, and even fault distance `2t + 2` needs at
least `6t + 4` (`3d − 2`) gates. -/
theorem card_gates_ge_rains_all (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ))
    (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (hQ : 1 ≤ Q.numLogical)
    (τ : (β → F2) → ℂ) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) (t : ℕ) (ht : 1 ≤ t) :
    ((∀ a : κ → F2, hammingNorm a ≤ 2 * t → Harmless g cs Q τ (zFaults cs a)) →
      6 * t - 1 ≤ Fintype.card κ) ∧
    ((∀ a : κ → F2, hammingNorm a ≤ 2 * t + 1 → Harmless g cs Q τ (zFaults cs a)) →
      6 * t + 4 ≤ Fintype.card κ) :=
  ⟨card_gates_ge_rains_odd g hg cs hnd hall Q hQ τ hkept hτ t ht,
   card_gates_ge_rains_even g hg cs hnd hall Q hQ τ hkept hτ t⟩

/-- **Multi-logical-qubit strengthening (`3d − 3`)**: for every `t ≥ 1`, if the output state
encodes at least two logical qubits (`2 ≤ Q.numLogical`), then tolerating `Z` faults after any
`2t` gates (`d = 2t + 1`) requires at least `6t` (`3d − 3`) diagonal non-Clifford gates (from
Rains' "Moreover" clause excluding `((6t − 1, K ≥ 3, 2t + 1))`). -/
theorem card_gates_ge_rains_multiLogical (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0)
    (cs : List (Op β κ)) (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β)
    (hQ : 2 ≤ Q.numLogical) (τ : (β → F2) → ℂ) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) (t : ℕ) (ht : 1 ≤ t)
    (hd : ∀ a : κ → F2, hammingNorm a ≤ 2 * t → Harmless g cs Q τ (zFaults cs a)) :
    6 * t ≤ Fintype.card κ := by
  classical
  obtain ⟨C, hk, hC⟩ := exists_code_of_harmless g hg cs hnd hall Q τ hkept hτ (d := 2 * t + 1)
    (fun a ha => hd a (Nat.lt_succ_iff.1 ha)) (by omega)
  have hK2 : 2 ≤ Module.finrank ℂ C.codeSpace := by
    rw [C.finrank_codeSpace, hk]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos hQ)
  have hK3 : 3 ≤ Module.finrank ℂ C.codeSpace := by
    rw [C.finrank_codeSpace, hk]
    exact (by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos hQ)
  have hge := C.codeSpace.six_mul_sub_one_le_card_of_distGE t ht hK2
    (StabCode.distGE_codeSpace_iff.2 hC)
  have hne : Fintype.card κ ≠ 6 * t - 1 := fun h =>
    C.codeSpace.not_distGE_of_card_eq_six_mul_sub_one t ht h hK3
      (StabCode.distGE_codeSpace_iff.2 hC)
  omega

/-- **Quantum Hamming bound on non-Clifford gate count**: for every `t ≥ 0` and `k ≥ 1` encoded
qubits, any circuit tolerating `Z` faults after any `2t` diagonal non-Clifford gates satisfies
`2^k · ∑_{j ≤ t} 3^j C(|κ|, j) ≤ 2^{|κ|}`, with no nondegeneracy assumption on the gate code. -/
theorem hamming_bound_gates (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ))
    (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (hQ : 1 ≤ Q.numLogical)
    (τ : (β → F2) → ℂ) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) (t : ℕ)
    (hd : ∀ a : κ → F2, hammingNorm a ≤ 2 * t → Harmless g cs Q τ (zFaults cs a)) :
    2 ^ Q.numLogical * QCode.volume t (Fintype.card κ) ≤ 2 ^ Fintype.card κ := by
  classical
  obtain ⟨C, hk, hC⟩ := exists_code_of_harmless g hg cs hnd hall Q τ hkept hτ (d := 2 * t + 1)
    (fun a ha => hd a (Nat.lt_succ_iff.1 ha)) (by omega)
  have hrank : QCode.volume t (Fintype.card κ) ≤ 2 ^ C.rank :=
    StabCode.hamming_bound_rank (hk ▸ hQ) hC
  have hadd : C.numLogical + C.rank = Fintype.card κ := by
    have := C.rank_le_card
    simp [StabCode.numLogical]; omega
  calc 2 ^ Q.numLogical * QCode.volume t (Fintype.card κ)
      ≤ 2 ^ C.numLogical * 2 ^ C.rank := by
        rw [hk]; exact Nat.mul_le_mul_left _ hrank
    _ = 2 ^ (C.numLogical + C.rank) := (pow_add 2 _ _).symm
    _ = 2 ^ Fintype.card κ := by rw [hadd]

end FaultCriterion
