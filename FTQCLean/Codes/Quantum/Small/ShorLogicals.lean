/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.ShorStates

/-!
# Logical operators and syndromes of Shor's code

On the logical states `|0_L⟩ = (|000⟩ + |111⟩)^{⊗3} / (2√2)` and
`|1_L⟩ = (|000⟩ - |111⟩)^{⊗3} / (2√2)` of Shor's code, the weight-9 operator `Z^{⊗9}` acts as the
logical `X` and the weight-9 operator `X^{⊗9}` acts as the logical `Z`: the roles of `X` and `Z`
are exchanged, as the notes state (`X_L = Z_1 ⋯ Z_9`, `Z_L = X_1 ⋯ X_9`). The same holds for the
weight-3 representatives: `X` on one block acts as the logical `Z`, and `Z` on one qubit of each
block acts as the logical `X`. They differ from the weight-9 operators by elements of the
stabilizer.

The weight-3 operators `Shor913.logicalX` (`X` on block `0`) and `Shor913.logicalZ` (`Z` on qubit
`0` of each block) of the logical frame `Shor913.logicalFrame` of the library therefore act on
the logical states of the notes as the logical `Z` and the logical `X` respectively. The frame of
the library is a valid choice of logical operators; its logical basis is the Hadamard transform
of the basis `|0_L⟩, |1_L⟩` of the notes.

Finally the file checks the syndrome examples of the notes: after an error `X_1` the check
`Z_1 Z_2` has eigenvalue `-1`, after `Z_1` the check `X_1 ⋯ X_6` has eigenvalue `-1`, and after
`Y_1` both have eigenvalue `-1`.

The qubit `(b, k)` is qubit `k` of block `b`; the notes number the qubits `1, …, 9` block by
block, so that qubit `1` is `(0, 0)` and qubit `2` is `(0, 1)`.

Source: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 1, Section 4 (the syndromes of `X_1`, `Y_1`, `Z_1` before Section 4.1) and Section 4.3 (the
logical operators `X_L = Z_1 ⋯ Z_9`, `Z_L = X_1 ⋯ X_9` of the nine-qubit code).

## Main statements

* `Shor913.toMatrix_ofZ_one_mulVec_logicalState`: `Z^{⊗9} |a_L⟩ = |(a + 1)_L⟩`, the logical `X`.
* `Shor913.toMatrix_ofX_one_mulVec_logicalState`: `X^{⊗9} |a_L⟩ = (-1)^a |a_L⟩`, the logical `Z`.
* `Shor913.toMatrix_logicalZ_mulVec_logicalState`, `Shor913.toMatrix_logicalX_mulVec_logicalState`:
  the same for the weight-3 representatives.
* `Shor913.ofZ_one_mul_logicalZ_mem_code`, `Shor913.ofX_one_mul_logicalX_mem_code`: the weight-9
  and weight-3 operators differ by stabilizers.
* `Shor913.syndrome_X`, `Shor913.syndrome_Z`, `Shor913.syndrome_Y`: the syndrome examples.
-/

open Matrix

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `P` stabilizes `ψ` and anticommutes with `E`, then `E ψ` is a `-1` eigenvector of `P`: the
measurement of `P` after the error `E` gives `-1` (Trivedi, NAT3045 (2026), Part 1, Section 4,
before Section 4.1). -/
theorem toMatrix_mulVec_toMatrix_mulVec_of_anticommute {S : StabCode ι} {P E : Pauli ι}
    (hP : P ∈ S) (h : P * E = -(E * P)) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    toMatrix P *ᵥ (toMatrix E *ᵥ ψ) = -(toMatrix E *ᵥ ψ) := by
  rw [mulVec_mulVec, ← map_mul, h, toMatrix_neg, neg_mulVec, map_mul, ← mulVec_mulVec, hψ P hP]

end StabCode

namespace Shor913

open Pauli

/-! ### Signs -/

/-- The sign `(-1)^b` of a sum of bits is the product of the signs. -/
theorem prod_neg_one_pow_val {β : Type*} (s : Finset β) (f : β → F2) :
    ∏ b ∈ s, (-1 : ℂ) ^ (f b).val = (-1) ^ (∑ b ∈ s, f b).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ← phaseChar_toPhase, ← phaseChar_toPhase,
      ← phaseChar_toPhase, map_add, AddChar.map_add_eq_mul]

/-- Changing the sign of the block state is the same as multiplying by the sign of the first
bit. -/
theorem blockState_add_one_eq (a : F2) (x : Fin 3 → F2) :
    blockState (a + 1) x = (-1 : ℂ) ^ (x 0).val * blockState a x := by
  by_cases hx0 : x = 0
  · simp [blockState, hx0]
  · by_cases hx1 : x = 1
    · subst hx1
      rcases F2.eq_zero_or_eq_one a with rfl | rfl
      · simp [blockState, show (1 : Fin 3 → F2) ≠ 0 by decide, ZMod.val_one]
      · simp [blockState, show (1 : Fin 3 → F2) ≠ 0 by decide, ZMod.val_one,
          show (1 : F2) + 1 = 0 from rfl]
    · simp [blockState, hx0, hx1]

/-! ### Logical operators -/

/-- A `Z`-type operator `Z^z` with an odd number of `Z`s in every block exchanges `|0_L⟩` and
`|1_L⟩`: it acts as the logical `X` on the logical states of the notes. -/
theorem toMatrix_ofZ_mulVec_logicalState {z : Fin 3 × Fin 3 → F2}
    (hz : ∀ b, ∑ k, z (b, k) = 1) (a : F2) :
    toMatrix (ofZ z) *ᵥ logicalState a = logicalState (a + 1) := by
  funext t
  rw [toMatrix_ofZ_mulVec_apply]
  have hsucc : logicalState (a + 1) t =
      (∏ b, (-1 : ℂ) ^ (t (b, 0)).val) * logicalState a t := by
    simp only [logicalState, blockState_add_one_eq, Finset.prod_mul_distrib]
    ring
  rw [hsucc]
  by_cases h0 : logicalState a t = 0
  · rw [h0, mul_zero, mul_zero]
  · have hblock : ∀ b, blockState a (fun k ↦ t (b, k)) ≠ 0 := fun b hb ↦
      h0 (by rw [logicalState, Finset.prod_eq_zero (Finset.mem_univ b) hb, mul_zero])
    have ht : ∀ b k, t (b, k) = t (b, 0) := fun b k ↦ by
      rcases eq_zero_or_eq_one_of_blockState_ne_zero (hblock b) with h | h
      · exact (congrFun h k).trans (congrFun h 0).symm
      · exact (congrFun h k).trans (congrFun h 0).symm
    have hdot : z ⬝ᵥ t = ∑ b, t (b, 0) := by
      rw [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [ht b, ← Finset.sum_mul, hz b, one_mul]
    rw [hdot, prod_neg_one_pow_val]

/-- An `X`-type operator that flips whole blocks, an odd number of them, multiplies `|a_L⟩` by
`(-1)^a`: it acts as the logical `Z` on the logical states of the notes. -/
theorem toMatrix_ofX_mulVec_logicalState {c : Fin 3 → F2} (hc : ∑ b, c b = 1) (a : F2) :
    toMatrix (ofX fun p ↦ c p.1) *ᵥ logicalState a = (-1 : ℂ) ^ a.val • logicalState a := by
  funext t
  rw [Pauli.toMatrix_ofX_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hb : ∀ b : Fin 3, (fun k ↦ (t + fun p : Fin 3 × Fin 3 ↦ c p.1) (b, k)) =
      (fun k ↦ t (b, k)) + fun _ ↦ c b := fun _ ↦ rfl
  have hsign : ∏ b, (-1 : ℂ) ^ (a.val * (c b).val) = (-1) ^ a.val := by
    have hpow : ∀ b, (-1 : ℂ) ^ (a.val * (c b).val) = ((-1) ^ (c b).val) ^ a.val := fun b ↦ by
      rw [← pow_mul, mul_comm]
    simp_rw [hpow]
    rw [Finset.prod_pow, prod_neg_one_pow_val, hc, ZMod.val_one, pow_one]
  simp only [logicalState, hb, blockState_add_const, Finset.prod_mul_distrib, hsign]
  ring

/-- **`Z^{⊗9}` is the logical `X`** of Shor's code: `Z_1 ⋯ Z_9 |a_L⟩ = |(a + 1)_L⟩` (Trivedi,
NAT3045 (2026), Part 1, Section 4.3: `X_L = Z_1 Z_2 ⋯ Z_9`). -/
theorem toMatrix_ofZ_one_mulVec_logicalState (a : F2) :
    toMatrix (ofZ 1) *ᵥ logicalState a = logicalState (a + 1) :=
  toMatrix_ofZ_mulVec_logicalState (fun b ↦ by revert b; decide) a

/-- **`X^{⊗9}` is the logical `Z`** of Shor's code: `X_1 ⋯ X_9 |a_L⟩ = (-1)^a |a_L⟩` (Trivedi,
NAT3045 (2026), Part 1, Section 4.3: `Z_L = X_1 X_2 ⋯ X_9`). -/
theorem toMatrix_ofX_one_mulVec_logicalState (a : F2) :
    toMatrix (ofX 1) *ᵥ logicalState a = (-1 : ℂ) ^ a.val • logicalState a :=
  toMatrix_ofX_mulVec_logicalState (c := 1) (by decide) a

/-- The weight-3 operator `Z` on qubit `0` of each block, `Shor913.logicalZ` of the library, acts
as the logical `X` on the logical states of the notes. -/
theorem toMatrix_logicalZ_mulVec_logicalState (a : F2) :
    toMatrix logicalZ *ᵥ logicalState a = logicalState (a + 1) :=
  toMatrix_ofZ_mulVec_logicalState (fun b ↦ by revert b; decide) a

/-- The weight-3 operator `X` on block `0`, `Shor913.logicalX` of the library, acts as the logical
`Z` on the logical states of the notes. -/
theorem toMatrix_logicalX_mulVec_logicalState (a : F2) :
    toMatrix logicalX *ᵥ logicalState a = (-1 : ℂ) ^ a.val • logicalState a :=
  toMatrix_ofX_mulVec_logicalState (c := fun b ↦ if b = 0 then 1 else 0) (by decide) a

/-- `Z^{⊗9}` and the weight-3 `Z_{0,0} Z_{1,0} Z_{2,0}` differ by a stabilizer: they are the same
logical operator. -/
theorem ofZ_one_mul_logicalZ_mem_code : ofZ 1 * logicalZ ∈ code := by
  rw [logicalZ, ← GenPauli.ofZ_add]
  refine CSSCode.ofZ_mem_toStabCode (LinearCode.mem_ofGenerator.2
    ⟨fun r ↦ if r.2 = 1 then 1 else 0, ?_⟩)
  decide

/-- `X^{⊗9}` and the weight-3 `X_{0,0} X_{0,1} X_{0,2}` differ by a stabilizer: they are the
same logical operator. -/
theorem ofX_one_mul_logicalX_mem_code : ofX 1 * logicalX ∈ code := by
  rw [logicalX, ← GenPauli.ofX_add]
  exact CSSCode.ofX_mem_toStabCode (LinearCode.mem_ofGenerator.2 ⟨![0, 1], by decide⟩)

/-- `Z^{⊗9}` commutes with the stabilizer and is not in it: it is a nontrivial logical
operator. -/
theorem ofZ_one_mem_normalizer_and_notMem : (ofZ 1 : Pauli (Fin 3 × Fin 3)) ∈ code.normalizer ∧
    (ofZ 1 : Pauli (Fin 3 × Fin 3)) ∉ code := by
  refine ⟨CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 ?_, fun h ↦ ?_⟩
  · rw [css, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    decide
  · have h0 := LinearCode.mem_dual.1 logicalXVec_mem_C_Z_dual 1
      (CSSCode.ofZ_mem_toStabCode_iff.1 h)
    revert h0
    decide

/-! ### Syndromes -/

/-- **The syndrome of `X_1`**: after a bit flip on qubit `1` the check `Z_1 Z_2` has eigenvalue
`-1` (Trivedi, NAT3045 (2026), Part 1, Section 4, before Section 4.1). -/
theorem syndrome_X {ψ : (Fin 3 × Fin 3 → F2) → ℂ} (hψ : ψ ∈ codeSpan) :
    toMatrix (ofZ (HZ.row (0, 0))) *ᵥ (toMatrix (Pauli.X (0, 0)) *ᵥ ψ) =
      -(toMatrix (Pauli.X (0, 0)) *ᵥ ψ) :=
  StabCode.toMatrix_mulVec_toMatrix_mulVec_of_anticommute
    (CSSCode.ofZ_mem_toStabCode (LinearCode.row_mem_ofGenerator HZ (0, 0))) (by decide)
    (codeSpan_eq_codeSpace ▸ hψ)

/-- **The syndrome of `Z_1`**: after a phase flip on qubit `1` the check `X_1 ⋯ X_6` has
eigenvalue `-1` (Trivedi, NAT3045 (2026), Part 1, Section 4, before Section 4.1). -/
theorem syndrome_Z {ψ : (Fin 3 × Fin 3 → F2) → ℂ} (hψ : ψ ∈ codeSpan) :
    toMatrix (ofX (HX.row 0)) *ᵥ (toMatrix (Pauli.Z (0, 0)) *ᵥ ψ) =
      -(toMatrix (Pauli.Z (0, 0)) *ᵥ ψ) :=
  StabCode.toMatrix_mulVec_toMatrix_mulVec_of_anticommute
    (CSSCode.ofX_mem_toStabCode (LinearCode.row_mem_ofGenerator HX 0)) (by decide)
    (codeSpan_eq_codeSpace ▸ hψ)

/-- **The syndrome of `Y_1`**: after a `Y` error on qubit `1` both checks `Z_1 Z_2` and
`X_1 ⋯ X_6` have eigenvalue `-1` (Trivedi, NAT3045 (2026), Part 1, Section 4, before
Section 4.1). -/
theorem syndrome_Y {ψ : (Fin 3 × Fin 3 → F2) → ℂ} (hψ : ψ ∈ codeSpan) :
    toMatrix (ofZ (HZ.row (0, 0))) *ᵥ (toMatrix (Pauli.Y (0, 0)) *ᵥ ψ) =
        -(toMatrix (Pauli.Y (0, 0)) *ᵥ ψ) ∧
      toMatrix (ofX (HX.row 0)) *ᵥ (toMatrix (Pauli.Y (0, 0)) *ᵥ ψ) =
        -(toMatrix (Pauli.Y (0, 0)) *ᵥ ψ) :=
  ⟨StabCode.toMatrix_mulVec_toMatrix_mulVec_of_anticommute
    (CSSCode.ofZ_mem_toStabCode (LinearCode.row_mem_ofGenerator HZ (0, 0))) (by decide)
    (codeSpan_eq_codeSpace ▸ hψ),
  StabCode.toMatrix_mulVec_toMatrix_mulVec_of_anticommute
    (CSSCode.ofX_mem_toStabCode (LinearCode.row_mem_ofGenerator HX 0)) (by decide)
    (codeSpan_eq_codeSpace ▸ hψ)⟩

end Shor913
