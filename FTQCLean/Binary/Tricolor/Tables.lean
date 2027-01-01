/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Products
import FTQCLean.Cert.BitPrimitives

/-!
# Small binary tri-colored matchings for check synthesis

These explicit arrays were found by finite search. The proof
uses only natural-number exclusive-or and the bit-mask bridge.
-/

open FTQCLean.Cert

namespace F2.Tricolor

theorem size_of_masks {n r : ℕ} (x y : Fin n → ℕ)
    (hx : ∀ i, x i < 2 ^ r) (hy : ∀ i, y i < 2 ^ r)
    (h : ∀ i j k, x i ^^^ y j = x k ^^^ y k ↔ i = j ∧ i = k) : Size n r := by
  refine ⟨fun i => vecOfMask r (x i), fun i => vecOfMask r (y i),
    fun i => vecOfMask r (x i ^^^ y i), ?_⟩
  intro i j k
  rw [← vecOfMask_xor, ← h]
  exact ⟨vecOfMask_inj (Nat.xor_lt_two_pow (hx i) (hy j))
    (Nat.xor_lt_two_pow (hx k) (hy k)), congrArg _⟩

theorem two : Size 2 2 := by
  apply size_of_masks ![0, 1] ![0, 2] <;> decide +kernel

theorem six : Size 6 4 := by
  apply size_of_masks ![0, 1, 6, 4, 9, 10] ![0, 14, 3, 8, 2, 7] <;> decide +kernel

/-- Six bits suffice for sixteen numbered triples. -/
theorem sixteen : Size 16 6 := by
  apply size_of_masks
    ![0, 3, 58, 49, 52, 34, 13, 24, 56, 18, 29, 7, 53, 35, 51, 30]
    ![0, 22, 12, 6, 39, 50, 61, 62, 17, 63, 31, 60, 44, 57, 27, 9] <;> decide +kernel

end F2.Tricolor
