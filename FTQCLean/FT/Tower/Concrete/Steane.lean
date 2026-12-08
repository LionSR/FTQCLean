/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Concrete.Sim
import FTQCLean.Codes.Quantum.Small

/-!
# The Steane code on bit masks

The concrete gadgets use the Steane `[[7, 1, 3]]` code (`Steane713.code`), the CSS code of the
`[7, 3, 4]` simplex code `C₃ = H₄^⊥`, the dual of the `[7, 4, 3]` Hamming code `H₄`
(`Hamming743.code`). Its stabilizer space `V = Steane713.code.hat` consists of the vectors with
both parts in `C₃`, and its normalizer `V^⊥` of the vectors with both parts in `H₄`.

Every word `v ∈ F₂⁷` has a *class* `Concrete.cls v ∈ [0, 16)`: the sum of the columns
`15 - i` (as bit masks) over the positions `i` of `v`. Its low three bits are the Hamming
syndrome of `v` (the column `7 - i` is the binary expansion of the `i`-th column of
`Hamming743.checkMatrix`, read from the last row), and its fourth bit is the parity of `v`. So
`v ∈ H₄` iff `cls v % 8 = 0`, and `v ∈ C₃` iff `cls v = 0` (`C₃` is the even part of `H₄`). The
class is additive for the exclusive or, and the class of a bit mask is computed by `clsOf`, which
the finite checks of the gadgets use. A syndrome `s ∈ [1, 8)` is the syndrome of the single
position `7 - s` (`Concrete.decN`).

The single-qubit Pauli errors on a block have syndrome pairs `(s_x, s_z)` with `s_x = 0`,
`s_z = 0` or `s_x = s_z` (`Concrete.S1`); a frame whose pair of syndromes is of this form passes
the `1`-filter (`Concrete.passesFilter_one_of`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 4.2.3
(the Hamming code and its decoder) and 5.1 (the Steane code).
-/

open Finset PauliFrame Matrix

namespace FTQCLean.Tower.Concrete

/-! ### The class of a word -/

/-- The matrix whose column `i` is the bit mask `15 - i`. -/
def colMat : Matrix (Fin 4) (Fin 7) F2 :=
  Matrix.of fun r i => if (15 - i.val).testBit r.val then 1 else 0

/-- The natural number with binary digits the entries of a vector of `F₂⁴`. -/
def n4 (u : Fin 4 → F2) : ℕ := (u 0).val + 2 * (u 1).val + 4 * (u 2).val + 8 * (u 3).val

/-- The class of a word: syndrome in the low three bits, parity in the fourth. -/
def cls (v : Fin 7 → F2) : ℕ := n4 (colMat *ᵥ v)

theorem n4_add (u w : Fin 4 → F2) : n4 (u + w) = n4 u ^^^ n4 w := by
  have : ∀ a b : Fin 4 → F2, n4 (a + b) = n4 a ^^^ n4 b := by decide
  exact this u w

theorem cls_add (v w : Fin 7 → F2) : cls (v + w) = cls v ^^^ cls w := by
  rw [cls, Matrix.mulVec_add, n4_add]; rfl

@[simp] theorem cls_zero : cls 0 = 0 := by decide

theorem cls_lt (v : Fin 7 → F2) : cls v < 16 := by
  have : ∀ u : Fin 4 → F2, n4 u < 16 := by decide
  exact this (colMat *ᵥ v)

/-- The word of a bit mask. -/
def vec7 (m : ℕ) : Fin 7 → F2 := fun i => b2f (m.testBit i)

/-- The class of the word with the bits `b 0, …, b 6`, computed on natural numbers. -/
def clsOf (b : ℕ → Bool) : ℕ :=
  (if b 0 then 15 else 0) ^^^ (if b 1 then 14 else 0) ^^^ (if b 2 then 13 else 0) ^^^
    (if b 3 then 12 else 0) ^^^ (if b 4 then 11 else 0) ^^^ (if b 5 then 10 else 0) ^^^
    (if b 6 then 9 else 0)

theorem cls_bits (b : ℕ → Bool) : cls (fun i => b2f (b i)) = clsOf b := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      cls ![b2f b0, b2f b1, b2f b2, b2f b3, b2f b4, b2f b5, b2f b6] =
        clsOf fun i => [b0, b1, b2, b3, b4, b5, b6].getD i false := by decide
  have e : (fun i : Fin 7 => b2f (b i)) =
      ![b2f (b 0), b2f (b 1), b2f (b 2), b2f (b 3), b2f (b 4), b2f (b 5), b2f (b 6)] := by
    funext i; fin_cases i <;> rfl
  rw [e, key]
  rfl

theorem cls_vec7 (m : ℕ) : cls (vec7 m) = clsOf m.testBit := cls_bits _

/-! ### The Hamming code and its dual -/

theorem mem_H4_iff (v : Fin 7 → F2) : v ∈ Hamming743.code ↔ cls v % 8 = 0 := by
  rw [Hamming743.code, LinearCode.mem_ofCheck]
  have : ∀ v : Fin 7 → F2, Hamming743.checkMatrix *ᵥ v = 0 ↔ cls v % 8 = 0 := by
    decide +kernel
  exact this v

theorem mem_C3_iff (v : Fin 7 → F2) : v ∈ Hamming743.code.dual ↔ cls v = 0 := by
  rw [Hamming743.dual_code, LinearCode.mem_ofGenerator]
  constructor
  · rintro ⟨c, rfl⟩
    have : ∀ c : Fin 3 → F2, cls (c ᵥ* Hamming743.checkMatrix) = 0 := by decide
    exact this c
  · intro h
    refine ⟨![v 3, v 5, v 6], ?_⟩
    have : ∀ v : Fin 7 → F2, cls v = 0 → ![v 3, v 5, v 6] ᵥ* Hamming743.checkMatrix = v := by
      decide +kernel
    exact this v h

/-! ### The Steane code -/

/-- The stabilizer space of the Steane code. -/
abbrev V : Submodule F2 (Symp (Fin 7) F2) := Steane713.code.hat

theorem mem_V_iff (w : Symp (Fin 7) F2) : w ∈ V ↔ cls (Symp.x w) = 0 ∧ cls (Symp.z w) = 0 := by
  rw [V, Steane713.code, CSSCode.mem_hat_toStabCode, Steane713.css,
    CSSCode.ofWeaklySelfDual_C_X, CSSCode.ofWeaklySelfDual_C_Z, mem_C3_iff, mem_C3_iff]

theorem mem_dualV_iff (w : Symp (Fin 7) F2) :
    w ∈ Symp.dual V ↔ cls (Symp.x w) % 8 = 0 ∧ cls (Symp.z w) % 8 = 0 := by
  rw [V, Steane713.code, CSSCode.mem_dual_hat_toStabCode, Steane713.css,
    CSSCode.ofWeaklySelfDual_C_X, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual,
    mem_H4_iff, mem_H4_iff]

/-- The numbering of the qubits of one block. -/
def numB : Num (Fin 7) where
  ι q := q.val
  dq n := ⟨n % 7, Nat.mod_lt _ (by norm_num)⟩
  dq_ι q := Fin.ext (Nat.mod_eq_of_lt q.isLt)

@[simp] theorem x_numB_dec (s : ℕ × ℕ) : Symp.x (numB.dec s) = vec7 s.1 := rfl

@[simp] theorem z_numB_dec (s : ℕ × ℕ) : Symp.z (numB.dec s) = vec7 s.2 := rfl

/-- The mask of the position with syndrome `s` (none for `s = 0`). -/
def decN (s : ℕ) : ℕ := if s % 8 = 0 then 0 else 2 ^ (7 - s % 8)

/-- The syndrome pairs of the Pauli errors of weight at most one. -/
def S1 (a b : ℕ) : Bool := a % 8 = 0 || b % 8 = 0 || a % 8 = b % 8

theorem weight_decN_le (a b : ℕ) (h : S1 a b = true) :
    Symp.weight (numB.dec (decN a, decN b)) ≤ 1 := by
  have key : ∀ a < 8, ∀ b < 8, S1 a b = true →
      Symp.weight (numB.dec (decN a, decN b)) ≤ 1 := by decide
  have ea : decN a = decN (a % 8) := by simp [decN]
  have eb : decN b = decN (b % 8) := by simp [decN]
  rw [ea, eb]
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
    (by simpa [S1] using h)

theorem clsOf_decN (a : ℕ) : clsOf (decN a).testBit % 8 = a % 8 := by
  have key : ∀ a < 8, clsOf (decN a).testBit % 8 = a := by decide
  have ea : decN a = decN (a % 8) := by simp [decN]
  rw [ea, key _ (Nat.mod_lt _ (by norm_num))]

theorem xor_mod_eight (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    (a ^^^ b) % 8 = a % 8 ^^^ b % 8 := by
  have : ∀ a < 16, ∀ b < 16, (a ^^^ b) % 8 = a % 8 ^^^ b % 8 := by decide
  exact this a ha b hb

/-- The correction of a frame from its syndromes: `w` plus it lies in the normalizer. -/
theorem add_rep_mem_dual (w : Symp (Fin 7) F2) :
    w + numB.dec (decN (cls (Symp.x w)), decN (cls (Symp.z w))) ∈ Symp.dual V := by
  rw [mem_dualV_iff, map_add, map_add, x_numB_dec, z_numB_dec, cls_add, cls_add,
    xor_mod_eight _ _ (cls_lt _) (cls_lt _), xor_mod_eight _ _ (cls_lt _) (cls_lt _), cls_vec7,
    cls_vec7, clsOf_decN, clsOf_decN]
  simp

/-- A frame whose syndrome pair is that of a Pauli error of weight at most one passes the
`1`-filter. -/
theorem passesFilter_one_of (w : Symp (Fin 7) F2)
    (h : S1 (cls (Symp.x w)) (cls (Symp.z w)) = true) : PassesFilter V 1 w := by
  exact ⟨_, weight_decN_le _ _ h, add_rep_mem_dual w⟩

/-- A frame with zero syndromes passes the `0`-filter. -/
theorem passesFilter_zero_of (w : Symp (Fin 7) F2) (hx : cls (Symp.x w) % 8 = 0)
    (hz : cls (Symp.z w) % 8 = 0) : PassesFilter V 0 w :=
  ⟨0, by simp [Symp.weight, Symp.support], by rw [add_zero, mem_dualV_iff]; exact ⟨hx, hz⟩⟩

/-- The test that a frame is at most one error away from the stabilizer space: the correction
from its syndromes has weight at most one and leads into `V`. -/
def inW1V (cx cz : ℕ) : Bool :=
  S1 cx cz && (cx ^^^ clsOf (decN cx).testBit == 0) && (cz ^^^ clsOf (decN cz).testBit == 0)

theorem exists_add_mem_V_of (w : Symp (Fin 7) F2)
    (h : inW1V (cls (Symp.x w)) (cls (Symp.z w)) = true) :
    ∃ f, Symp.weight f ≤ 1 ∧ w + f ∈ V := by
  simp only [inW1V, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨numB.dec (decN (cls (Symp.x w)), decN (cls (Symp.z w))), weight_decN_le _ _ h1, ?_⟩
  rw [mem_V_iff, map_add, map_add, x_numB_dec, z_numB_dec, cls_add, cls_add, cls_vec7,
    cls_vec7]
  exact ⟨h2, h3⟩

/-- Adding a normalizer element keeps passing a filter. -/
theorem PassesFilter.add_dual {r : ℕ} {n w : Symp (Fin 7) F2} (hn : n ∈ Symp.dual V)
    (h : PassesFilter V r w) : PassesFilter V r (n + w) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f, hf, ?_⟩
  rw [add_assoc]
  exact (Symp.dual V).add_mem hn hm

/-! ### Errors of weight at most one -/

/-- A Pauli error of weight at most one on a block is the decoding of a mask on one bit. -/
theorem exists_mask_of_weight_le_one (f : Symp (Fin 7) F2) (hf : Symp.weight f ≤ 1) :
    ∃ i < 7, ∃ a b : Bool, f = numB.dec (setBit 0 i a, setBit 0 i b) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 7, Symp.support f ⊆ {i} := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hf with ⟨i, hi⟩
    exact ⟨i, hi⟩
  have hb : ∀ x : F2, x = b2f (decide (x = 1)) := by decide
  refine ⟨i, i.isLt, decide (f (.inl i) = 1), decide (f (.inr i) = 1), ?_⟩
  have hz : ∀ j, j ≠ i → f (.inl j) = 0 ∧ f (.inr j) = 0 := by
    intro j hj
    by_contra hne
    have : j ∈ Symp.support f := by rw [Symp.mem_support]; tauto
    exact hj (Finset.mem_singleton.mp (hi this))
  funext k
  rcases k with j | j <;> simp only [Num.dec_inl, Num.dec_inr, testBit_setBit, Nat.zero_testBit]
  all_goals
    by_cases hj : j = i
    · subst hj
      simp only [numB, ↓reduceIte]
      exact hb _
    · have hj' : ¬ (numB.ι j = i.val) := fun e => hj (Fin.ext e)
      rw [ite_eq_right hj', b2f_false]
      first | exact (hz j hj).1 | exact (hz j hj).2

end FTQCLean.Tower.Concrete
