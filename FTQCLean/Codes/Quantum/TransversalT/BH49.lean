/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation.MagicFactories
import FTQCLean.Codes.Quantum.TransversalT.SplitProjLength

/-!
# The `[[49, 1, 5]]` code of Bravyi and Haah: 49 is the exact minimum

Bravyi and Haah (*Magic-state distillation with low overhead*, PRA 86, 052329 (2012),
Appendix B) give a `13 × 49` matrix `G₀` whose row space `D` is triply even, with the all-ones row
as logical operator. This file builds the CSS code (`code`, X stabilizers `D`, Z stabilizers
`(D + ⟨1⟩)^⊥`) and proves, with finite checks by `decide +kernel` only:

* `isTransversalTCode`: weights in `D` are `0` and in `1 + D` are `1` modulo 8, and X and Z
  distances are at least 5;
* `three_le_hammingNorm`: no nonzero `u ∈ D^⊥` with `1 · u = 0` has weight 1 or 2;
* `hypotheses`: the Hilbert-space hypotheses of `fortyNine_le_card_of_transversalT`, namely
  `T^{⊗49}` preserves the code space, its fourth power is not a scalar there, X and Z distances
  are at least 5, and every nonzero Z stabilizer has weight at least 3;
* `smallest`: with `fortyNine_le_card_of_transversalT`, the smallest CSS code with transversal
  non-Clifford `T`, distance 5 and no Z stabilizer of weight 1 or 2 has exactly 49 qubits.

The weights modulo 8 follow from the generators (`TriorthogonalMatrix.signedWeight_add_zmod8`):
rows of weight `0 (mod 8)`, pairwise overlaps `0 (mod 4)`, triple overlaps even. The Z distance
excludes odd dual words of weight 1 (no zero column) and 3: the columns, read as 13-bit numbers
(`cols`), have no XOR of two equal to a third (`xor_not_mem`). The X distance uses two
odd-weight dual words with disjoint supports (`f1`, `f2`). Linear independence of the 14 rows
uses a right inverse (`Binv`).
-/

open Finset

namespace TransversalT.BH49

/-- The stabilizer rows (Bravyi–Haah, Appendix B). -/
def g0 : Fin 13 → Fin 49 → ZMod 2 := ![
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
        0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1,
        0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0,
        1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1,
        1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
        1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- A right inverse of the full matrix (linear-independence certificate). -/
def binv : Fin 49 → Fin 14 → ZMod 2 := ![
    ![1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1],
    ![1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1],
    ![1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0],
    ![1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Two odd-weight words of `D^⊥` with disjoint supports. -/
def f1 : Fin 49 → ZMod 2 := ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Two odd-weight words of `D^⊥` with disjoint supports. -/
def f2 : Fin 49 → ZMod 2 := ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The columns of `g0`, as 13-bit numbers. -/
def cols : List ℕ := [513, 1025, 1537, 2049, 2561, 3073, 3585, 4097, 4609, 5121, 5633, 6145, 6657,
    7169, 7681, 4, 5, 16, 17, 18, 19, 34, 35, 36, 37, 66, 67, 68, 69, 98, 99, 100, 101, 136, 137,
    138, 139, 144, 145, 146, 147, 256, 257, 258, 259, 264, 265, 266, 267]

theorem testBit_cols (i : Fin 49) (r : Fin 13) :
    (cols.getD i 0).testBit r = decide (g0 r i = 1) := by
  revert i r
  decide +kernel

theorem xor_not_mem : (List.range 49).all (fun i => (List.range 49).all fun j =>
    !(cols.contains (cols.getD i 0 ^^^ cols.getD j 0))) = true := by
  decide +kernel

/-- The logical row: all ones. -/
def G₁ : Matrix Unit (Fin 49) F2 := fun _ _ => 1

/-- The stabilizer rows. -/
def G₀ : Matrix (Fin 13) (Fin 49) F2 := Matrix.of g0

/-- The right-inverse certificate, indexed by the rows of the full matrix. -/
def Binv : Matrix (Fin 49) (Unit ⊕ Fin 13) F2 :=
  fun c j => binv c (Sum.elim (fun _ => 0) (fun r => r.succ) j)

theorem mul_eq_one : Matrix.of (Sum.elim G₁.row G₀.row) * Binv = 1 := by
  decide +kernel

/-- The `[[49, 1, 5]]` triorthogonal matrix of Bravyi and Haah. -/
def triorthogonal : TriorthogonalMatrix Unit (Fin 13) (Fin 49) where
  G₁ := G₁
  G₀ := G₀
  linearIndependent := Matrix.linearIndependent_row_of_mul_eq_one mul_eq_one
  even_stabilizer_weight := by decide +kernel
  odd_logical_weight := by decide +kernel
  even_pairwise_overlap := by decide +kernel
  even_triple_overlap := by decide +kernel

/-- The X stabilizers. -/
abbrev D : LinearCode (ZMod 2) (Fin 49) := triorthogonal.toCSSCode.C_X

/-- The logical X operator: all ones. -/
def one : Fin 49 → ZMod 2 := fun _ => 1

theorem hbal : triorthogonal.IsStabilizerBalanced (fun _ => true) :=
  triorthogonal.isStabilizerBalanced_true_of_dvd (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem weight_D : ∀ a ∈ D, hammingNorm a % 8 = 0 := by
  intro a ha
  have h0 := triorthogonal.signedWeight_add_zmod8 hbal 0 ha
  have hE : (∅ : Finset Unit).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
  simp only [Matrix.zero_vecMul, zero_add, Pi.zero_apply, zero_ne_one, Finset.filter_false,
    Finset.sum_empty, hE, mul_zero, sub_zero, signedWeight_true, Int.cast_natCast] at h0
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h0)

theorem weight_coset : ∀ a ∈ D, hammingNorm (one + a) % 8 = 1 := by
  intro a ha
  have h1 := triorthogonal.signedWeight_add_zmod8 hbal (fun _ => 1) ha
  have hv : Matrix.vecMul (fun _ => (1 : ZMod 2)) triorthogonal.G₁ = one := by
    ext j
    simp [Matrix.vecMul, dotProduct, triorthogonal, G₁, one]
  have hS : (univ.filter fun j : Unit => (1 : ZMod 2) = 1) = {()} := by decide
  have hE : ({()} : Finset Unit).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
  rw [hv, hS, hE] at h1
  simp only [Finset.sum_singleton, Finset.sum_empty, mul_zero, sub_zero, signedWeight_true,
    Int.cast_natCast] at h1
  have h49 : hammingNorm (triorthogonal.G₁.row ()) = 49 := by decide +kernel
  rw [h49] at h1
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  omega

theorem dot_eq_sum (v f : Fin 49 → ZMod 2) :
    v ⬝ᵥ f = ∑ j ∈ univ.filter (fun j => v j ≠ 0), f j := by
  rw [dotProduct, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [F2.eq_one_of_ne_zero h, one_mul]
  · rw [not_not.1 h, zero_mul]

theorem mem_dual_iff {u : Fin 49 → ZMod 2} :
    u ∈ D.dual ↔ ∀ r, ∑ j ∈ univ.filter (fun j => u j ≠ 0), g0 r j = 0 := by
  change u ∈ (LinearCode.ofGenerator G₀).dual ↔ _
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, funext_iff]
  refine forall_congr' fun r => ?_
  rw [Matrix.mulVec, dotProduct_comm, dot_eq_sum]
  rfl

theorem card_support (v : Fin 49 → ZMod 2) :
    #(univ.filter fun j => v j ≠ 0) = hammingNorm v := rfl

theorem one_dot (u : Fin 49 → ZMod 2) : one ⬝ᵥ u = (hammingNorm u : ZMod 2) := by
  rw [dotProduct_comm, dot_eq_sum, ← card_support]
  simp [one]

theorem f1_mem : f1 ∈ D.dual := mem_dual_iff.2 (by decide +kernel)

theorem f2_mem : f2 ∈ D.dual := mem_dual_iff.2 (by decide +kernel)

theorem nonzero_col : ∀ i : Fin 49, ∃ r, g0 r i ≠ 0 := by decide +kernel

theorem distinct_col : ∀ i j : Fin 49, (∀ r, g0 r i = g0 r j) → i = j := by decide +kernel

theorem cols_lt : ∀ i : Fin 49, cols.getD i 0 < 2 ^ 13 := by decide +kernel

theorem cols_mem : ∀ i : Fin 49, cols.contains (cols.getD i 0) = true := by decide +kernel

theorem no_three (i j k : Fin 49) (h : ∀ r, g0 r i + g0 r j + g0 r k = 0) : False := by
  have hk : cols.getD k 0 = cols.getD i 0 ^^^ cols.getD j 0 := by
    refine Nat.eq_of_testBit_eq fun b => ?_
    rw [Nat.testBit_xor]
    rcases Nat.lt_or_ge b 13 with hb | hb
    · have e := h ⟨b, hb⟩
      have ei := testBit_cols i ⟨b, hb⟩
      have ej := testBit_cols j ⟨b, hb⟩
      have ek := testBit_cols k ⟨b, hb⟩
      simp only at ei ej ek
      rw [ei, ej, ek]
      revert e
      generalize g0 ⟨b, hb⟩ i = x
      generalize g0 ⟨b, hb⟩ j = y
      generalize g0 ⟨b, hb⟩ k = z
      revert x y z
      decide
    · have h2 : 2 ^ 13 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      rw [Nat.testBit_eq_false_of_lt ((cols_lt k).trans_le h2),
        Nat.testBit_eq_false_of_lt ((cols_lt i).trans_le h2),
        Nat.testBit_eq_false_of_lt ((cols_lt j).trans_le h2)]
      rfl
  have := List.all_eq_true.1 (List.all_eq_true.1 xor_not_mem i (List.mem_range.2 i.isLt)) j
    (List.mem_range.2 j.isLt)
  rw [← hk, cols_mem k] at this
  exact absurd this (by decide)

/-- **The code `(D, 1)` has transversal `T`, X and Z distance 5.** -/
theorem isTransversalTCode : IsTransversalTCode D one 1 5 where
  weight_D := weight_D
  weight_coset := weight_coset
  odd := rfl
  xDist := fun a ha => by
    have h8 := weight_coset a ha
    by_contra hlt
    have hw : hammingNorm (one + a) = 1 := by omega
    obtain ⟨i, hi⟩ := card_eq_one.1 ((card_support _).trans hw)
    have key : ∀ f ∈ D.dual, one ⬝ᵥ f = 1 → f i = 1 := fun f hf h1 => by
      have := dot_eq_sum (one + a) f
      rw [add_dotProduct, h1, LinearCode.mem_dual.1 hf a ha, add_zero, hi,
        sum_singleton] at this
      exact this.symm
    have e1 := key f1 f1_mem (by decide +kernel)
    have e2 := key f2 f2_mem (by decide +kernel)
    have hd : ∀ i : Fin 49, f1 i = 0 ∨ f2 i = 0 := by decide +kernel
    rcases hd i with h | h
    · rw [h] at e1; exact zero_ne_one e1
    · rw [h] at e2; exact zero_ne_one e2
  zDist := fun u hu hxu => by
    rw [one_dot, Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd, Nat.odd_iff] at hxu
    have hr := mem_dual_iff.1 hu
    by_contra hlt
    have hw : hammingNorm u = 1 ∨ hammingNorm u = 3 := by omega
    rcases hw with hw | hw
    · obtain ⟨i, hi⟩ := card_eq_one.1 ((card_support _).trans hw)
      obtain ⟨r, hr'⟩ := nonzero_col i
      have := hr r
      rw [hi, sum_singleton] at this
      exact hr' this
    · obtain ⟨i, j, k, hij, hik, hjk, hS⟩ := card_eq_three.1 ((card_support _).trans hw)
      refine no_three i j k fun r => ?_
      have := hr r
      rw [hS, sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton,
        ← add_assoc] at this
      exact this

/-- **No Z stabilizer of weight 1 or 2.** -/
theorem three_le_hammingNorm : ∀ u ∈ D.dual, one ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u := by
  intro u hu hxu hu0
  rw [one_dot, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at hxu
  have hpos : 0 < hammingNorm u := hammingNorm_pos_iff.2 hu0
  by_contra hlt
  have hw : hammingNorm u = 2 := by omega
  obtain ⟨i, j, hij, hS⟩ := card_eq_two.1 ((card_support _).trans hw)
  refine hij (distinct_col i j fun r => ?_)
  have := mem_dual_iff.1 hu r
  rw [hS, sum_insert (by simp [hij]), sum_singleton] at this
  revert this
  generalize g0 r i = x
  generalize g0 r j = y
  revert x y
  decide

/-! ### The code space -/

/-- The `[[49, 1, 5]]` CSS code. -/
abbrev code : CSSCode (Fin 49) := triorthogonal.toCSSCode

theorem mem_dual_C_Z {v : Fin 49 → ZMod 2} (hv : v ∈ code.C_Z.dual) :
    v ∈ D ∨ ∃ a ∈ D, v = one + a := by
  rw [TriorthogonalMatrix.toCSSCode_dual_C_Z, LinearCode.mem_ofGenerator] at hv
  obtain ⟨b, rfl⟩ := hv
  have hsplit : Matrix.vecMul b triorthogonal.fullMatrix =
      b (Sum.inl ()) • one + Matrix.vecMul (fun r => b (Sum.inr r)) G₀ := by
    ext j
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, TriorthogonalMatrix.fullMatrix,
      triorthogonal, G₁, one]
  have hmem : Matrix.vecMul (fun r => b (Sum.inr r)) G₀ ∈ D :=
    LinearCode.mem_ofGenerator.2 ⟨_, rfl⟩
  rw [hsplit]
  rcases F2.eq_zero_or_eq_one (b (Sum.inl ())) with h | h <;> rw [h]
  · left; simpa using hmem
  · right; exact ⟨_, hmem, by simp⟩

theorem one_mem_dual_C_Z : one ∈ code.C_Z.dual := by
  rw [TriorthogonalMatrix.toCSSCode_dual_C_Z]
  exact LinearCode.row_mem_ofGenerator triorthogonal.fullMatrix (Sum.inl ())

theorem mem_C_Z_of {z : Fin 49 → ZMod 2} (hz : z ∈ D.dual) (h1 : one ⬝ᵥ z = 0) :
    z ∈ code.C_Z := by
  change z ∈ (LinearCode.ofGenerator triorthogonal.fullMatrix).dual
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  ext k
  rcases k with u | r
  · exact h1
  · have := LinearCode.mem_dual.1 hz _ (LinearCode.row_mem_ofGenerator G₀ r)
    exact this

theorem xDistGE : code.XDistGE 5 := fun v hv hlt => by
  rcases mem_dual_C_Z hv with h | ⟨a, ha, rfl⟩
  · exact h
  · exact absurd (isTransversalTCode.xDist a ha) (by omega)

theorem zDistGE : code.ZDistGE 5 := fun z hz hlt => by
  refine mem_C_Z_of hz ?_
  by_contra h
  exact absurd (isTransversalTCode.zDist z hz h) (by omega)

theorem three_le_of_mem_C_Z : ∀ z ∈ code.C_Z, z ≠ 0 → 3 ≤ hammingNorm z := by
  intro z hz hz0
  have hzD : z ∈ D.dual := LinearCode.mem_dual.2 fun x hx => by
    have := LinearCode.mem_dual.1 (code.orth hx) z hz
    rwa [dotProduct_comm] at this
  refine three_le_hammingNorm z hzD ?_ hz0
  rw [dotProduct_comm]
  exact LinearCode.mem_dual.1 one_mem_dual_C_Z z hz

theorem transversalT_mem (ψ : (Fin 49 → F2) → ℂ) (hψ : ψ ∈ code.toStabCode.codeSpace) :
    (Clifford.transversalT (Fin 49)).mulVec ψ ∈ code.toStabCode.codeSpace := by
  have h := triorthogonal.map_codeSpace_transversalSignedT hbal
  rw [Clifford.transversalSignedT_true] at h
  have := Submodule.mem_map_of_mem (f := (Clifford.transversalT (Fin 49)).mulVecLin) hψ
  rw [h, Matrix.mulVecLin_apply] at this
  exact this

theorem exp_pow_four (m : ℕ) :
    (Complex.exp ((m : ℂ) * (Real.pi / 4) * Complex.I)) ^ 4 = (-1) ^ m := by
  rw [← Complex.exp_natCast_mul, show ((4 : ℕ) : ℂ) * ((m : ℂ) * (Real.pi / 4) * Complex.I) =
    (m : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_natCast_mul,
    Complex.exp_pi_mul_I]

/-- `(T^{⊗49})^4` is not a scalar on the code space: it multiplies the coset states of `0` and of
the all-ones word by opposite phases. -/
theorem not_scalar : ¬ ∃ c : ℂ, ∀ ψ ∈ code.toStabCode.codeSpace,
    ((Clifford.transversalT (Fin 49)) ^ 4).mulVec ψ = c • ψ := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (hc _ (CSSCode.cosetState_mem_codeSpace code.C_Z.dual.zero_mem)) 0
  have h1 := congrFun (hc _ (CSSCode.cosetState_mem_codeSpace one_mem_dual_C_Z)) one
  rw [transversalT_pow_four_mulVec, exp_pow_four, Pi.smul_apply, smul_eq_mul] at h0 h1
  have e0 : code.cosetState 0 0 = 1 := by simp [CSSCode.cosetState]
  have e1 : code.cosetState one one = 1 := by simp [CSSCode.cosetState]
  have w0 : hammingNorm (0 : Fin 49 → F2) = 0 := hammingNorm_zero
  have w1 : hammingNorm one = 49 := by decide +kernel
  rw [e0, w0] at h0
  rw [e1, w1] at h1
  have hp := pow_ne_zero 4 (tPhase_ne_zero (ι := Fin 49))
  norm_num at h0 h1
  apply hp
  linear_combination (h0 - h1) / 2

/-- **The `[[49, 1, 5]]` code of Bravyi and Haah meets the hypotheses of
`fortyNine_le_card_of_transversalT`.** -/
theorem hypotheses :
    (∀ ψ ∈ code.toStabCode.codeSpace,
      (Clifford.transversalT (Fin 49)).mulVec ψ ∈ code.toStabCode.codeSpace) ∧
    (¬ ∃ c : ℂ, ∀ ψ ∈ code.toStabCode.codeSpace,
      ((Clifford.transversalT (Fin 49)) ^ 4).mulVec ψ = c • ψ) ∧
    code.XDistGE 5 ∧ code.ZDistGE 5 ∧ (∀ z ∈ code.C_Z, z ≠ 0 → 3 ≤ hammingNorm z) :=
  ⟨transversalT_mem, not_scalar, xDistGE, zDistGE, three_le_of_mem_C_Z⟩

/-- **The smallest CSS code with transversal non-Clifford `T`, distance 5 and no Z stabilizer of
weight 1 or 2 has exactly 49 qubits.** Every such code has at least 49 qubits
(`fortyNine_le_card_of_transversalT`), and the Bravyi–Haah code has 49. -/
theorem smallest :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : CSSCode ι),
      (∀ ψ ∈ C.toStabCode.codeSpace,
        (Clifford.transversalT ι).mulVec ψ ∈ C.toStabCode.codeSpace) →
      (¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
        ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ) →
      C.XDistGE 5 → C.ZDistGE 5 → (∀ z ∈ C.C_Z, z ≠ 0 → 3 ≤ hammingNorm z) →
      49 ≤ Fintype.card ι) ∧
    Fintype.card (Fin 49) = 49 ∧
    (∀ ψ ∈ code.toStabCode.codeSpace,
      (Clifford.transversalT (Fin 49)).mulVec ψ ∈ code.toStabCode.codeSpace) ∧
    (¬ ∃ c : ℂ, ∀ ψ ∈ code.toStabCode.codeSpace,
      ((Clifford.transversalT (Fin 49)) ^ 4).mulVec ψ = c • ψ) ∧
    code.XDistGE 5 ∧ code.ZDistGE 5 ∧ (∀ z ∈ code.C_Z, z ≠ 0 → 3 ≤ hammingNorm z) :=
  ⟨fun _ _ _ _ h1 h2 h3 h4 h5 => fortyNine_le_card_of_transversalT h1 h2 h3 h4 h5,
    Fintype.card_fin 49, hypotheses⟩

end TransversalT.BH49
