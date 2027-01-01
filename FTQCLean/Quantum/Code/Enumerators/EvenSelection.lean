/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.EvenShell
import FTQCLean.Classical.Weights.DelsarteLP
import FTQCLean.Binary.F2

/-!
# Zero-sum subsets of a prescribed even size

New consequence of the one-sided shell bound and MacWilliams.
For *any* list of at least `5h` binary vectors with at most about
`h/10` coordinates one can select exactly `2h` positions summing to
zero. The application chooses sites while imposing all pairwise
commutators at once.
-/

open Finset Module

namespace BinaryShell

variable {h d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Every binary space of sufficiently small codimension contains a
word of weight exactly two fifths of the length. -/
theorem dual_word (C : LinearCode F2 ι) (hn : Fintype.card ι = 5 * h)
    (hs : finrank F2 C ≤ d) (hd : 20 * (d / 2 + 1) ≤ h) :
    ∃ x ∈ C.dual, hammingNorm x = 2 * h := by
  classical
  by_contra! hw
  have h₀ : ClassicalCode.weightCount (C.dual : Set (ι → F2)) (2 * h) = 0 :=
    ClassicalCode.weightCount_eq_zero_iff.mpr hw
  let A (i : ℕ) := (ClassicalCode.weightCount (C : Set (ι → F2)) i : ℝ)
  have hc : (Nat.card C : ℝ) ≤ 2 ^ d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2), ZMod.card]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have h₁ : ∑ i ∈ range (5 * h + 1), A i = (Nat.card C : ℝ) := by
    simp only [A, ← Nat.cast_sum, ← hn, ClassicalCode.sum_weightCount, Set.ncard_def]
    rfl
  have h₂ : ∑ i ∈ range (5 * h + 1), A i * value h i = 0 := by
    have hmw := congrArg (Int.cast : ℤ → ℝ) (C.macWilliams (2 * h))
    rw [h₀, hn, ZMod.card] at hmw
    push_cast at hmw
    simpa only [mul_zero, A, value] using hmw.symm
  have hlo := single_le_sum
    (f := fun i => A i * (value h 0 + 2 ^ d * value h i))
    (fun i hi => mul_nonneg (show 0 ≤ A i by unfold A; positivity)
      (lower hd (Nat.le_of_lt_succ (mem_range.mp hi))))
    (show 0 ∈ range (5 * h + 1) by simp)
  have ha : A 0 = 1 := by simp [A, C.weightCount_zero]
  simp_rw [ha, one_mul, mul_add, mul_left_comm (A _) ((2 : ℝ) ^ d), sum_add_distrib,
    ← sum_mul, ← mul_sum, h₁, h₂] at hlo
  linarith only [pos h, hlo, mul_le_mul_of_nonneg_right hc (pos h).le]

/-- Select precisely `2h` positions obeying all the linear constraints. -/
theorem select_exact (v : ι → κ → F2) (hn : Fintype.card ι = 5 * h)
    (hd : 20 * (Fintype.card κ / 2 + 1) ≤ h) :
    ∃ s : Finset ι, s.card = 2 * h ∧ ∀ j, ∑ i ∈ s, v i j = 0 := by
  let rows (j : κ) (i : ι) := v i j
  obtain ⟨x, hx, hw⟩ := dual_word (Submodule.span F2 (Set.range rows)) hn
    (finrank_range_le_card rows) hd
  refine ⟨univ.filter (fun i => x i ≠ 0), hw, fun j => ?_⟩
  have hh := LinearCode.mem_dual_span.mp hx (rows j) (Set.mem_range_self j)
  refine Eq.trans ?_ hh
  rw [sum_filter, dotProduct]
  apply sum_congr rfl
  intro i hi
  rcases F2.eq_zero_or_eq_one (x i) with hi | hi <;> simp [hi, rows]

/-- Form an ordered sublist without repetitions. Extra candidates
can be discarded before the selection. -/
theorem select (v : ι → κ → F2) (hn : 5 * h ≤ Fintype.card ι)
    (hd : 20 * (Fintype.card κ / 2 + 1) ≤ h) :
    ∃ e : Fin (2 * h) ↪ ι, ∀ j, ∑ i, v (e i) j = 0 := by
  classical
  let f := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (5 * h)) ≤ Fintype.card ι by simpa using hn) |>.some
  obtain ⟨s, hs, hz⟩ := select_exact (fun i => v (f i)) (Fintype.card_fin _) hd
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = 2 * h by simpa using hs)).symm
  refine ⟨(e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))).trans f, fun j => ?_⟩
  change ∑ i, v (f (e i)) j = 0
  rw [e.sum_comp (fun i : s => v (f i) j)]
  exact (Finset.sum_attach s (fun i => v (f i) j)).trans (hz j)

end BinaryShell
