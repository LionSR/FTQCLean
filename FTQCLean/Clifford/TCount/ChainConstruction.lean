/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.Construction

/-!
# Chains of `CCZ` blocks: a phase polynomial with `4k + 3` odd terms

For maps `v w : ℕ → D` and `k ≥ 1`, the phase `∑_{i=1}^k 4 x_{v(i-1)} x_{w i} x_{v i}` has a
phase polynomial with exactly `4k + 3` odd terms (`TCount.chainTerms_spec`). This is the splicing
construction of arXiv:2610.01024v3, Lemma 39 (ii) and Proposition 39 along a path: block `i` is
the seven-term `CCZ` polynomial lifted by `y_i = x_{w 1} ⊕ ⋯ ⊕ x_{w (i-1)}`; the term
`[x_{v(i-1)} ⊕ y_i]` of block `i` and the terms `[x_{w i} ⊕ y_i]`,
`[x_{w i} ⊕ x_{v i} ⊕ y_i]` of block `i` (its port for block `i+1`) are omitted.
No distinctness is assumed, so `v k = v 0` gives a cycle.
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- `y_i = x_{w 1} ⊕ ⋯ ⊕ x_{w (i-1)}`. -/
def chainLift (w : ℕ → D) : ℕ → Aff D
  | 0 => 0
  | 1 => 0
  | i + 2 => chainLift w (i + 1) + Aff.var (w (i + 1))

omit [Fintype D] in
lemma chainLift_succ (w : ℕ → D) (i : ℕ) (hi : 1 ≤ i) :
    chainLift w (i + 1) = chainLift w i + Aff.var (w i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show 1 + j + 1 = j + 2 by omega, chainLift, show 1 + j = j + 1 by omega]

/-- The terms of block `i` (on `a = v(i-1)`, `b = w i`, `c = v i`) lifted by `y`, without
`[a ⊕ y]` unless `first`, and without `[b ⊕ y]`, `[b ⊕ c ⊕ y]` unless `last`. -/
def blockTerms (a b c : D) (y : Aff D) (first last : Bool) : List (Term D) :=
  (if first then [⟨1, Aff.var a + y⟩] else []) ++
  (if last then [⟨1, Aff.var b + y⟩, ⟨-1, Aff.var b + Aff.var c + y⟩] else []) ++
  [⟨1, Aff.var c + y⟩, ⟨-1, Aff.var a + Aff.var b + y⟩, ⟨-1, Aff.var a + Aff.var c + y⟩,
    ⟨1, Aff.var a + Aff.var b + Aff.var c + y⟩]

omit [Fintype D] in
lemma oddCount_blockTerms (a b c : D) (y : Aff D) (first last : Bool) :
    oddCount (blockTerms a b c y first last) =
      4 + (if first then 1 else 0) + (if last then 2 else 0) := by
  have h1 : odd8 1 = 1 := by decide
  have h7 : odd8 (-1) = 1 := by decide
  cases first <;> cases last <;> simp [blockTerms, oddCount, h1, h7]

lemma evalTerms_blockTerms (a b c : D) (y : Aff D) (first last : Bool) (x : D → ZMod 2) :
    evalTerms (blockTerms a b c y first last) x =
      four (x a * x b * x c) + bitZ8 (y.eval x)
        - (if first then 0 else bitZ8 (x a + y.eval x))
        - (if last then 0 else bitZ8 (x b + y.eval x) - bitZ8 (x b + x c + y.eval x)) := by
  have key : ∀ A B C Y : ZMod 2,
      bitZ8 (A + Y) + (bitZ8 (B + Y) - bitZ8 (B + C + Y)) + (bitZ8 (C + Y)
        - bitZ8 (A + B + Y) - bitZ8 (A + C + Y) + bitZ8 (A + B + C + Y)) =
      four (A * B * C) + bitZ8 Y := by decide
  have := key (x a) (x b) (x c) (y.eval x)
  cases first <;> cases last <;>
  · simp only [blockTerms, evalTerms_append, evalTerms_cons, evalTerms_nil, Term.eval,
      Aff.eval_add, Aff.eval_var, ite_true, ite_false, Bool.false_eq_true]
    linear_combination this

variable (v w : ℕ → D)

/-- Blocks `1, …, k`, all without their last port. -/
def openChain : ℕ → List (Term D)
  | 0 => []
  | k + 1 => openChain k ++ blockTerms (v k) (w (k + 1)) (v (k + 1)) (chainLift w (k + 1))
      (k == 0) false

/-- The chain polynomial for blocks `1, …, k`. -/
def chainTerms (k : ℕ) : List (Term D) :=
  openChain v w (k - 1) ++ blockTerms (v (k - 1)) (w k) (v k) (chainLift w k) (k == 1) true

/-- The phase `∑_{i=1}^k 4 x_{v(i-1)} x_{w i} x_{v i}`. -/
def chainPhase (k : ℕ) (x : D → ZMod 2) : ZMod 8 :=
  ∑ i ∈ range k, four (x (v i) * x (w (i + 1)) * x (v (i + 1)))

omit [Fintype D] in
lemma oddCount_openChain (k : ℕ) (hk : 1 ≤ k) : oddCount (openChain v w k) = 4 * k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp only [openChain, List.nil_append, oddCount_blockTerms]; rfl
  | succ k hk ih =>
    rw [openChain, oddCount_append, ih, oddCount_blockTerms]
    have : (k == 0) = false := by simp; omega
    simp [this]; ring

lemma evalTerms_openChain (k : ℕ) (hk : 1 ≤ k) (x : D → ZMod 2) :
    evalTerms (openChain v w k) x = chainPhase v w k x
      - bitZ8 ((chainLift w (k + 1)).eval x) + bitZ8 (x (v k) + (chainLift w (k + 1)).eval x) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [openChain, List.nil_append, evalTerms_blockTerms, chainPhase,
      Finset.sum_range_one, chainLift, Aff.eval_zero, beq_self_eq_true, ite_true, ite_false,
      Bool.false_eq_true, add_zero, zero_add, Aff.eval_add, Aff.eval_var]
    have h0 : bitZ8 0 = 0 := by decide
    rw [h0]
    ring_nf
  | succ k hk ih =>
    rw [openChain, evalTerms_append, ih, evalTerms_blockTerms, chainLift_succ w (k + 1) (by omega)]
    have : (k == 0) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false, chainPhase, Finset.sum_range_succ,
      Aff.eval_add, Aff.eval_var]
    ring_nf

/-- **The chain polynomial** (arXiv:2610.01024v3, Lemma 39 (ii) along a path): for `k ≥ 1` it
represents `∑_{i=1}^k 4 x_{v(i-1)} x_{w i} x_{v i}` exactly, with `4k + 3` odd terms. -/
theorem chainTerms_spec (k : ℕ) (hk : 1 ≤ k) :
    oddCount (chainTerms v w k) = 4 * k + 3 ∧
      ∀ x, evalTerms (chainTerms v w k) x = chainPhase v w k x + 0 := by
  constructor
  · rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      simp [chainTerms, openChain, oddCount_blockTerms]
    · rw [chainTerms, oddCount_append, oddCount_openChain v w (k - 1) (by omega),
        oddCount_blockTerms]
      have : (k == 1) = false := by simp; omega
      simp [this]; omega
  · intro x
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      simp only [chainTerms, openChain, Nat.sub_self, List.nil_append, evalTerms_blockTerms,
        chainLift, Aff.eval_zero, beq_self_eq_true, ite_true, chainPhase, Finset.sum_range_one,
        add_zero, sub_zero]
      have h0 : bitZ8 0 = 0 := by decide
      rw [h0, add_zero]
    · rw [chainTerms, evalTerms_append, evalTerms_openChain v w (k - 1) (by omega),
        evalTerms_blockTerms, show k - 1 + 1 = k by omega]
      have : (k == 1) = false := by simp; omega
      simp only [this, Bool.false_eq_true, ite_true, ite_false, sub_zero, add_zero]
      have hs : chainPhase v w k x = chainPhase v w (k - 1) x +
          four (x (v (k - 1)) * x (w k) * x (v k)) := by
        conv_lhs => rw [show k = k - 1 + 1 by omega]
        rw [chainPhase, Finset.sum_range_succ, show k - 1 + 1 = k by omega]
        rfl
      rw [hs]
      ring

end TCount
