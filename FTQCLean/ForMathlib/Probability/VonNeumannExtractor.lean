/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Von Neumann's unbiasing trick

Flip a coin of unknown bias `p` twice: output `1` on `HT`, `0` on `TH`, and nothing on `HH`
or `TT`. Both outputs have probability `p (1 - p)`, so every emitted bit is fair.

We work with a general *block extractor* `ext : α → Option β` on a finite block alphabet with
weights `μ`, such that each output symbol has the same probability `c`
(`VonNeumannExtractor.Balanced`). Applying it to `n` i.i.d. blocks:

* `VonNeumannExtractor.prob_pattern`: the probability of the output pattern
  `o : Fin n → Option β` is `∏_i ν (o i)` with `ν (some b) = c`;
* `VonNeumannExtractor.prob_eq_of_none_iff`: it depends on `o` only through *which* blocks
  emit — conditioned on the emitting blocks, the output bits are exactly uniform;
* `VonNeumannExtractor.expected_count`: the expected number of output symbols is
  `n · ∑_{y emits} μ y`;
* `VonNeumannExtractor.vn_balanced`, `VonNeumannExtractor.vn_expected`: von Neumann's pair
  extractor is balanced with `c = p (1 - p)` and emits `2 n p (1 - p)` bits on average.

## References

* J. von Neumann, *Various techniques used in connection with random digits*, 1951.
-/

open Finset

namespace VonNeumannExtractor

variable {α β : Type*} [Fintype α] [DecidableEq β] (μ : α → ℝ) (ext : α → Option β)

/-- Every output symbol has the same probability `c`. -/
def Balanced (c : ℝ) : Prop := ∀ b : β, ∑ y ∈ univ.filter (fun y => ext y = some b), μ y = c

/-- Probability of a per-block output. -/
noncomputable def ν (o : Option β) : ℝ := ∑ y ∈ univ.filter (fun y => ext y = o), μ y

/-- Probability that the `n` blocks produce the output pattern `o`. -/
noncomputable def prob {n : ℕ} (o : Fin n → Option β) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Fin n → α => ∀ i, ext (x i) = o i), ∏ i, μ (x i)

theorem prob_pattern {n : ℕ} (o : Fin n → Option β) : prob μ ext o = ∏ i, ν μ ext (o i) := by
  classical
  unfold prob ν
  rw [prod_univ_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp [Fintype.mem_piFinset]

/-- **Uniformity.** Two output patterns emitting at the same blocks are equally likely. -/
theorem prob_eq_of_none_iff {c : ℝ} (hb : Balanced μ ext c) {n : ℕ} {o o' : Fin n → Option β}
    (h : ∀ i, o i = none ↔ o' i = none) : prob μ ext o = prob μ ext o' := by
  rw [prob_pattern, prob_pattern]
  refine prod_congr rfl fun i _ => ?_
  rcases ho : o i with _ | b
  · rw [(h i).1 ho]
  · rcases ho' : o' i with _ | b'
    · exact absurd ((h i).2 ho') (by simp [ho])
    · unfold ν; rw [hb b, hb b']

/-- Marginal of a product weight. -/
theorem sum_prod_mul {n : ℕ} (hμ : ∑ y, μ y = 1) (i : Fin n) (g : α → ℝ) :
    ∑ x : Fin n → α, (∏ j, μ (x j)) * g (x i) = ∑ y, μ y * g y := by
  calc ∑ x : Fin n → α, (∏ j, μ (x j)) * g (x i)
      = ∑ x : Fin n → α, ∏ j, μ (x j) * (if j = i then g (x j) else 1) := by
        refine sum_congr rfl fun x _ => ?_
        rw [prod_mul_distrib, prod_ite_eq' univ i (fun j => g (x j)), ite_eq_left (mem_univ i)]
    _ = ∏ j, ∑ y, μ y * (if j = i then g y else 1) :=
        (Fintype.prod_sum (fun j y => μ y * (if j = i then g y else 1))).symm
    _ = ∑ y, μ y * g y := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        simp only [ite_true]
        rw [prod_eq_one fun j hj => by simp [(ne_of_mem_erase hj), hμ], mul_one]

omit [DecidableEq β] in
/-- **Expected number of output symbols.** -/
theorem expected_count {n : ℕ} (hμ : ∑ y, μ y = 1) :
    ∑ x : Fin n → α, (∏ j, μ (x j)) * ((univ.filter fun i => (ext (x i)).isSome).card : ℝ) =
      n * ∑ y, μ y * (if (ext y).isSome then 1 else 0) := by
  have : ∀ x : Fin n → α, ((univ.filter fun i => (ext (x i)).isSome).card : ℝ) =
      ∑ i, (if (ext (x i)).isSome then 1 else 0) := fun x => by
    rw [card_filter]; push_cast; rfl
  simp_rw [this, mul_sum]
  rw [sum_comm]
  calc ∑ i, ∑ x : Fin n → α, (∏ j, μ (x j)) * (if (ext (x i)).isSome then (1 : ℝ) else 0)
      = ∑ _i : Fin n, ∑ y, μ y * (if (ext y).isSome then (1 : ℝ) else 0) :=
        sum_congr rfl fun i _ => sum_prod_mul μ hμ i (fun y => if (ext y).isSome then 1 else 0)
    _ = _ := by simp [mul_sum, mul_ite]

/-! ### Von Neumann's pair extractor -/

/-- A `p`-biased coin. -/
def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Weight of a pair of independent flips. -/
def pair (p : ℝ) (y : Bool × Bool) : ℝ := coin p y.1 * coin p y.2

/-- `HT ↦ 1`, `TH ↦ 0`, otherwise nothing. -/
def vn (y : Bool × Bool) : Option Bool := if y.1 = y.2 then none else some y.1

theorem pair_sum (p : ℝ) : ∑ y, pair p y = 1 := by
  simp [pair, coin, Fintype.sum_prod_type]; ring

theorem vn_balanced (p : ℝ) : Balanced (pair p) vn (p * (1 - p)) := by
  intro b
  rw [sum_filter, Fintype.sum_prod_type]
  cases b
  · simp [pair, coin, vn, mul_comm]
  · simp [pair, coin, vn]

theorem vn_expected (p : ℝ) (n : ℕ) :
    ∑ x : Fin n → Bool × Bool, (∏ j, pair p (x j)) *
      ((univ.filter fun i => (vn (x i)).isSome).card : ℝ) = n * (2 * p * (1 - p)) := by
  rw [expected_count _ _ (pair_sum p)]
  congr 1
  simp [pair, coin, vn, Fintype.sum_prod_type]
  ring

end VonNeumannExtractor
