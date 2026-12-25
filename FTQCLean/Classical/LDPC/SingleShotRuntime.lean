/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SingleShot

/-!
# The noisy-syndrome small-set-flip decoder stops quickly

Every admissible flip of the noisy-syndrome decoder lowers the weight of the observed syndrome
(`SingleShot.Adm.lt`). Hence every run of the decoder from the observed syndrome `σ` has at most
`|σ| ≤ |κ|` flips: the number of decoding steps is at most the number of checks, which is linear
in the length for LDPC codes. This is the part of the linear running time of Leverrier–Tillich–
Zémor (arXiv:1504.00822) and Fawzi–Grospellier–Leverrier (arXiv:1808.03821, Algorithm 2) that
counts iterations; each iteration searches the subsets of one generator, a constant number for
bounded generator size.

## Main statements

* `SingleShot.add_hammingNorm_le_of_steps`: a run of `n` flips lowers the observed syndrome
  weight by at least `n`.
* `SingleShot.steps_le_card`: a run has at most `|κ|` flips.
-/

open Finset Matrix

namespace SingleShot

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

/-- Every flip lowers the weight of the observed syndrome. -/
theorem Step.lt {a b : (κ → F2) × (Q → F2)} (h : Step HX G K a b) :
    hammingNorm b.1 < hammingNorm a.1 := by
  cases h with
  | flip _ _ F hF => exact hF.lt

/-- **A run of `n` flips lowers the observed syndrome weight by at least `n`.** -/
theorem add_hammingNorm_le_of_steps {s : ℕ → (κ → F2) × (Q → F2)} :
    ∀ n, (∀ i < n, Step HX G K (s i) (s (i + 1))) →
      n + hammingNorm (s n).1 ≤ hammingNorm (s 0).1 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := (h n (Nat.lt_succ_self n)).lt
    omega

/-- **The decoder stops within `|κ|` flips**: every run from `(σ, C)` has at most
`|σ| ≤ |κ|` flips. -/
theorem steps_le_card {s : ℕ → (κ → F2) × (Q → F2)} {n : ℕ}
    (h : ∀ i < n, Step HX G K (s i) (s (i + 1))) :
    n ≤ hammingNorm (s 0).1 ∧ hammingNorm (s 0).1 ≤ Fintype.card κ :=
  ⟨le_trans (Nat.le_add_right _ _) (add_hammingNorm_le_of_steps n h), hammingNorm_le_card_fintype⟩

end SingleShot
