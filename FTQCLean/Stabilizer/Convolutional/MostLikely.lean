/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Convolutional.Decoding

/-!
# The quantum Viterbi algorithm with probabilities as costs: most-likely decoding

`FTQCLean.Stabilizer.Convolutional.Decoding` runs the quantum Viterbi algorithm (Gottesman,
Algorithm 9.2) with the Pauli weight as the cost of a block error, and so finds a
*lowest-weight* error with the measured syndrome. Algorithm 9.2 also allows the "probability"
entries `p_P` in its table: it then finds the *most likely* error consistent with the syndrome,
for a noise model in which the blocks of `r` qubits fail independently, block `t` suffering the
Pauli error `P` with probability `p_t(P)`.

The decoder with an arbitrary cost `cost : ℕ → Symp ι F2 → C` of a block error, with values in any
linearly ordered additive monoid, returns a correction of minimal total cost among all Paulis with
the measured syndrome (`QConvCode.viterbiDecodeCost_spec`). Most-likely decoding is the instance in
which the costs are the probabilities `p_t(P) ∈ ℝ≥0` themselves, added by multiplication and
ordered backwards (the monoid `(Additive ℝ≥0)ᵒᵈ`): the sum of the costs along a path is the product
of the probabilities, and the cheapest path is the most likely error. Probability `0` (weight `∞`
in the book's step 1) is allowed; no logarithms are needed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.2, Algorithm 9.2 (pp. 150–151).

## Main definitions

* `QConvCode.blockProb`: the probability of a Pauli under independent block errors.
* `QConvCode.viterbiDecodeML`: the most-likely-error quantum Viterbi decoder.

## Main statements

* `QConvCode.viterbiDecodeML_spec`: **Algorithm 9.2 finds a most likely error**: the returned
  Pauli has the measured syndrome, and no Pauli with that syndrome is more likely.
* `QConvCode.viterbiDecodeML_isMostLikely_given_syndrome`: the same statement for the
  conditional distribution of the error given its syndrome.
-/

open Finset
open scoped NNReal

noncomputable section

namespace Convolutional

open Viterbi

namespace QConvCode

variable {ι κ : Type*} [Fintype ι] (Q : QConvCode ι κ)

/-! ### Most-likely decoding -/

section MostLikely

/-- The probability `∏_t p_t(e_t)` of the Pauli error `e` on the code terminated to `W` blocks
when the blocks fail independently, block `t` suffering the Pauli `P` with probability
`p t P`. -/
def blockProb (p : ℕ → Symp ι F2 → ℝ≥0) (W : ℕ) (e : Symp (Fin W × ι) F2) : ℝ≥0 :=
  ∏ t : Fin W, p t (Symp.block t e)

/-- The cost used for most-likely decoding: the probability itself, in the monoid
`(Additive ℝ≥0)ᵒᵈ` where addition is multiplication and the order is reversed. -/
def probCost (p : ℕ → Symp ι F2 → ℝ≥0) : ℕ → Symp ι F2 → (Additive ℝ≥0)ᵒᵈ :=
  fun t a => OrderDual.toDual (Additive.ofMul (p t a))

omit [Fintype ι] in
theorem blockCost_probCost (p : ℕ → Symp ι F2 → ℝ≥0) (W : ℕ) (e : Symp (Fin W × ι) F2) :
    blockCost (probCost p) W e = OrderDual.toDual (Additive.ofMul (blockProb p W e)) := by
  rw [blockCost, blockProb, ofMul_prod]
  rfl

/-- The most-likely-error quantum Viterbi decoder (Gottesman, Algorithm 9.2, with the
probabilities `p_P` in the table): the Viterbi algorithm with the block probabilities as
multiplicative costs, of which the most likely path is kept. -/
def viterbiDecodeML [DecidableEq ι] (m W : ℕ) (σ : Q.FitsIn 0 W → F2)
    (p : ℕ → Symp ι F2 → ℝ≥0) : Option (Symp (Fin W × ι) F2) :=
  (Q.viterbiDecodeCost m W σ (probCost p)).map Prod.snd

variable {Q} {m : ℕ}

/-- **The quantum Viterbi algorithm finds a most likely error** (Gottesman, Algorithm 9.2:
"to determine the most likely (or lowest-weight) error"). For a convolutional code whose
generators reach over `m + 1` blocks, terminated to `W` blocks, independent block errors with
arbitrary (time-dependent) probabilities `p t P`, and the syndrome of any error `r`, the
decoder returns a Pauli `e` with the measured syndrome, and every Pauli `e'` with that syndrome
is at most as likely as `e`. -/
theorem viterbiDecodeML_spec [DecidableEq ι] (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1))
    {W : ℕ} (p : ℕ → Symp ι F2 → ℝ≥0) (r : Symp (Fin W × ι) F2) :
    ∃ e, Q.viterbiDecodeML m W (Q.syndrome W r) p = some e ∧
      Q.syndrome W e = Q.syndrome W r ∧
      ∀ e', Q.syndrome W e' = Q.syndrome W r → blockProb p W e' ≤ blockProb p W e := by
  obtain ⟨c, e, hd, hc, hs, hopt⟩ := viterbiDecodeCost_spec hQ (probCost p) r
  refine ⟨e, by simp [viterbiDecodeML, hd], hs, fun e' he' => ?_⟩
  have h := hopt e' he'
  rw [← hc, blockCost_probCost, blockCost_probCost, OrderDual.toDual_le_toDual,
    Additive.ofMul_le] at h
  exact h

open Classical in
/-- **Most likely given the syndrome.** Among the errors with the measured syndrome, the
conditional probability `Pr(e | σ) = Pr(e) / ∑_{e' : σ(e') = σ} Pr(e')` is largest at the
output of the decoder. -/
theorem viterbiDecodeML_isMostLikely_given_syndrome [DecidableEq ι]
    (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) {W : ℕ} (p : ℕ → Symp ι F2 → ℝ≥0)
    (r : Symp (Fin W × ι) F2) :
    ∃ e, Q.viterbiDecodeML m W (Q.syndrome W r) p = some e ∧
      Q.syndrome W e = Q.syndrome W r ∧
      ∀ e', Q.syndrome W e' = Q.syndrome W r →
        blockProb p W e' / ∑ f ∈ univ.filter (fun f => Q.syndrome W f = Q.syndrome W r),
            blockProb p W f ≤
          blockProb p W e / ∑ f ∈ univ.filter (fun f => Q.syndrome W f = Q.syndrome W r),
            blockProb p W f := by
  obtain ⟨e, hd, hs, hopt⟩ := viterbiDecodeML_spec hQ p r
  exact ⟨e, hd, hs, fun e' he' => div_le_div_of_nonneg_right (hopt e' he') (by positivity)⟩

end MostLikely

end QConvCode

end Convolutional
