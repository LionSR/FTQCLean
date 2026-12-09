/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ConvolutionalDecoding

/-!
# The quantum Viterbi algorithm: the most-likely-error variant

Gottesman's Algorithm 9.2 is stated in two versions: one finds a lowest-weight error with the
measured syndrome, the other a most likely one. `FTQCLean.Stabilizer.ConvolutionalDecoding`
proves the lowest-weight version (`QConvCode.viterbiDecode_spec`). This file proves the
most-likely version.

In the book's step 3(a) the probability of the candidate `N_Q ⊗ R ⊗ P` is computed "by
multiplying the probability `p_Q` times the probability of `R ⊗ P`": the probability of an error
is the product of the probabilities of its pieces. We take this model at the granularity of the
blocks: the probability of a Pauli error `e` on the code terminated to `W` blocks is
`∏_{t < W} pr t (e_t)`, where `e_t` is the error on block `t` and `pr t` is any nonnegative
function on the Paulis of one block (it may differ from block to block; independent noise on the
qubits is the special case of a product over the qubits of the block). The table entries `p_P`
of the book are then products, and the dynamic program maximizes them. We run the generic
trellis algorithm (`FTQCLean.Classical.Viterbi`) with costs in the order dual of the
multiplicative monoid `ℝ≥0`, so that "least cost" means "largest product".

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.2.2, Algorithm 9.2 (pp. 150–151), the most-likely-error variant.

## Main definitions

* `QConvCode.blockProb`: the probability `∏_{t < W} pr t (e_t)` of a Pauli error.
* `QConvCode.probTrellis`, `QConvCode.mlViterbiDecode`: the most-likely quantum Viterbi decoder.

## Main statements

* `QConvCode.mlViterbiDecode_spec`: **correctness of the most-likely quantum Viterbi
  algorithm**: the decoder returns an error with the measured syndrome whose probability is at
  least that of every error with the measured syndrome.
-/

open Finset
open scoped NNReal

noncomputable section

namespace Convolutional

open Viterbi

namespace QConvCode

variable {ι κ : Type*} [Fintype ι] (Q : QConvCode ι κ)

/-- The cost type of the most-likely decoder: products of probabilities, ordered backwards, so
that the least cost is the largest product. -/
abbrev ProbCost : Type := (Additive ℝ≥0)ᵒᵈ

/-- The cost of a probability `x`. -/
def probCost (x : ℝ≥0) : ProbCost := OrderDual.toDual (Additive.ofMul x)

/-- The probability of a cost. -/
def costProb (c : ProbCost) : ℝ≥0 := (OrderDual.ofDual c).toMul

@[simp] theorem costProb_probCost (x : ℝ≥0) : costProb (probCost x) = x := rfl

theorem costProb_sum (s : Finset ℕ) (f : ℕ → ProbCost) :
    costProb (∑ i ∈ s, f i) = ∏ i ∈ s, costProb (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ← ih]; rfl

theorem costProb_le_costProb {c c' : ProbCost} : costProb c ≤ costProb c' ↔ c' ≤ c :=
  Iff.rfl

/-- The probability of the Pauli error `e` on the code terminated to `W` blocks, for independent
block errors: the product over the blocks `t` of `pr t (e_t)` (the product rule of Gottesman,
Algorithm 9.2, step 3(a)). -/
def blockProb (pr : ℕ → Symp ι F2 → ℝ≥0) (W : ℕ) (e : Symp (Fin W × ι) F2) : ℝ≥0 :=
  ∏ t : Fin W, pr t (Symp.block t e)

/-- The trellis of the most-likely quantum Viterbi algorithm (Gottesman, Algorithm 9.2): the
constraints of `syndTrellis` (the error must reproduce the measured syndrome), and as cost of the
block error `a` at time `i` its probability `pr i a`, in the reversed multiplicative order. -/
abbrev probTrellis (m W : ℕ) (σ : Q.FitsIn 0 W → F2) (pr : ℕ → Symp ι F2 → ℝ≥0) :
    Trellis (Symp ι F2) ProbCost :=
  { Q.syndTrellis m W σ with cost := fun i a => probCost (pr i a) }

/-- The most-likely quantum Viterbi decoder (Gottesman, Algorithm 9.2, the version with
probabilities): given the syndrome of an error on the code terminated to `W` blocks, run the
Viterbi algorithm for `W` steps, keeping for each state the most likely error ending in it, and
return the probability and the estimated error. -/
def mlViterbiDecode [DecidableEq ι] (m W : ℕ) (σ : Q.FitsIn 0 W → F2)
    (pr : ℕ → Symp ι F2 → ℝ≥0) : Option (ℝ≥0 × Symp (Fin W × ι) F2) :=
  ((Q.probTrellis m W σ pr).decode (Finset.univ : Finset (Symp ι F2)).toList W).map
    fun p => (costProb p.1, ofSeq W p.2)

variable {Q} {m : ℕ}

theorem feasible_probTrellis_iff (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) {W : ℕ}
    (σ : Q.FitsIn 0 W → F2) (pr : ℕ → Symp ι F2 → ℝ≥0) (y : ℕ → Symp ι F2) :
    (Q.probTrellis m W σ pr).Feasible W y ↔ (0 < W → Q.syndrome W (ofSeq W y) = σ) :=
  feasible_syndTrellis_iff hQ σ y

theorem costProb_total_probTrellis {W : ℕ} (σ : Q.FitsIn 0 W → F2)
    (pr : ℕ → Symp ι F2 → ℝ≥0) (y : ℕ → Symp ι F2) :
    costProb ((Q.probTrellis m W σ pr).total W y) = blockProb pr W (ofSeq W y) := by
  rw [Trellis.total, costProb_sum, blockProb,
    ← Fin.prod_univ_eq_prod_range (fun i => costProb (probCost (pr i (y i))))]
  simp

/-- **Correctness of the most-likely quantum Viterbi algorithm** (Gottesman, Algorithm 9.2, the
version with probabilities). For a convolutional code whose generators reach over `m + 1`
blocks, terminated to `W` blocks, with block errors independent of probabilities `pr t`, and the
syndrome of any error `r`, the decoder returns a Pauli `e` with the same syndrome and probability
`c`, and every Pauli with that syndrome has probability at most `c`: the decoder finds a most
likely error consistent with the syndrome. -/
theorem mlViterbiDecode_spec [DecidableEq ι] (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1))
    {W : ℕ} (pr : ℕ → Symp ι F2 → ℝ≥0) (r : Symp (Fin W × ι) F2) :
    ∃ c e, Q.mlViterbiDecode m W (Q.syndrome W r) pr = some (c, e) ∧ blockProb pr W e = c ∧
      Q.syndrome W e = Q.syndrome W r ∧
      ∀ e', Q.syndrome W e' = Q.syndrome W r → blockProb pr W e' ≤ c := by
  set T := Q.probTrellis m W (Q.syndrome W r) pr
  have halph : ∀ a : Symp ι F2, a ∈ (Finset.univ : Finset (Symp ι F2)).toList := by simp
  have hW0 : ∀ e e' : Symp (Fin W × ι) F2, ¬0 < W → Q.syndrome W e = Q.syndrome W e' :=
    fun e e' hW => by
      have : W = 0 := by omega
      subst this; exact congrArg _ (Subsingleton.elim _ _)
  have hfeas : ∀ e', Q.syndrome W e' = Q.syndrome W r → T.Feasible W (errSeq e') :=
    fun e' he' => (feasible_probTrellis_iff hQ _ pr _).2 fun _ => by rw [ofSeq_errSeq, he']
  cases hd : T.decode (Finset.univ : Finset (Symp ι F2)).toList W with
  | none => exact absurd (hfeas r rfl) ((T.decode_eq_none_iff halph _).1 hd _)
  | some p =>
    obtain ⟨c, y⟩ := p
    obtain ⟨hf, hc, hopt⟩ := T.decode_spec halph hd
    have hs := (feasible_probTrellis_iff hQ _ pr y).1 hf
    refine ⟨costProb c, ofSeq W y, by simp [mlViterbiDecode, T, hd],
      by rw [← hc, costProb_total_probTrellis], ?_, fun e' he' => ?_⟩
    · by_cases hW : 0 < W
      · exact hs hW
      · exact hW0 _ _ hW
    · have h := costProb_le_costProb.2 (hopt _ (hfeas e' he'))
      rwa [costProb_total_probTrellis, ofSeq_errSeq] at h

end QConvCode

end Convolutional
