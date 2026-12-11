/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Distill134.Round

/-!
# Protocol 13.4, step 8: iterated rounds and the count of bad magic states

Gottesman, Protocol 13.4, step 8, and the paragraph on iteration after the protocol (p. 240): the
outputs of one round are the inputs of the next, and two rounds detect up to eight erroneous magic
states in the pool of `15²`. This file states the iteration for every code with fault-tolerant
Clifford gadgets and every `t`, as a statement about the encoded circuit with faults.

A distillation tree has noisy magic blocks at its leaves and a round of
`FTQCSkel.FT.Distill134.Round` at every node. Every round applies its error correction to its
inputs, also from the second round on.

## Results

* `Tree.isFTPrep`: a good tree (at every node at most two children are not good) is a
  fault-tolerant preparation of the encoded magic state.
* `Tree.good_of_badLeaves_lt`, `Tree.isFTPrep_of_badLeaves_lt`: a tree of `n` rounds within its
  budgets with fewer than `3 ^ n` bad leaves is good.
* `two_rounds_isFTPrep`: two rounds with at most eight bad magic states among the `15²`.

The probabilistic form of the count (error rates `p`, `O(p³)`, `O(p⁹)`) is
`Distillation.treeError_eq_distill15Err` with `distill15Err_le_triply_exp`, and the sharpness of
`3 ^ n` is `Distillation.qrm15_tree_threshold`.
-/

open Finset Matrix

namespace Distill134

open QCode DistillGadget DistillSteps

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}

variable (D : QCode.IdealDecoder C t L1) in
/-- **A distillation tree** (step 8): a leaf is a noisy magic block (step 1) with a claimed
weight of its error; a node is a round of Protocol 13.4 applied to the outputs of 15 subtrees. -/
inductive Tree (O : Type) : Type
  | leaf (ψ : (∀ i, X i) → ℂ) (r : ℕ) : Tree O
  | node (R : Round D O) (child : Q15 → Tree O) : Tree O

variable {D : QCode.IdealDecoder C t L1} {O : Type}

/-- The (unnormalized) output state of a distillation tree. -/
noncomputable def Tree.state : Tree D O → (∀ i, X i) → ℂ
  | .leaf ψ _ => ψ
  | .node R child => R.op *ᵥ blockVec fun j => (child j).state

/-- The claimed weight of the error of the output of a distillation tree. -/
def Tree.outFaults : Tree D O → ℕ
  | .leaf _ r => r
  | .node R _ => R.outFaults

/-- **A good distillation tree**: a good leaf is a fault-tolerant preparation of `|T⟩`; a good
node is an accepted round within its budgets with at most two children that are not good. -/
def Tree.Good : Tree D O → Prop
  | .leaf ψ r => D.IsFTPrep magicL ψ r
  | .node R child => ∃ E : Finset Q15, E.card ≤ 2 ∧
      (∀ j, j ∉ E → (child j).Good ∧ (child j).outFaults + R.sEC j ≤ t) ∧
      R.Accepted ∧ (∀ j, R.blockFaults j ≤ t) ∧ R.outFaults ≤ t

/-- **Step 8 of Protocol 13.4, any number of rounds, any code, any `t`**: the output of a good
distillation tree is a fault-tolerant preparation of `|T⟩`, with an error of weight at most the
faults of steps 6–7 of its last round. The subtrees that are not good are arbitrary. -/
theorem Tree.isFTPrep (T : Tree D O) (hT : T.Good) : D.IsFTPrep magicL T.state T.outFaults := by
  induction T with
  | leaf ψ r => exact hT
  | node R child ih =>
    obtain ⟨E, hE, hch, hacc, hblk, hout⟩ := hT
    exact R.isFTPrep_blockVec hE (fun j hj => ih j (hch j hj).1) (fun j hj => (hch j hj).2)
      hacc hblk hout

/-- A tree whose rounds are all accepted and within their budgets, whatever its leaves are. -/
def Tree.InBudget : Tree D O → Prop
  | .leaf _ _ => True
  | .node R child => R.Accepted ∧ (∀ j, R.blockFaults j ≤ t) ∧ R.outFaults ≤ t ∧
      (∀ j, (child j).outFaults + R.sEC j ≤ t) ∧ ∀ j, (child j).InBudget

/-- A tree of exactly `n` rounds on every branch. -/
def Tree.Uniform : ℕ → Tree D O → Prop
  | 0, .leaf _ _ => True
  | n + 1, .node _ child => ∀ j, (child j).Uniform n
  | _, _ => False

open Classical in
/-- The number of bad leaves: the magic blocks of step 1 that are not fault-tolerant preparations
of `|T⟩` with their claimed weight. -/
noncomputable def Tree.badLeaves : Tree D O → ℕ
  | .leaf ψ r => if D.IsFTPrep magicL ψ r then 0 else 1
  | .node _ child => ∑ j, (child j).badLeaves

-- SKEL unit=g13.distill134_round size=S route=induction on n; children with 3^n bad leaves: ≤ 2
/-- **Counting bad magic states**: a tree of `n` rounds within its budgets with fewer than `3 ^ n`
bad leaves is good, because at most two children of a node can have `3 ^ n` bad leaves each. -/
theorem Tree.good_of_badLeaves_lt :
    ∀ (n : ℕ) (T : Tree D O), T.Uniform n → T.InBudget → T.badLeaves < 3 ^ n → T.Good := by
  sorry

/-- **`n` rounds of Protocol 13.4 tolerate `3 ^ n - 1` bad magic states**: the output is a
fault-tolerant preparation of `|T⟩` when all rounds are within their budgets. -/
theorem Tree.isFTPrep_of_badLeaves_lt {n : ℕ} (T : Tree D O) (hn : T.Uniform n)
    (hT : T.InBudget) (hbad : T.badLeaves < 3 ^ n) : D.IsFTPrep magicL T.state T.outFaults :=
  T.isFTPrep (Tree.good_of_badLeaves_lt n T hn hT hbad)

-- SKEL unit=g13.distill134_round size=S route=first rounds with ≥ 3 bad inputs: ≤ 2; blockVec
/-- **Two rounds detect up to eight erroneous magic states in the pool of `15²`** (the count
printed after Protocol 13.4, for the encoded circuit): if at most eight of the `225` magic blocks
are bad, the other ones are fault-tolerant preparations of `|T⟩`, and the 16 rounds are accepted
and within their budgets, the output of the second round is a fault-tolerant preparation of
`|T⟩`. -/
theorem two_rounds_isFTPrep (R₂ : Round D O) (R₁ : Q15 → Round D O)
    (ψ : Q15 → Q15 → (∀ i, X i) → ℂ) (r : Q15 → Q15 → ℕ) (B : Finset (Q15 × Q15))
    (hB : B.card ≤ 8) (hψ : ∀ q p, (q, p) ∉ B → D.IsFTPrep magicL (ψ q p) (r q p))
    (hr : ∀ q p, (q, p) ∉ B → r q p + (R₁ q).sEC p ≤ t)
    (h₁ : ∀ q, (R₁ q).Accepted ∧ (∀ j, (R₁ q).blockFaults j ≤ t) ∧ (R₁ q).outFaults ≤ t)
    (h₁₂ : ∀ q, (R₁ q).outFaults + R₂.sEC q ≤ t)
    (h₂ : R₂.Accepted ∧ (∀ j, R₂.blockFaults j ≤ t) ∧ R₂.outFaults ≤ t) :
    D.IsFTPrep magicL (R₂.op *ᵥ blockVec fun q => (R₁ q).op *ᵥ blockVec (ψ q)) R₂.outFaults := by
  sorry

end Distill134
