/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.Round
import FTQCLean.FT.Gadget.StabilizerCode.DistTree

/-!
# Protocol 13.4, step 8: iterated rounds and the count of bad magic states

Gottesman, Protocol 13.4, step 8, and the paragraph on iteration after the protocol (p. 240): the
outputs of one round are the inputs of the next, and two rounds detect up to eight erroneous magic
states in the pool of `15²`. This file states the iteration for every code with fault-tolerant
Clifford gadgets and every `t`, as a statement about the encoded circuit with faults.

A distillation tree (`DistillSteps.DistTree`) has noisy magic blocks at its leaves and a round of
`FTQCLean.FT.Magic.Distillation.Round` at every node. Every round applies its error correction to
its inputs, also from the second round on.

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

variable (D : QCode.IdealDecoder C t L1) (O : Type)

/-- **The distillation trees of a code** (step 8): a leaf is a noisy magic block (step 1) with a
claimed weight of its error; a node is a round of Protocol 13.4 applied to the outputs of 15
subtrees. -/
abbrev Tree : Type := DistTree Q15 (((∀ i, X i) → ℂ) × ℕ) (Round D O)

/-- The faults of the leaves and rounds of the trees of a code: a good leaf is a fault-tolerant
preparation of `|T⟩`; a round is within its budgets when it is accepted, at most `t` faults reach
every block and steps 6–7 have at most `t` faults. -/
def treeBudget : DistTree.Budget Q15 (((∀ i, X i) → ℂ) × ℕ) (Round D O) where
  e := 2
  t := t
  goodLeaf a := D.IsFTPrep magicL a.1 a.2
  leafOut := Prod.snd
  roundOut := Round.outFaults
  ec := Round.sEC
  ok R := R.Accepted ∧ (∀ j, R.blockFaults j ≤ t) ∧ R.outFaults ≤ t

variable {D O}

/-- The (unnormalized) output state of a distillation tree. -/
noncomputable def Tree.state (T : Tree D O) : (∀ i, X i) → ℂ :=
  T.fold Prod.fst fun R ψ => R.op *ᵥ blockVec ψ

/-- The claimed weight of the error of the output of a distillation tree. -/
def Tree.outFaults (T : Tree D O) : ℕ := T.root Prod.snd Round.outFaults

/-- **A good distillation tree**: a good leaf is a fault-tolerant preparation of `|T⟩`; a good
node is an accepted round within its budgets with at most two children that are not good. -/
def Tree.Good (T : Tree D O) : Prop := (treeBudget D O).Good T

/-- **Step 8 of Protocol 13.4, any number of rounds, any code, any `t`**: the output of a good
distillation tree is a fault-tolerant preparation of `|T⟩`, with an error of weight at most the
faults of steps 6–7 of its last round. The subtrees that are not good are arbitrary. -/
theorem Tree.isFTPrep (T : Tree D O) (hT : T.Good) : D.IsFTPrep magicL T.state T.outFaults :=
  DistTree.Budget.Good.fold (P := D.IsFTPrep magicL) (fun _ h => h)
    (fun R _ _ _ hE hψ hr hok => R.isFTPrep_blockVec hE hψ hr hok.1 hok.2.1 hok.2.2) hT

/-- A tree whose rounds are all accepted and within their budgets, whatever its leaves are. -/
def Tree.InBudget (T : Tree D O) : Prop := (treeBudget D O).InBudget T

/-- The number of bad leaves: the magic blocks of step 1 that are not fault-tolerant preparations
of `|T⟩` with their claimed weight. -/
noncomputable def Tree.badLeaves (T : Tree D O) : ℕ := (treeBudget D O).badLeaves T

/-- **Counting bad magic states**: a tree of `n` rounds within its budgets with fewer than `3 ^ n`
bad leaves is good, because at most two children of a node can have `3 ^ n` bad leaves each. -/
theorem Tree.good_of_badLeaves_lt (n : ℕ) (T : Tree D O) (hn : T.Uniform n) (hT : T.InBudget)
    (hbad : T.badLeaves < 3 ^ n) : T.Good :=
  DistTree.Budget.good_of_badLeaves_lt n T hn hT hbad

/-- **`n` rounds of Protocol 13.4 tolerate `3 ^ n - 1` bad magic states**: the output is a
fault-tolerant preparation of `|T⟩` when all rounds are within their budgets. -/
theorem Tree.isFTPrep_of_badLeaves_lt {n : ℕ} (T : Tree D O) (hn : T.Uniform n)
    (hT : T.InBudget) (hbad : T.badLeaves < 3 ^ n) : D.IsFTPrep magicL T.state T.outFaults :=
  T.isFTPrep (T.good_of_badLeaves_lt n hn hT hbad)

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
  classical
  let F : Q15 → Finset (Q15 × Q15) := fun q => B.filter fun x => x.1 = q
  let E₂ : Finset Q15 := univ.filter fun q => 3 ≤ (F q).card
  have hE₂ : E₂.card ≤ 2 := by
    have hsum : E₂.card * 3 ≤ B.card := by
      calc E₂.card * 3 = ∑ q ∈ E₂, 3 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ q ∈ E₂, (F q).card := sum_le_sum fun q hq => (mem_filter.mp hq).2
        _ ≤ ∑ q, (F q).card := sum_le_sum_of_subset (subset_univ _)
        _ = B.card := (card_eq_sum_card_fiberwise fun x _ => mem_univ x.1).symm
    omega
  refine R₂.isFTPrep_blockVec hE₂ (r := fun q => (R₁ q).outFaults) (fun q hq => ?_)
    (fun q _ => h₁₂ q) h₂.1 h₂.2.1 h₂.2.2
  have hq' : (F q).card < 3 := by simpa [E₂] using hq
  have hE₁ : ((F q).image Prod.snd).card ≤ 2 := by
    have := card_image_le (s := F q) (f := Prod.snd)
    omega
  have hnot : ∀ p, p ∉ (F q).image Prod.snd → (q, p) ∉ B := fun p hp hB =>
    hp (mem_image.mpr ⟨(q, p), mem_filter.mpr ⟨hB, rfl⟩, rfl⟩)
  exact (R₁ q).isFTPrep_blockVec hE₁ (fun p hp => hψ q p (hnot p hp))
    (fun p hp => hr q p (hnot p hp)) (h₁ q).1 (h₁ q).2.1 (h₁ q).2.2

end Distill134
