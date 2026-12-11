/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Distill134.Round

/-!
# Protocol 13.4, step 8: iterated rounds and the count of bad magic states

Gottesman, Protocol 13.4, step 8, and the paragraph on iteration after the protocol (p. 240): the
outputs of one round are the inputs of the next, and two rounds detect up to eight erroneous magic
states in the pool of `15²`. This file states the iteration for every code with fault-tolerant
Clifford gadgets and every `t`, as a statement about the encoded circuit with faults.

A distillation tree has noisy magic blocks at its leaves and a round of
`FTQCLean.FT.Distill134.Round` at every node. Every round applies its error correction to its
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

/-- **Counting bad magic states**: a tree of `n` rounds within its budgets with fewer than `3 ^ n`
bad leaves is good, because at most two children of a node can have `3 ^ n` bad leaves each. -/
theorem Tree.good_of_badLeaves_lt :
    ∀ (n : ℕ) (T : Tree D O), T.Uniform n → T.InBudget → T.badLeaves < 3 ^ n → T.Good := by
  intro n
  induction n with
  | zero =>
    intro T hU _ hbad
    cases T with
    | leaf ψ r =>
      classical
      simp only [Tree.badLeaves, pow_zero] at hbad
      split_ifs at hbad with h
      · exact h
      · omega
    | node R child => exact hU.elim
  | succ n ih =>
    intro T hU hB hbad
    cases T with
    | leaf ψ r => exact hU.elim
    | node R child =>
      classical
      obtain ⟨hacc, hblk, hout, hch, hin⟩ := hB
      let E : Finset Q15 := univ.filter fun j => 3 ^ n ≤ (child j).badLeaves
      have hsum : E.card * 3 ^ n ≤ ∑ j, (child j).badLeaves := by
        calc E.card * 3 ^ n = ∑ j ∈ E, 3 ^ n := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ j ∈ E, (child j).badLeaves := sum_le_sum fun j hj => (mem_filter.mp hj).2
          _ ≤ ∑ j, (child j).badLeaves := sum_le_sum_of_subset (subset_univ _)
      have hlt : ∑ j, (child j).badLeaves < 3 * 3 ^ n := by
        rw [← pow_succ']; exact hbad
      refine ⟨E, ?_, fun j hj => ⟨ih _ (hU j) (hin j) ?_, hch j⟩, hacc, hblk, hout⟩
      · by_contra h
        have : 3 * 3 ^ n ≤ E.card * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
        omega
      · simpa [E] using hj

/-- **`n` rounds of Protocol 13.4 tolerate `3 ^ n - 1` bad magic states**: the output is a
fault-tolerant preparation of `|T⟩` when all rounds are within their budgets. -/
theorem Tree.isFTPrep_of_badLeaves_lt {n : ℕ} (T : Tree D O) (hn : T.Uniform n)
    (hT : T.InBudget) (hbad : T.badLeaves < 3 ^ n) : D.IsFTPrep magicL T.state T.outFaults :=
  T.isFTPrep (Tree.good_of_badLeaves_lt n T hn hT hbad)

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
