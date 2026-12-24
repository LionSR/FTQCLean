/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

/-!
# Distillation trees

Gottesman, Protocol 13.4, step 8 (p. 240): the outputs of one round of a distillation protocol are
the inputs of the next. A *distillation tree* has the data of a noisy magic state at every leaf and
a round of the protocol at every node, applied to the outputs of the subtrees `J` (15 for the
protocols with the 15-qubit code, 5 for Protocol 13.5). The tree does not depend on the code, on the
form of a round or on the data of a leaf, which are parameters; every development with iterated
rounds uses this type.

## Main definitions

* `DistillSteps.DistTree J Λ ν`: the trees with leaves in `Λ` and rounds in `ν` on `J` inputs.
* `DistTree.map`, `DistTree.fold`, `DistTree.root`: other data at the leaves and the nodes, a value
  computed from the leaves to the root, and a value read off at the root.
* `DistTree.Uniform`, `DistTree.All`: the same number of rounds on every path; a property of all
  rounds.
* `DistTree.Budget`: the number `e` of bad inputs that a round tolerates and the faults of leaves
  and rounds, with `Budget.Good`, `Budget.InBudget` and `Budget.badLeaves`.

## Main statements

* `DistTree.Budget.good_of_badLeaves_lt`: a tree of `n` rounds within its budgets with fewer than
  `(e + 1) ^ n` bad leaves is good: at every node at most `e` subtrees are not.
* `DistTree.Budget.Good.fold`: a property that a round passes from all but `e` of its inputs to its
  output holds for the output of a good tree.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Protocol 13.4, Section 13.5.
-/

open Finset

namespace DistillSteps

/-- **A distillation tree** (Protocol 13.4, step 8): a leaf carries the data `Λ` of a noisy magic
state (step 1); a node is a round `ν` of the protocol applied to the outputs of the subtrees `J`. -/
inductive DistTree (J Λ ν : Type) : Type
  | leaf (a : Λ) : DistTree J Λ ν
  | node (b : ν) (child : J → DistTree J Λ ν) : DistTree J Λ ν

namespace DistTree

variable {J Λ Λ' ν ν' : Type} {V : Type*}

/-- The tree with other data at the leaves and at the nodes. -/
def map (f : Λ → Λ') (g : ν → ν') : DistTree J Λ ν → DistTree J Λ' ν'
  | .leaf a => .leaf (f a)
  | .node b child => .node (g b) fun j => (child j).map f g

/-- **The output of a distillation tree**: the value computed from the values `f a` of the leaves
and the action `g b` of the rounds on the outputs of their subtrees. -/
def fold (f : Λ → V) (g : ν → (J → V) → V) : DistTree J Λ ν → V
  | .leaf a => f a
  | .node b child => g b fun j => (child j).fold f g

/-- A value read off at the root: at the last round, or at the leaf of a tree with no round. -/
def root (f : Λ → V) (g : ν → V) : DistTree J Λ ν → V
  | .leaf a => f a
  | .node b _ => g b

/-- A tree of exactly `n` rounds on every path. -/
def Uniform : ℕ → DistTree J Λ ν → Prop
  | 0, .leaf _ => True
  | n + 1, .node _ child => ∀ j, (child j).Uniform n
  | _, _ => False

/-- All rounds of the tree have the property `p`. -/
def All (p : ν → Prop) : DistTree J Λ ν → Prop
  | .leaf _ => True
  | .node b child => p b ∧ ∀ j, (child j).All p

/-- The output of a tree with other data. -/
theorem fold_map (f : Λ → Λ') (g : ν → ν') (f' : Λ' → V) (g' : ν' → (J → V) → V)
    (T : DistTree J Λ ν) : (T.map f g).fold f' g' = T.fold (f' ∘ f) (g' ∘ g) := by
  induction T with
  | leaf a => rfl
  | node b child ih => exact congrArg (g' (g b)) (funext ih)

/-- The number of rounds on the paths does not depend on the data. -/
theorem uniform_map_iff (f : Λ → Λ') (g : ν → ν') (T : DistTree J Λ ν) :
    ∀ {n : ℕ}, (T.map f g).Uniform n ↔ T.Uniform n := by
  induction T with
  | leaf a => rintro (_ | n) <;> exact Iff.rfl
  | node b child ih => rintro (_ | n); exacts [Iff.rfl, forall_congr' fun j => ih j]

/-! ### The faults of a tree -/

/-- **The faults of the leaves and of the rounds**, which decide how many bad magic states a tree
tolerates: the number `e` of bad inputs of a round, the good leaves, the weight of the error of the
output of a leaf and of a round, the faults of the error correction of round `b` on its input `j`,
the rounds within their own budgets, and the weight `t` of the errors allowed on a block. -/
structure Budget (J Λ ν : Type) where
  /-- The number of bad inputs that a round tolerates. -/
  e : ℕ
  /-- The number of errors that a block may carry. -/
  t : ℕ
  /-- The good leaves. -/
  goodLeaf : Λ → Prop
  /-- The weight of the error of a leaf. -/
  leafOut : Λ → ℕ
  /-- The weight of the error of the output of a round. -/
  roundOut : ν → ℕ
  /-- The faults of the error correction of the inputs of a round. -/
  ec : ν → J → ℕ
  /-- The rounds within their budgets. -/
  ok : ν → Prop

namespace Budget

variable (B : Budget J Λ ν)

/-- The claimed weight of the error of the output of a tree. -/
def out (T : DistTree J Λ ν) : ℕ := T.root B.leafOut B.roundOut

/-- **A good distillation tree**: a leaf that is good, or a round within its budgets with at most
`e` subtrees that are not good or whose errors exceed `t` together with the faults of the error
correction. -/
def Good : DistTree J Λ ν → Prop
  | .leaf a => B.goodLeaf a
  | .node b child => ∃ E : Finset J, E.card ≤ B.e ∧
      (∀ j, j ∉ E → Good (child j) ∧ B.out (child j) + B.ec b j ≤ B.t) ∧ B.ok b

/-- A tree whose rounds are all within their budgets, whatever its leaves are. -/
def InBudget : DistTree J Λ ν → Prop
  | .leaf _ => True
  | .node b child => B.ok b ∧ (∀ j, B.out (child j) + B.ec b j ≤ B.t) ∧ ∀ j, InBudget (child j)

variable [Fintype J]

open Classical in
/-- The number of leaves that are not good. -/
noncomputable def badLeaves (T : DistTree J Λ ν) : ℕ :=
  T.fold (fun a => if B.goodLeaf a then 0 else 1) fun _ n => ∑ j, n j

variable {B}

/-- **Counting bad magic states**: a tree of `n` rounds within its budgets with fewer than
`(e + 1) ^ n` bad leaves is good, because at most `e` children of a node can have `(e + 1) ^ n` bad
leaves each. -/
theorem good_of_badLeaves_lt :
    ∀ (n : ℕ) (T : DistTree J Λ ν), T.Uniform n → B.InBudget T → B.badLeaves T < (B.e + 1) ^ n →
      B.Good T := by
  intro n
  induction n with
  | zero =>
    intro T hU _ hbad
    cases T with
    | leaf a =>
      by_contra h
      have h' : ¬ B.goodLeaf a := h
      simp [badLeaves, fold, h'] at hbad
    | node b child => exact hU.elim
  | succ n ih =>
    intro T hU hB hbad
    cases T with
    | leaf a => exact hU.elim
    | node b child =>
      obtain ⟨hok, hch, hin⟩ := hB
      let E : Finset J := univ.filter fun j => (B.e + 1) ^ n ≤ B.badLeaves (child j)
      have hsum : E.card * (B.e + 1) ^ n ≤ ∑ j, B.badLeaves (child j) := by
        calc E.card * (B.e + 1) ^ n = ∑ j ∈ E, (B.e + 1) ^ n := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ j ∈ E, B.badLeaves (child j) := sum_le_sum fun j hj => (mem_filter.mp hj).2
          _ ≤ ∑ j, B.badLeaves (child j) := sum_le_sum_of_subset (subset_univ _)
      have hlt : ∑ j, B.badLeaves (child j) < (B.e + 1) * (B.e + 1) ^ n := by
        rw [← pow_succ']; exact hbad
      refine ⟨E, ?_, fun j hj => ⟨ih _ (hU j) (hin j) ?_, hch j⟩, hok⟩
      · by_contra h
        have : (B.e + 1) * (B.e + 1) ^ n ≤ E.card * (B.e + 1) ^ n :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · simpa [E] using hj

omit [Fintype J] in
/-- **The output of a good tree** (Protocol 13.4, step 8, any number of rounds): let the good
leaves have the property `P` with their weight, and let a round within its budgets pass `P` to its
output when all its inputs but `e` have it, with errors of weight at most `t` together with the
faults of the error correction. Then the output of a good tree has the property `P` with its
claimed weight. The subtrees that are not good are arbitrary. -/
theorem Good.fold {P : V → ℕ → Prop} {f : Λ → V} {g : ν → (J → V) → V}
    (hf : ∀ a, B.goodLeaf a → P (f a) (B.leafOut a))
    (hg : ∀ b (ψ : J → V) (r : J → ℕ) (E : Finset J), E.card ≤ B.e →
      (∀ j, j ∉ E → P (ψ j) (r j)) → (∀ j, j ∉ E → r j + B.ec b j ≤ B.t) → B.ok b →
        P (g b ψ) (B.roundOut b))
    {T : DistTree J Λ ν} (hT : B.Good T) : P (T.fold f g) (B.out T) := by
  induction T with
  | leaf a => exact hf a hT
  | node b child ih =>
    obtain ⟨E, hE, hch, hok⟩ := hT
    exact hg b _ _ E hE (fun j hj => ih j (hch j hj).1) (fun j hj => (hch j hj).2) hok

end Budget

end DistTree

end DistillSteps
