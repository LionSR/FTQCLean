/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.DistTree
import FTQCLean.FT.GeneralCode.MultiBlock

/-!
# Distillation protocols and their iteration

Gottesman, Section 13.5: a magic-state distillation protocol takes several noisy copies of a magic
state, measures the syndrome of a code on them, rejects unless the syndrome is trivial, and decodes
one magic state. The protocols of the section differ in the magic state, the number of inputs and
the number of bad inputs that are always detected. This file states what they have in common, and
derives from it what iterated rounds tolerate.

## Main definitions

* `Distillation.perfectOff m E`: the states of several registers that are the state `m` on every
  register outside `E`, with arbitrary states on `E`, also entangled ones.
* `Distillation.Protocol J L B`: a protocol with inputs `J`, a magic state on the basis `L`, and the
  Kraus operators of its accepted branches `B`. It has a number `tol` of bad inputs that never spoil
  an accepted output, and the probability `accept` that perfect inputs are accepted.
* `Distillation.Protocol.out`: the output of iterated rounds, along a distillation tree
  (`DistillSteps.DistTree`).

## Main statements

* `Distillation.exists_mulVec_eq_smul`: it is enough to check product states.
* `Distillation.Protocol.exists_out_eq_smul`: after `n` rounds with fewer than `(tol + 1) ^ n` bad
  raw states, an accepted output is the magic state.

The protocols of the book are in `FTQCLean.FT.GeneralCode.DistillProtocolInstances`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5.
-/

open Finset Matrix QCode DistillSteps

namespace Distillation

/-! ### Registers that hold a magic state except on a set -/

section PerfectOff

variable {J L : Type*} [Fintype J]

/-- **The states that are perfect off `E`**: the combinations of products of states of the registers
`J` in which every register outside `E` is in a multiple of the state `m`. The states on `E` are
arbitrary, also entangled with each other. -/
def perfectOff (m : L → ℂ) (E : Finset J) : Submodule ℂ ((J → L) → ℂ) :=
  Submodule.span ℂ {v | ∃ χ : J → L → ℂ, (∀ j, j ∉ E → ∃ c : ℂ, χ j = c • m) ∧ v = blockVec χ}

/-- A product state with a multiple of `m` on every register outside `E` is perfect off `E`. -/
theorem blockVec_mem_perfectOff {m : L → ℂ} {E : Finset J} {χ : J → L → ℂ}
    (hχ : ∀ j, j ∉ E → ∃ c : ℂ, χ j = c • m) : blockVec χ ∈ perfectOff m E :=
  Submodule.subset_span ⟨χ, hχ, rfl⟩

/-- **It is enough to check product states**: if an operator takes every product state that is
perfect off `E` to a multiple of `m'`, it takes every state that is perfect off `E` to a multiple of
`m'`. -/
theorem exists_mulVec_eq_smul {L' : Type*} [DecidableEq J] [Fintype L]
    {K : Matrix L' (J → L) ℂ} {m : L → ℂ} {m' : L' → ℂ} {E : Finset J}
    (h : ∀ χ : J → L → ℂ, (∀ j, j ∉ E → ∃ c : ℂ, χ j = c • m) → ∃ c : ℂ, K *ᵥ blockVec χ = c • m')
    {φ : (J → L) → ℂ} (hφ : φ ∈ perfectOff m E) : ∃ c : ℂ, K *ᵥ φ = c • m' := by
  have hle : perfectOff m E ≤ (Submodule.span ℂ {m'}).comap (Matrix.mulVecLin K) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨χ, hχ, rfl⟩
    obtain ⟨c, hc⟩ := h χ hχ
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hφ)
  exact ⟨c, hc.symm⟩

end PerfectOff

/-! ### Distillation protocols -/

/-- **A distillation protocol** (Gottesman, Section 13.5), as an operation on the logical qubits: it
takes the registers `J`, each with the basis `L`, and outputs one register. The inputs are noisy
copies of the state `magic`, and `B` are the branches in which the output is accepted. -/
structure Protocol (J L B : Type) [Fintype J] [DecidableEq J] [Fintype L]
    [Fintype B] where
  /-- The magic state. -/
  magic : L → ℂ
  /-- It has norm one. -/
  norm_magic : star magic ⬝ᵥ magic = 1
  /-- The Kraus operators of the accepted branches. -/
  kraus : B → Matrix L (J → L) ℂ
  /-- The number of bad inputs that the protocol tolerates. -/
  tol : ℕ
  /-- **With at most `tol` bad inputs, an accepted output is the magic state**, whatever the bad
  inputs are. -/
  sound : ∀ (b : B) {E : Finset J}, E.card ≤ tol → ∀ φ ∈ perfectOff magic E,
    ∃ c : ℂ, kraus b *ᵥ φ = c • magic
  /-- The probability that perfect inputs are accepted. -/
  accept : ℝ
  /-- Perfect inputs are accepted with positive probability. -/
  accept_pos : 0 < accept
  sum_accept : ∑ b, star (kraus b *ᵥ blockVec fun _ => magic) ⬝ᵥ
    (kraus b *ᵥ blockVec fun _ => magic) = (accept : ℂ)

namespace Protocol

variable {J L B : Type} [Fintype J] [DecidableEq J] [Fintype L] [Fintype B] (P : Protocol J L B)

/-- **The output of iterated rounds** (Protocol 13.4, step 8): every leaf is a raw state, and every
round acts on the outputs of the rounds before it, in an accepted branch. -/
noncomputable def out : DistTree J (L → ℂ) B → L → ℂ :=
  DistTree.fold id fun b ψ => P.kraus b *ᵥ blockVec ψ

/-- The bad raw states of iterated rounds, those that are not a multiple of the magic state. The
operations of the rounds have no faults. -/
def budget : DistTree.Budget J (L → ℂ) B where
  e := P.tol
  t := 0
  goodLeaf ψ := ∃ c : ℂ, ψ = c • P.magic
  leafOut _ := 0
  roundOut _ := 0
  ec _ _ := 0
  ok _ := True

theorem inBudget_budget
    (T : DistTree J (L → ℂ) B) : P.budget.InBudget T := by
  induction T with
  | leaf ψ => trivial
  | node b child ih => exact ⟨trivial, fun j => by cases child j <;> exact le_rfl, ih⟩

/-- **What `n` rounds of a distillation protocol tolerate** (Gottesman, Section 13.5.1, after
Protocol 13.4): if a round tolerates `e` bad inputs and fewer than `(e + 1) ^ n` of the raw states
are bad, an accepted output of `n` rounds is the magic state. The bad raw states are arbitrary. -/
theorem exists_out_eq_smul {n : ℕ} {T : DistTree J (L → ℂ) B} (hn : T.Uniform n)
    (hT : P.budget.badLeaves T < (P.tol + 1) ^ n) : ∃ c : ℂ, P.out T = c • P.magic :=
  (DistTree.Budget.good_of_badLeaves_lt n T hn (P.inBudget_budget T) hT).fold
    (P := fun ψ _ => ∃ c : ℂ, ψ = c • P.magic) (fun _ h => h)
    fun b _ _ _ hE hψ _ _ => P.sound b hE _ (blockVec_mem_perfectOff hψ)

end Protocol

end Distillation
