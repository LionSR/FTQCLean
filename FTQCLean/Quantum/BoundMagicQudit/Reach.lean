/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Register
import FTQCLean.Quantum.BoundMagicQudit.Relabel

/-!
# Stabilizer operations keep the qudit cone over `B`

The qudit version of the `Reach` part of `FTQCLean.Quantum.BoundMagic.Main`: arXiv:2611.41046,
Lemma 2 (closure of `B_n` under stabilizer operations), whose qubit original is Theorem 1 of
arXiv:2611.34872.

`BoundMagicQudit.Reach ρ₀` is the set of (subnormalized) operators produced by stabilizer
operations: any number of copies of the input `ρ₀`, preparation of qudits in `|0⟩`, tensor
products of independently produced registers, Clifford unitaries, measurement of a register in
the computational basis with a chosen outcome (postselection), relabelling of qudits, and
classical mixing (sums and nonnegative multiples, which cover classical randomness, adaptivity
and discarding, since `Tr_κ X = ∑_s ⟨s|X|s⟩`).

## Main statements

* `BoundMagicQudit.Reach.isInCone`: every operator reachable from `ρ₀ ∈ B` lies in the cone
  over `B`.

## Not proved here

That the pure states of `B_n` are excluded as distillation targets; that is a separate step.
-/

open Matrix
open scoped ComplexOrder
open BoundMagic

namespace BoundMagicQudit

variable {d : ℕ} [NeZero d]

/-- The operators produced by stabilizer operations from any number of copies of `ρ₀`. -/
inductive Reach {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] (ρ₀ : Op d ι₀) :
    (κ : Type) → [Fintype κ] → [DecidableEq κ] → Op d κ → Prop
  | input : Reach ρ₀ ι₀ ρ₀
  | prepare (κ : Type) [Fintype κ] [DecidableEq κ] : Reach ρ₀ κ (zeroState d κ)
  | tensor {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      {X : Op d κ} {Y : Op d μ} :
      Reach ρ₀ κ X → Reach ρ₀ μ Y → Reach ρ₀ (κ ⊕ μ) (tensorOp X Y)
  | clifford {κ : Type} [Fintype κ] [DecidableEq κ] {X U : Op d κ} :
      IsClifford U → Reach ρ₀ κ X → Reach ρ₀ κ (U * X * Uᴴ)
  | measure {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      {X : Op d (κ ⊕ μ)} (s : μ → ZMod d) :
      Reach ρ₀ (κ ⊕ μ) X → Reach ρ₀ κ ((embed κ s)ᴴ * X * embed κ s)
  | relabel {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
      {X : Op d κ} (e : κ ≃ κ') :
      Reach ρ₀ κ X → Reach ρ₀ κ' (relabelMat d e * X * (relabelMat d e)ᴴ)
  | add {κ : Type} [Fintype κ] [DecidableEq κ] {X Y : Op d κ} :
      Reach ρ₀ κ X → Reach ρ₀ κ Y → Reach ρ₀ κ (X + Y)
  | smul {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op d κ} {c : ℝ} :
      0 ≤ c → Reach ρ₀ κ X → Reach ρ₀ κ ((c : ℂ) • X)

/-- **Stabilizer operations keep the cone over `B`** (arXiv:2611.41046, Lemma 2; the qubit
original is arXiv:2611.34872, Theorem 1): every operator reachable by stabilizer operations
from `ρ₀ ∈ B` is a nonnegative multiple of an element of `B`. -/
theorem Reach.isInCone {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀}
    (h₀ : ρ₀ ∈ boundSet d ι₀) {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op d κ}
    (hX : Reach ρ₀ κ X) : IsInCone (boundSet d κ) X := by
  induction hX with
  | input => exact ⟨1, zero_le_one, ρ₀, h₀, by simp⟩
  | prepare κ => exact ⟨1, zero_le_one, _, subset_boundSet zeroState_mem_pptOutputs, by simp⟩
  | tensor _ _ ihX ihY =>
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := ihX
    obtain ⟨c', hc', σ, hσ, rfl⟩ := ihY
    refine ⟨c * c', mul_nonneg hc hc', tensorOp ρ σ, tensorOp_mem_boundSet hρ hσ, ?_⟩
    rw [tensorOp_smul_left, tensorOp_smul_right, smul_smul]; push_cast; ring_nf
  | clifford hU _ ih =>
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := ih
    exact ⟨c, hc, _, conj_mem_boundSet hU hρ, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  | measure s _ ih =>
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := ih
    obtain ⟨c', hc', σ, hσ, he⟩ := isInCone_measure hρ s
    refine ⟨c * c', mul_nonneg hc hc', σ, hσ, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, he, smul_smul]; push_cast; rfl
  | relabel e _ ih =>
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := ih
    exact ⟨c, hc, _, relabel_mem_boundSet e hρ, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  | add _ _ ihX ihY => exact ihX.add convex_boundSet ihY
  | smul hc _ ih => exact ih.smul hc

end BoundMagicQudit
