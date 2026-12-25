/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Example
import FTQCLean.Quantum.BoundMagic.Octahedron
import FTQCLean.Quantum.BoundMagic.Relabel

/-!
# Bound magic exists on every odd number `n ≥ 3` of qubits

The corollary *Bound magic for every `n ≥ 3`* of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872),
in the form of a statement about all stabilizer protocols: starting from any number of copies of
the state `ρ_B` of `FTQCLean.Quantum.BoundMagic.Example`, every operator that a stabilizer
protocol produces is a nonnegative multiple of an element of `B`, and on one qubit every such
output lies in the stabilizer octahedron. Yet `ρ_B` itself is not a mixture of stabilizer states.

`BoundMagic.Reach ρ₀` is the set of (subnormalized) operators produced by stabilizer
operations in the paper's sense (Definition of stabilizer operations): any number of copies of
the input `ρ₀`, preparation of qubits in `|0⟩`, tensor products of independently produced
registers, Clifford unitaries, measurement of a register in the computational basis with a
chosen outcome (postselection), relabelling of qubits, and classical mixing (sums and
nonnegative multiples, which cover classical randomness, adaptivity and discarding, since
`Tr_κ X = ∑_s ⟨s|X|s⟩`).

## What is not proved here

* The paper's corollary is stated for distillation of *any* pure magic state; it reduces to a
  single-qubit target with Reichardt's result that a pure nonstabilizer state of `n` qubits can
  be reduced to a single-qubit nonstabilizer state (quant-ph/0411036, quant-ph/0608085). That
  reduction is not formalized; the theorem below is the single-qubit statement.
* `B_1` is proved equal to the octahedron `blochSum ρ ≤ 1` (`mem_boundSet_unit_iff`), and
  `STAB_1 ⊆ B_1` (`stabSet_subset_boundSet`); that the octahedron is contained in the convex
  hull of the Clifford orbit of `|0⟩` (`stabSet Unit`) is the standard description of
  `STAB_1` and is not formalized here.

## Main statements

* `BoundMagic.Reach.isInCone`: every operator reachable from `ρ₀ ∈ B` lies in the cone over `B`.
* `BoundMagic.bound_magic`: for every odd `n ≥ 3`, `ρ_B ∉ STAB_n`, while every single-qubit
  operator reachable from `ρ_B` is a nonnegative multiple of a state in the stabilizer
  octahedron.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

/-- The operators produced by stabilizer operations from any number of copies of `ρ₀`. -/
inductive Reach {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] (ρ₀ : Op ι₀) :
    (κ : Type) → [Fintype κ] → [DecidableEq κ] → Op κ → Prop
  | input : Reach ρ₀ ι₀ ρ₀
  | prepare (κ : Type) [Fintype κ] [DecidableEq κ] : Reach ρ₀ κ (zeroState κ)
  | tensor {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      {X : Op κ} {Y : Op μ} : Reach ρ₀ κ X → Reach ρ₀ μ Y → Reach ρ₀ (κ ⊕ μ) (tensorOp X Y)
  | clifford {κ : Type} [Fintype κ] [DecidableEq κ] {X U : Op κ} :
      IsClifford U → Reach ρ₀ κ X → Reach ρ₀ κ (U * X * Uᴴ)
  | measure {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      {X : Op (κ ⊕ μ)} (s : μ → F2) :
      Reach ρ₀ (κ ⊕ μ) X → Reach ρ₀ κ ((embed κ s)ᴴ * X * embed κ s)
  | relabel {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
      {X : Op κ} (e : κ ≃ κ') :
      Reach ρ₀ κ X → Reach ρ₀ κ' (relabelMat e * X * (relabelMat e)ᴴ)
  | add {κ : Type} [Fintype κ] [DecidableEq κ] {X Y : Op κ} :
      Reach ρ₀ κ X → Reach ρ₀ κ Y → Reach ρ₀ κ (X + Y)
  | smul {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op κ} {c : ℝ} :
      0 ≤ c → Reach ρ₀ κ X → Reach ρ₀ κ ((c : ℂ) • X)

/-- Every operator reachable by stabilizer operations from `ρ₀ ∈ B` is a nonnegative multiple
of an element of `B` (Theorem 1 of arXiv:2611.34872, all items together). -/
theorem Reach.isInCone {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op ι₀}
    (h₀ : ρ₀ ∈ boundSet ι₀) {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op κ}
    (hX : Reach ρ₀ κ X) : IsInCone (boundSet κ) X := by
  induction hX with
  | input => exact ⟨1, zero_le_one, ρ₀, h₀, by simp⟩
  | prepare κ => exact ⟨1, zero_le_one, _, subset_boundSet zeroState_mem_pptOutputs, by simp⟩
  | tensor _ _ ihX ihY =>
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := ihX
    obtain ⟨d, hd, σ, hσ, rfl⟩ := ihY
    refine ⟨c * d, mul_nonneg hc hd, tensorOp ρ σ, tensorOp_mem_boundSet hρ hσ, ?_⟩
    rw [tensorOp_smul_left, tensorOp_smul_right, smul_smul]; push_cast; ring_nf
  | clifford hU _ ih =>
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := ih
    exact ⟨c, hc, _, conj_mem_boundSet hU hρ, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  | measure s _ ih =>
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := ih
    obtain ⟨d, hd, σ, hσ, he⟩ := isInCone_measure hρ s
    refine ⟨c * d, mul_nonneg hc hd, σ, hσ, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, he, smul_smul]; push_cast; rfl
  | relabel e _ ih =>
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := ih
    exact ⟨c, hc, _, relabel_mem_boundSet e hρ, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  | add _ _ ihX ihY => exact ihX.add convex_boundSet ihY
  | smul hc _ ih => exact ih.smul hc

/-- **Bound magic exists** (arXiv:2611.34872, Corollary *Bound magic for every `n ≥ 3`*, for
odd `n` and a single-qubit target): on `n ≥ 3` qubits with `n` odd, the state `ρ_B` is not a
mixture of stabilizer states, but every single-qubit operator that stabilizer operations
produce from any number of copies of `ρ_B`, with postselection on any measurement outcomes, is a
nonnegative multiple of a state in the stabilizer octahedron. -/
theorem bound_magic {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 3 ≤ Fintype.card ι)
    (hodd : Odd (Fintype.card ι)) :
    rhoB ι ∉ stabSet ι ∧
      ∀ X : Op Unit, Reach (rhoB ι) Unit X →
        ∃ c : ℝ, 0 ≤ c ∧ ∃ ρ : Op Unit, blochSum ρ ≤ 1 ∧ X = (c : ℂ) • ρ := by
  refine ⟨rhoB_not_mem_stabSet hn hodd, fun X hX => ?_⟩
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := hX.isInCone (rhoB_mem_boundSet (by omega))
  exact ⟨c, hc, ρ, blochSum_le_one_of_mem_boundSet hρ, rfl⟩

end BoundMagic
