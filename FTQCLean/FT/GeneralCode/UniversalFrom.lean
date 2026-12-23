/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.Protocol
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Universal sets of gates on several blocks, and protocols with such sets

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.5 (§10.1.5),
Theorem 6.9 (§6.5) and §13.2.3. The book calls the Clifford gates on `n` qubits together with one
other gate universal, with the Toffoli gate as an example: the products of the gates are dense in
`SU(2ⁿ)`. For a gate on `r` qubits this needs `n ≥ r`, since the gate cannot be applied to fewer
qubits. A set of gates on blocks of logical qubits is therefore universal in this sense when it
is dense on every number `N ≥ N₀` of blocks, for some `N₀`. The predicate `QCode.IsUniversal` is the
case `N₀ = 0`.

A unitary on `N < N₀` blocks is not lost: with idle blocks added to it, up to `N₀` or more blocks in
all, it is approximated by products of the gates (`QCode.IsUniversalFrom.exists_idle_blocks`), as
in the book, where a gadget may add ancilla blocks (Definition 10.4).

## Main definitions

* `QCode.IsUniversalFrom`: a set of gates that is universal on every number `N ≥ N₀` of blocks.
* `QCode.FTGadgets`: the gadgets of a fault-tolerant protocol, without a condition on the set of
  gates.
* `QCode.FTUniversalProtocol`: a fault-tolerant protocol in the sense of Definition 10.5, with a set
  of gates that is universal on every sufficiently large number of blocks.
* `QCode.FTProtocol.toFTUniversalProtocol`: a protocol whose gates are universal on every number of
  blocks is one.

## Main statements

* `QCode.isUniversalFrom_zero`: `QCode.IsUniversal` is universality from `0` blocks on.
* `QCode.IsUniversalFrom.exists_idle_blocks`: with idle blocks, every unitary on any number of
  blocks is approximated.
-/

open Matrix

namespace QCode

section Universality

variable {L : Type} [DecidableEq L] [Fintype L]

open scoped Matrix.Norms.L2Operator in
/-- **A set of logical gates that is universal on `N₀` or more blocks** (Definition 10.5, Theorem
6.9): single-block logical gates `U₁ g` and gates `U g` on `arity g` blocks such that, for every
number `N ≥ N₀` of logical blocks, every unitary of determinant one on the `N` blocks is
approximated to any accuracy by products of the gates applied to blocks. -/
def IsUniversalFrom (N₀ : ℕ) {G₁ G : Type*} (U₁ : G₁ → Matrix L L ℂ) (arity : G → ℕ)
    (U : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ (W : Matrix.specialUnitaryGroup (Fin N → L) ℂ) (ε : ℝ), 0 < ε →
    ∃ V ∈ Submonoid.closure
        ({M | ∃ (c : Fin N) (g : G₁), M = applyOnBlock c (U₁ g)} ∪
          {M | ∃ (g : G) (f : Fin (arity g) ↪ Fin N), M = applyOnBlocks f (U g)}),
      ‖V - W.val‖ < ε

variable {G₁ G : Type*} {U₁ : G₁ → Matrix L L ℂ} {arity : G → ℕ}
  {U : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ}

/-- A set of gates is universal on every number of blocks if and only if it is universal from `0`
blocks on. -/
theorem isUniversalFrom_zero : IsUniversalFrom 0 U₁ arity U ↔ IsUniversal U₁ arity U :=
  ⟨fun h N => h N (Nat.zero_le N), fun h N _ => h N⟩

/-- Universality on `N₀` or more blocks implies universality on `N₁ ≥ N₀` or more blocks. -/
theorem IsUniversalFrom.mono {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) (h : IsUniversalFrom N₀ U₁ arity U) :
    IsUniversalFrom N₁ U₁ arity U := fun N hN' => h N (hN.trans hN')

/-- A universal set of gates is universal on `N₀` or more blocks, for every `N₀`. -/
theorem IsUniversal.isUniversalFrom (h : IsUniversal U₁ arity U) (N₀ : ℕ) :
    IsUniversalFrom N₀ U₁ arity U := (isUniversalFrom_zero.2 h).mono (Nat.zero_le _)

/-! ### Idle blocks -/

omit [Fintype L] in
open scoped Kronecker in
/-- A logical operator on the first `N` of `N + M` blocks is its Kronecker product with the identity
on the other blocks. -/
theorem applyOnBlocks_castAdd {N : ℕ} (M : ℕ) (W : Matrix (Fin N → L) (Fin N → L) ℂ) :
    applyOnBlocks (Fin.castAddEmb M) W =
      Matrix.reindex (Fin.appendEquiv N M) (Fin.appendEquiv N M)
        (W ⊗ₖ (1 : Matrix (Fin M → L) (Fin M → L) ℂ)) := by
  ext σ τ
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    applyOnBlocks, Matrix.of_apply]
  refine congrArg₂ (· * ·) rfl (if_congr ⟨fun h => funext fun i => ?_, fun h c hc => ?_⟩ rfl rfl)
  · refine h _ ?_
    rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp at this
    omega
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ : (∃ i, Fin.castAdd M i = c) ∨ ∃ i, Fin.natAdd N i = c := by
      induction c using Fin.addCases with
      | left i => exact Or.inl ⟨i, rfl⟩
      | right i => exact Or.inr ⟨i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hc
    · exact congrFun h i

/-- A unitary of determinant one with idle blocks added to it is a unitary of determinant one. -/
theorem applyOnBlocks_castAdd_mem_specialUnitaryGroup {N : ℕ} (M : ℕ)
    {W : Matrix (Fin N → L) (Fin N → L) ℂ} (hW : W ∈ Matrix.specialUnitaryGroup (Fin N → L) ℂ) :
    applyOnBlocks (Fin.castAddEmb M) W ∈ Matrix.specialUnitaryGroup (Fin (N + M) → L) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hW ⊢
  rw [applyOnBlocks_castAdd]
  refine ⟨?_, ?_⟩
  · have h1 := Matrix.mem_unitaryGroup_iff.1 hW.1
    rw [Matrix.star_eq_conjTranspose] at h1
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.reindex_apply,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, h1, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.det_reindex_self, Matrix.det_kronecker, hW.2, Matrix.det_one, one_pow, one_pow,
      one_mul]

open scoped Matrix.Norms.L2Operator in
/-- **With idle blocks, a set of gates that is universal on `N₀` or more blocks is universal on
every number of blocks** (Definitions 10.4 and 10.5): every unitary of determinant one on `N`
blocks, with `M` idle blocks added to it such that `N + M ≥ N₀`, is approximated to any accuracy
by products of the gates. -/
theorem IsUniversalFrom.exists_idle_blocks {N₀ : ℕ} (h : IsUniversalFrom N₀ U₁ arity U) {N M : ℕ}
    (hN : N₀ ≤ N + M) {W : Matrix (Fin N → L) (Fin N → L) ℂ}
    (hW : W ∈ Matrix.specialUnitaryGroup (Fin N → L) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ Submonoid.closure
        ({A | ∃ (c : Fin (N + M)) (g : G₁), A = applyOnBlock c (U₁ g)} ∪
          {A | ∃ (g : G) (f : Fin (arity g) ↪ Fin (N + M)), A = applyOnBlocks f (U g)}),
      ‖V - applyOnBlocks (Fin.castAddEmb M) W‖ < ε :=
  h (N + M) hN ⟨_, applyOnBlocks_castAdd_mem_specialUnitaryGroup M hW⟩ ε hε

end Universality

/-! ### Protocols -/

section Protocol

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **The gadgets of a fault-tolerant protocol** for the code `C` on the register `X`, correcting
`t` errors, with logical system `L` per block (Definition 10.5), without a condition on the set of
gates: the data of `QCode.FTProtocol` with the fault-tolerance properties of Section 10.2 for every
gadget. -/
structure FTGadgets (C : QCode (∀ i, X i)) (t : ℕ) (L : Type) [Fintype L] [DecidableEq L] where
  /-- The ideal decoder. -/
  dec : IdealDecoder C t L
  /-- The prepared logical state. -/
  prepState : L → ℂ
  /-- The prepared state is not zero. -/
  prepState_ne_zero : prepState ≠ 0
  /-- The preparation gadget. -/
  prep : BranchGadget ((∀ i, X i) → ℂ)
  /-- The preparation gadget satisfies the PPP and the PCP. -/
  prep_ft : ∀ b, dec.IsFTPrep prepState (prep.op b) (prep.faults b)
  /-- The outcomes of the measurement. -/
  Outcome : Type
  /-- There are finitely many outcomes. -/
  [fintypeOutcome : Fintype Outcome]
  /-- The projectors of the ideal logical measurement. -/
  measProj : Outcome → Matrix L L ℂ
  /-- The operators of the ideal measurement are Hermitian. -/
  measProj_isHermitian : ∀ o, (measProj o).IsHermitian
  /-- The operators of the ideal measurement are idempotent. -/
  measProj_mul_self : ∀ o, measProj o * measProj o = measProj o
  /-- The operators of the ideal measurement sum to one. -/
  sum_measProj : ∑ o, measProj o = 1
  /-- The residual system of the measurement gadget. -/
  Residual : Type
  /-- The measurement gadget. -/
  meas : MeasBranchGadget Residual (∀ i, X i) Outcome
  /-- The measurement gadget satisfies the MCP. -/
  meas_ft : ∀ b, dec.IsFTMeas (measProj (meas.outcome b)) (meas.op b) (meas.faults b)
  /-- The single-block gates. -/
  Gate₁ : Type
  /-- The logical single-block gates. -/
  gate₁Logical : Gate₁ → Matrix L L ℂ
  /-- The single-block gate gadgets. -/
  gate₁ : Gate₁ → BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  /-- The single-block gate gadgets satisfy the GPP and the GCP. -/
  gate₁_ft : ∀ g b, dec.IsFTGate (gate₁Logical g) ((gate₁ g).op b) ((gate₁ g).faults b)
  /-- The gates on several blocks. -/
  Gate : Type
  /-- The number of blocks of each gate. -/
  arity : Gate → ℕ
  /-- The logical gates on several blocks. -/
  gateLogical : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ
  /-- The gate gadgets on several blocks. -/
  gate : ∀ g, BranchGadget (Matrix (Fin (arity g) → ∀ i, X i) (Fin (arity g) → ∀ i, X i) ℂ)
  /-- The gate gadgets on several blocks satisfy the GPP and the GCP. -/
  gate_ft : ∀ g b, dec.IsFTBlockGate (gateLogical g) ((gate g).op b) ((gate g).faults b)
  /-- The storage gadget. -/
  storage : BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  /-- The storage gadget satisfies the GPP and the GCP for the identity. -/
  storage_ft : ∀ b, dec.IsFTGate 1 (storage.op b) (storage.faults b)
  /-- The error-correction gadget. -/
  ec : BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  ec_ft : ∀ b, dec.IsFTEC (ec.op b) (ec.faults b)
  /-- The optional code-switching gadget. -/
  switch : Option (CodeSwitch dec)

attribute [instance] FTGadgets.fintypeOutcome

/-- **Definition 10.5: a fault-tolerant protocol**, with a set of gates that is universal in the
sense of Theorem 6.9: its products approximate every unitary of determinant one on `N` blocks,
for every number `N` of blocks that is large enough for the gates. -/
structure FTUniversalProtocol (C : QCode (∀ i, X i)) (t : ℕ) (L : Type) [Fintype L]
    [DecidableEq L] extends FTGadgets C t L where
  /-- The logical gates form a universal set. -/
  universal : ∃ N₀, IsUniversalFrom N₀ gate₁Logical arity gateLogical

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- The gadgets of a protocol. -/
def FTProtocol.toFTGadgets (P : FTProtocol C t L) : FTGadgets C t L := { P with }

/-- **A protocol whose gates are universal on every number of blocks is a protocol** in the sense
of Definition 10.5, with the same gadgets. -/
def FTProtocol.toFTUniversalProtocol (P : FTProtocol C t L) : FTUniversalProtocol C t L where
  toFTGadgets := P.toFTGadgets
  universal := ⟨0, isUniversalFrom_zero.2 P.universal⟩

/-- A protocol whose set of gates is universal on every number of blocks gives back a protocol in
the stronger sense. -/
def FTUniversalProtocol.toFTProtocol (P : FTUniversalProtocol C t L)
    (h : IsUniversalFrom 0 P.gate₁Logical P.arity P.gateLogical) : FTProtocol C t L :=
  { P with universal := isUniversalFrom_zero.1 h }

end Protocol

end QCode
