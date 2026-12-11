/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.RegularizedConverse

/-!
# Additivity of the channel mutual information and the single-letter EA converse

The entanglement-assisted capacity theorem of Bennett, Shor, Smolin and Thapliyal states that
`Q_E(N) = I_max(N) / (2 log 2)`, where `I_max(N) = sup_ρ I(R; B)` is the *channel mutual
information* (`chanMutualInfo`, natural units). `FTQCLean.Quantum.Channel.RegularizedConverse`
proves the regularized converse `Q_E(N) ≤ lim_n I_max(N^{⊗n}) / (2 n log 2)`
(`eaCapacity_le_regMutualInfo`) and the superadditivity of `I_max` on tensor powers. This file
proves the matching **subadditivity**, so that `I_max` is additive and the converse is
single-letter (Adami–Cerf):

* **The chain inequality** (`refMutualInfo_assoc_le`). For a state `ω` on `B₁ × (B₂ × R)`,
  `I(R; B₁B₂) ≤ I(B₂R; B₁) + I(R; B₂)`. The two sides differ by `I(B₁; B₂) ≥ 0`, so only
  subadditivity of the entropy is used (`traceEntropy_le_ptrR_add_ptrL`, from QICLean's
  `entropy_subadditive`).
* **Two consecutive blocks** (`blockExt_midState`, `ptrL_midState`). Applying `N^{⊗(m+n)}` to a
  state `ρ` on `α^{m+n} × R` is applying `N^{⊗n}` to the last `n` inputs (`midState`) and then
  `N^{⊗m}` to the first `m`; the reference `B₂R` of the second step is the output of the first,
  and its marginal is the output of `N^{⊗n}` on the marginal of `ρ` on the last `n` inputs.
  Hence `I(R; B₁B₂) ≤ I_max(N^{⊗m}) + I_max(N^{⊗n})`
  (`refMutualInfo_blockExt_tensorPow_add_le`, `chanMutualInfo_tensorPow_add_le`).
* **Additivity** (`chanMutualInfo_tensorPow_add_eq`, `chanMutualInfo_tensorPow`):
  `I_max(N^{⊗n}) = n · I_max(N)`, using `I_max(N^{⊗1}) = I_max(N)`
  (`chanMutualInfo_tensorPow_one`).
* **The single-letter converse** (`regMutualInfo_eq_chanMutualInfo`,
  `eaCapacity_le_chanMutualInfo`): `Q_E(N) ≤ I_max(N) / (2 log 2)` for every channel.

The capacity value of Pauli channels is in `FTQCLean.Quantum.Channel.PauliEACapacity`.

**Restrictions.** The achievability half of the BSST theorem for general channels (random coding
over typical subspaces) is not proved; for Pauli channels it is the EA hashing bound
`EAQECC.ea_hashing_bound_maximal`, proved in the stabilizer (Pauli-frame) model.

Sources: C. H. Bennett, P. W. Shor, J. A. Smolin, A. V. Thapliyal, *Entanglement-assisted
capacity of a quantum channel and the reverse Shannon theorem*, IEEE Trans. Inf. Theory 48
(2002) 2637; C. Adami, N. J. Cerf, *von Neumann capacity of noisy quantum channels*, Phys. Rev.
A 56 (1997) 3470 (additivity of the mutual information); M. M. Wilde, *Quantum Information
Theory*, 2nd ed., Theorem 13.4.1 and Chapter 21; D. Gottesman, *Surviving as a Quantum Computer
in a Classical World* (2026 draft), Section 18.4 and Chapter 19.

## Main definitions

* `appendRefEquiv`, `swapRefEquiv`, `leftCommEquiv`: regroupings of sites and references.
* `midState N m n ρ`: `N^{⊗n}` applied to the last `n` inputs of `ρ`.
* `oneRefEquiv`: strings of length one as letters.

## Main statements

* `traceEntropy_le_ptrR_add_ptrL`: subadditivity of the entropy.
* `refMutualInfo_reindex_sys`: the mutual information does not depend on labels.
* `refMutualInfo_assoc_le`: `I(R; B₁B₂) ≤ I(B₂R; B₁) + I(R; B₂)`.
* `blockExt_midState`, `ptrL_midState`: `N^{⊗(m+n)} = (N^{⊗m} ⊗ id) ∘ (id ⊗ N^{⊗n})`.
* `chanMutualInfo_tensorPow_add_le`, `chanMutualInfo_tensorPow_add_eq`: **additivity**.
* `chanMutualInfo_tensorPow_one`, `chanMutualInfo_tensorPow`: `I_max(N^{⊗n}) = n I_max(N)`.
* `regMutualInfo_eq_chanMutualInfo`: the regularized mutual information is single-letter.
* `IsAchievableEARate.le_chanMutualInfo`, `eaCapacity_le_chanMutualInfo`:
  **`Q_E(N) ≤ I_max(N) / (2 log 2)`**.
-/

open Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder
open ConditionalMovement.QuantumSSA (traceEntropy ptrR ptrL reindexHom)
open IndependentNoise (blockExt blk)

namespace Capacity

/-! ### Entropy inequalities in the notation of the converse -/

section EntropyFacts

variable {m n R : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype R]
  [DecidableEq R]

/-- **Subadditivity of the entropy** for a state: `S(AB) ≤ S(A) + S(B)`. -/
theorem traceEntropy_le_ptrR_add_ptrL {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef)
    (hA1 : A.trace = 1) : traceEntropy A ≤ traceEntropy (ptrR A) + traceEntropy (ptrL A) := by
  obtain ⟨⟨a, b⟩⟩ := Entropy.Matrix.PosSemidef.nonempty_of_trace_eq_one hA1
  have : Nonempty m := ⟨a⟩
  have : Nonempty n := ⟨b⟩
  have h := ConditionalMovement.QuantumSSA.entropy_subadditive hA
  rw [hA1, Complex.one_re, Real.negMulLog_one, add_zero] at h
  exact h

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- The partial trace over a relabelled system. -/
theorem ptrL_reindex_sys {m' : Type} [Fintype m'] (e : m ≃ m') (X : Matrix (m × n) (m × n) ℂ) :
    ptrL (reindex (Equiv.prodCongr e (Equiv.refl n)) (Equiv.prodCongr e (Equiv.refl n)) X) =
      ptrL X := by
  ext r r'
  exact e.symm.sum_comp fun z ↦ X (z, r) (z, r')

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The partial trace over the reference of a relabelled system. -/
theorem ptrR_reindex_sys {m' : Type} (e : m ≃ m') (X : Matrix (m × n) (m × n) ℂ) :
    ptrR (reindex (Equiv.prodCongr e (Equiv.refl n)) (Equiv.prodCongr e (Equiv.refl n)) X) =
      reindex e e (ptrR X) := by
  ext x x'
  rfl

/-- The mutual information does not depend on the labelling of the system. -/
theorem refMutualInfo_reindex_sys {m' : Type} [Fintype m'] [DecidableEq m'] (e : m ≃ m')
    {X : Matrix (m × n) (m × n) ℂ} (hX : X.PosSemidef) :
    refMutualInfo
        (reindex (Equiv.prodCongr e (Equiv.refl n)) (Equiv.prodCongr e (Equiv.refl n)) X) =
      refMutualInfo X := by
  rw [refMutualInfo, refMutualInfo, ptrR_reindex_sys, ptrL_reindex_sys,
    traceEntropy_reindex _ (ConditionalMovement.QuantumSSA.ptrR_posSemidef hX).isHermitian,
    traceEntropy_reindex _ hX.isHermitian]

/-- **The chain inequality behind additivity**: for a state `ω` on `B₁ × (B₂ × R)`,

`I(R; B₁B₂) ≤ I(B₂R; B₁) + I(R; B₂)`.

The two sides differ by the mutual information `I(B₁; B₂) ≥ 0`, so only subadditivity is
used. -/
theorem refMutualInfo_assoc_le {ω : Matrix (m × (n × R)) (m × (n × R)) ℂ} (hω : ω.PosSemidef)
    (hω1 : ω.trace = 1) :
    refMutualInfo (reindex (Equiv.prodAssoc m n R).symm (Equiv.prodAssoc m n R).symm ω) ≤
      refMutualInfo ω + refMutualInfo (ptrL ω) := by
  set ω' := reindex (Equiv.prodAssoc m n R).symm (Equiv.prodAssoc m n R).symm ω with hω'
  have hω'p : ω'.PosSemidef := hω.submatrix _
  have hω'1 : ω'.trace = 1 := by
    change (reindexHom (Equiv.prodAssoc m n R).symm ω).trace = 1
    rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hω1]
  have hS : traceEntropy ω' = traceEntropy ω := traceEntropy_reindex _ hω.isHermitian
  have hL : ptrL ω' = ptrL (ptrL ω) := by
    ext r r'
    simp only [ptrL, hω', reindex_apply, submatrix_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hRR : ptrR (ptrR ω') = ptrR ω := by
    ext a a'
    simp only [ptrR, hω', reindex_apply, submatrix_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, Fintype.sum_prod_type]
  have hLR : ptrL (ptrR ω') = ptrR (ptrL ω) := by
    ext b b'
    simp only [ptrL, ptrR, hω', reindex_apply, submatrix_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply]
    exact Finset.sum_comm
  have hRp : (ptrR ω').PosSemidef := ConditionalMovement.QuantumSSA.ptrR_posSemidef hω'p
  have hR1 : (ptrR ω').trace = 1 := by rw [trace_ptrR, hω'1]
  have hsub := traceEntropy_le_ptrR_add_ptrL hRp hR1
  rw [hRR, hLR] at hsub
  rw [refMutualInfo, refMutualInfo, refMutualInfo, hS, hL]
  linarith

end EntropyFacts

/-! ### Splitting `N^{⊗(m+n)}` into two consecutive blocks -/

section Split

/-- Reordering a five-fold sum. -/
theorem sum_reorder_five {A J X : Type} [Fintype A] [Fintype J] [Fintype X]
    (f : A → A → J → X → X → ℂ) :
    ∑ a, ∑ a', ∑ j, ∑ x, ∑ x', f a a' j x x' = ∑ j, ∑ a, ∑ x, ∑ a', ∑ x', f a a' j x x' := by
  calc ∑ a, ∑ a', ∑ j, ∑ x, ∑ x', f a a' j x x'
      = ∑ a, ∑ j, ∑ a', ∑ x, ∑ x', f a a' j x x' :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ a', ∑ x, ∑ x', f a a' j x x' := Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ x, ∑ a', ∑ x', f a a' j x x' :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- Splitting a string of length `m + n` and a reference: `γ^{m+n} × R ≃ γ^m × (γ^n × R)`. -/
def appendRefEquiv (γ R : Type) (m n : ℕ) :
    (Fin (m + n) → γ) × R ≃ (Fin m → γ) × ((Fin n → γ) × R) :=
  (Equiv.prodCongr (Fin.appendEquiv m n).symm (Equiv.refl R)).trans (Equiv.prodAssoc _ _ _)

theorem appendRefEquiv_symm_apply (γ R : Type) {m n : ℕ} (x₁ : Fin m → γ) (x₂ : Fin n → γ)
    (r : R) : (appendRefEquiv γ R m n).symm (x₁, (x₂, r)) = (Fin.append x₁ x₂, r) :=
  rfl

/-- Exchanging the first two factors: `B × (A × R) ≃ A × (B × R)`. -/
def leftCommEquiv (A B R : Type) : B × (A × R) ≃ A × (B × R) :=
  ((Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl R))).trans (Equiv.prodAssoc _ _ _)

theorem leftCommEquiv_symm_apply (A B R : Type) (a : A) (b : B) (r : R) :
    (leftCommEquiv A B R).symm (a, (b, r)) = (b, (a, r)) :=
  rfl

/-- Putting the second block first: `α^{m+n} × R ≃ α^n × (α^m × R)`. -/
def swapRefEquiv (α R : Type) (m n : ℕ) :
    (Fin (m + n) → α) × R ≃ (Fin n → α) × ((Fin m → α) × R) :=
  (appendRefEquiv α R m n).trans (leftCommEquiv _ _ R).symm

theorem swapRefEquiv_symm_apply (α R : Type) {m n : ℕ} (x₁ : Fin m → α) (x₂ : Fin n → α)
    (r : R) : (swapRefEquiv α R m n).symm (x₂, (x₁, r)) = (Fin.append x₁ x₂, r) :=
  rfl

variable {α β R : Type}

/-- The state after `N^{⊗n}` has acted on the last `n` inputs, arranged as
(first `m` inputs) × (last `n` outputs × reference). -/
noncomputable def midState [Fintype α] (N : KrausFamily α β) (m n : ℕ)
    (ρ : Matrix ((Fin (m + n) → α) × R) ((Fin (m + n) → α) × R) ℂ) :
    Matrix ((Fin m → α) × ((Fin n → β) × R)) ((Fin m → α) × ((Fin n → β) × R)) ℂ :=
  reindex (leftCommEquiv _ _ R) (leftCommEquiv _ _ R)
    (blockExt (N.tensorPow n).map ((Fin m → α) × R)
      (reindex (swapRefEquiv α R m n) (swapRefEquiv α R m n) ρ))

theorem midState_apply [Fintype α] (N : KrausFamily α β) {m n : ℕ}
    (ρ : Matrix ((Fin (m + n) → α) × R) ((Fin (m + n) → α) × R) ℂ) (a₁ a₁' : Fin m → α)
    (y₂ y₂' : Fin n → β) (r r' : R) :
    midState N m n ρ (a₁, (y₂, r)) (a₁', (y₂', r')) =
      ∑ j, ∑ a₂, ∑ a₂', (N.tensorPow n).op j y₂ a₂ *
        ρ (Fin.append a₁ a₂, r) (Fin.append a₁' a₂', r') * star ((N.tensorPow n).op j y₂' a₂') := by
  rw [midState, reindex_apply, submatrix_apply, leftCommEquiv_symm_apply,
    leftCommEquiv_symm_apply, blockExt_map_apply]
  rfl

theorem midState_posSemidef [Fintype α] [Finite β] [Finite R] (N : KrausFamily α β) {m n : ℕ}
    {ρ : Matrix ((Fin (m + n) → α) × R) ((Fin (m + n) → α) × R) ℂ} (hρ : ρ.PosSemidef) :
    (midState N m n ρ).PosSemidef :=
  (IndependentNoise.posSemidef_blockExt _ (hρ.submatrix _)).submatrix _

theorem trace_midState [Fintype α] [DecidableEq α] [Fintype β] [Fintype R] {N : KrausFamily α β}
    (hN : N.IsTP) {m n : ℕ} (ρ : Matrix ((Fin (m + n) → α) × R) ((Fin (m + n) → α) × R) ℂ) :
    (midState N m n ρ).trace = ρ.trace := by
  classical
  rw [midState]
  change (reindexHom (leftCommEquiv _ _ R) _).trace = _
  rw [ConditionalMovement.QuantumSSA.reindexHom_trace,
    trace_blockExt_of_isTP (KrausFamily.isTP_tensorPow hN n)]
  change (reindexHom (swapRefEquiv α R m n) ρ).trace = _
  rw [ConditionalMovement.QuantumSSA.reindexHom_trace]

/-- **Two consecutive blocks.** Applying `N^{⊗(m+n)}` is applying `N^{⊗n}` to the last `n`
inputs and then `N^{⊗m}` to the first `m`. -/
theorem blockExt_midState [Fintype α] (N : KrausFamily α β) {m n : ℕ}
    (ρ : Matrix ((Fin (m + n) → α) × R) ((Fin (m + n) → α) × R) ℂ) :
    blockExt (N.tensorPow m).map ((Fin n → β) × R) (midState N m n ρ) =
      reindex (appendRefEquiv β R m n) (appendRefEquiv β R m n)
        (blockExt (N.tensorPow (m + n)).map R ρ) := by
  ext ⟨y₁, y₂, r⟩ ⟨y₁', y₂', r'⟩
  rw [reindex_apply, submatrix_apply, appendRefEquiv_symm_apply, appendRefEquiv_symm_apply,
    blockExt_map_apply, blockExt_map_apply, sum_tensorPow_index_add]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  simp only [midState_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_reorder_five]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [sum_fin_append]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [sum_fin_append]
  refine Finset.sum_congr rfl fun a₁' _ ↦ Finset.sum_congr rfl fun a₂' _ ↦ ?_
  erw [tensorPow_op_append N j₁ j₂ y₁ y₂ a₁ a₂, tensorPow_op_append N j₁ j₂ y₁' y₂' a₁' a₂']
  rw [star_mul']
  ring

/-- Reordering a four-fold sum. -/
theorem sum_reorder_four {A J X : Type} [Fintype A] [Fintype J] [Fintype X]
    (f : A → J → X → X → ℂ) :
    ∑ a, ∑ j, ∑ x, ∑ x', f a j x x' = ∑ j, ∑ x, ∑ x', ∑ a, f a j x x' := by
  calc ∑ a, ∑ j, ∑ x, ∑ x', f a j x x'
      = ∑ j, ∑ a, ∑ x, ∑ x', f a j x x' := Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ a, ∑ x', f a j x x' := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ x', ∑ a, f a j x x' :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm

/-- **The marginal of the intermediate state.** Tracing out the first `m` inputs of the
intermediate state leaves `N^{⊗n}` applied to the marginal of the last `n` inputs and the
reference. -/
theorem ptrL_midState [Fintype α] (N : KrausFamily α β) {m n : ℕ}
    (ρ : Matrix ((Fin (m + n) → α) × R) ((Fin (m + n) → α) × R) ℂ) :
    ptrL (midState N m n ρ) = blockExt (N.tensorPow n).map R
      (ptrL (reindex (appendRefEquiv α R m n) (appendRefEquiv α R m n) ρ)) := by
  ext ⟨y₂, r⟩ ⟨y₂', r'⟩
  rw [blockExt_map_apply]
  simp only [ptrL, midState_apply, reindex_apply, submatrix_apply, appendRefEquiv_symm_apply,
    Finset.mul_sum, Finset.sum_mul]
  exact sum_reorder_four _

end Split

/-! ### Additivity -/

section Additivity

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The mutual information of `m + n` uses is at most the sum of the two blocks' channel
mutual informations**, for every input state and every reference. -/
theorem refMutualInfo_blockExt_tensorPow_add_le {N : KrausFamily α β} (hN : N.IsTP) {m n : ℕ}
    {R : Type} [Fintype R] [DecidableEq R]
    {ρ : Matrix ((Fin (m + n) → α) × R) ((Fin (m + n) → α) × R) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    refMutualInfo (blockExt (N.tensorPow (m + n)).map R ρ) ≤
      chanMutualInfo (N.tensorPow m) + chanMutualInfo (N.tensorPow n) := by
  set σ := blockExt (N.tensorPow (m + n)).map R ρ with hσdef
  set ω := reindex (appendRefEquiv β R m n) (appendRefEquiv β R m n) σ with hωdef
  have hσ := blockExt_state (KrausFamily.isTP_tensorPow hN (m + n)) hρ hρ1
  have hω : ω.PosSemidef := hσ.1.submatrix _
  have hω1 : ω.trace = 1 := by
    change (reindexHom (appendRefEquiv β R m n) σ).trace = 1
    rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hσ.2]
  have hre : reindex (Equiv.prodAssoc _ _ R).symm (Equiv.prodAssoc _ _ R).symm ω =
      reindex (Equiv.prodCongr (Fin.appendEquiv m n).symm (Equiv.refl R))
        (Equiv.prodCongr (Fin.appendEquiv m n).symm (Equiv.refl R)) σ := by
    ext p q
    rfl
  have h1 := refMutualInfo_assoc_le hω hω1
  rw [hre, refMutualInfo_reindex_sys _ hσ.1] at h1
  have hτ := midState_posSemidef N hρ
  have hτ1 : (midState N m n ρ).trace = 1 := (trace_midState hN ρ).trans hρ1
  have h2 : refMutualInfo ω ≤ chanMutualInfo (N.tensorPow m) := by
    rw [hωdef, hσdef, ← blockExt_midState]
    exact refMutualInfo_le_chanMutualInfo (KrausFamily.isTP_tensorPow hN m) hτ hτ1
  have h3 : refMutualInfo (ptrL ω) ≤ chanMutualInfo (N.tensorPow n) := by
    rw [hωdef, hσdef, ← blockExt_midState,
      ptrL_blockExt_of_isTP (KrausFamily.isTP_tensorPow hN m), ptrL_midState]
    refine refMutualInfo_le_chanMutualInfo (KrausFamily.isTP_tensorPow hN n)
      (ConditionalMovement.QuantumSSA.ptrL_posSemidef (hρ.submatrix _)) ?_
    rw [ConditionalMovement.QuantumSSA.trace_ptrL]
    change (reindexHom (appendRefEquiv α R m n) ρ).trace = 1
    rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hρ1]
  linarith

/-- **Subadditivity of the channel mutual information of tensor powers**:
`I_max(N^{⊗(m+n)}) ≤ I_max(N^{⊗m}) + I_max(N^{⊗n})`. -/
theorem chanMutualInfo_tensorPow_add_le [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    (m n : ℕ) :
    chanMutualInfo (N.tensorPow (m + n)) ≤
      chanMutualInfo (N.tensorPow m) + chanMutualInfo (N.tensorPow n) :=
  csSup_le ⟨0, zero_mem_mutualInfoValues (KrausFamily.isTP_tensorPow hN (m + n))⟩
    fun _ ⟨_, _, hρ, hρ1, h⟩ ↦ h ▸ refMutualInfo_blockExt_tensorPow_add_le hN hρ hρ1

/-- **Additivity of the channel mutual information of tensor powers** (Adami–Cerf):
`I_max(N^{⊗(m+n)}) = I_max(N^{⊗m}) + I_max(N^{⊗n})`. -/
theorem chanMutualInfo_tensorPow_add_eq [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    (m n : ℕ) :
    chanMutualInfo (N.tensorPow (m + n)) =
      chanMutualInfo (N.tensorPow m) + chanMutualInfo (N.tensorPow n) :=
  le_antisymm (chanMutualInfo_tensorPow_add_le hN m n) (chanMutualInfo_tensorPow_add hN m n)

theorem chanMutualInfo_tensorPow_zero [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    chanMutualInfo (N.tensorPow 0) = 0 := by
  have h1 := chanMutualInfo_tensorPow_le hN 0
  have h2 := chanMutualInfo_nonneg (KrausFamily.isTP_tensorPow hN 0)
  simp only [Nat.cast_zero, zero_mul, mul_zero] at h1
  linarith

/-- `I_max(N^{⊗n}) = n · I_max(N^{⊗1})`. -/
theorem chanMutualInfo_tensorPow_eq_mul [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    (n : ℕ) : chanMutualInfo (N.tensorPow n) = n * chanMutualInfo (N.tensorPow 1) := by
  induction n with
  | zero => simp [chanMutualInfo_tensorPow_zero hN]
  | succ n ih =>
    rw [chanMutualInfo_tensorPow_add_eq hN n 1, ih]
    push_cast
    ring

/-- The regularized mutual information is the mutual information of one use of `N^{⊗1}`. -/
theorem regMutualInfo_eq_chanMutualInfo_tensorPow_one [Nonempty α] {N : KrausFamily α β}
    (hN : N.IsTP) : regMutualInfo N = chanMutualInfo (N.tensorPow 1) := by
  refine tendsto_nhds_unique (tendsto_regMutualInfo hN) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [chanMutualInfo_tensorPow_eq_mul hN n]
  field_simp

end Additivity

/-! ### One use of `N^{⊗1}` is one use of `N` -/

section TensorPowOne

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Relabelling a string of length one as a letter, with a reference. -/
def oneRefEquiv (γ R : Type) : (Fin 1 → γ) × R ≃ γ × R :=
  Equiv.prodCongr (Equiv.funUnique (Fin 1) γ) (Equiv.refl R)

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- `N^{⊗1} ⊗ id_R` is `N ⊗ id_R` after relabelling. -/
theorem blockExt_tensorPow_one (N : KrausFamily α β) {R : Type}
    (ρ : Matrix (α × R) (α × R) ℂ) :
    blockExt (N.tensorPow 1).map R (reindex (oneRefEquiv α R).symm (oneRefEquiv α R).symm ρ) =
      reindex (oneRefEquiv β R).symm (oneRefEquiv β R).symm (blockExt N.map R ρ) := by
  ext ⟨y, r⟩ ⟨y', r'⟩
  rw [blockExt_map_apply]
  change _ = blockExt N.map R ρ (y 0, r) (y' 0, r')
  rw [blockExt_map_apply]
  change ∑ j : Fin 1 → N.Index, ∑ a : Fin 1 → α, ∑ a' : Fin 1 → α, _ = _
  rw [← (Equiv.funUnique (Fin 1) N.Index).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  simp [KrausFamily.tensorPow, ManyBody.prodFamily_op, piKronecker_apply, oneRefEquiv]

/-- **`I_max(N^{⊗1}) = I_max(N)`.** -/
theorem chanMutualInfo_tensorPow_one [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    chanMutualInfo (N.tensorPow 1) = chanMutualInfo N := by
  have hN1 := KrausFamily.isTP_tensorPow hN 1
  refine le_antisymm (csSup_le ⟨0, zero_mem_mutualInfoValues hN1⟩ ?_)
    (csSup_le ⟨0, zero_mem_mutualInfoValues hN⟩ ?_)
  · rintro _ ⟨M, ρ, hρ, hρ1, rfl⟩
    set ρ₀ := reindex (oneRefEquiv α (Fin M)) (oneRefEquiv α (Fin M)) ρ
    have hρ₀ : ρ₀.PosSemidef := hρ.submatrix _
    have hρ₀1 : ρ₀.trace = 1 := by
      change (reindexHom (oneRefEquiv α (Fin M)) ρ).trace = 1
      rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hρ1]
    have hρeq : ρ = reindex (oneRefEquiv α (Fin M)).symm (oneRefEquiv α (Fin M)).symm ρ₀ := by
      simp [ρ₀]
    rw [hρeq, blockExt_tensorPow_one]
    exact (refMutualInfo_reindex_sys _ (blockExt_state hN hρ₀ hρ₀1).1).trans_le
      (refMutualInfo_le_chanMutualInfo hN hρ₀ hρ₀1)
  · rintro _ ⟨M, ρ, hρ, hρ1, rfl⟩
    have hρ' : (reindex (oneRefEquiv α (Fin M)).symm (oneRefEquiv α (Fin M)).symm ρ).PosSemidef :=
      hρ.submatrix _
    have hρ'1 :
        (reindex (oneRefEquiv α (Fin M)).symm (oneRefEquiv α (Fin M)).symm ρ).trace = 1 := by
      change (reindexHom (oneRefEquiv α (Fin M)).symm ρ).trace = 1
      rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hρ1]
    have h := refMutualInfo_le_chanMutualInfo hN1 hρ' hρ'1
    rw [blockExt_tensorPow_one] at h
    exact (refMutualInfo_reindex_sys _ (blockExt_state hN hρ hρ1).1).symm.trans_le h

end TensorPowOne

/-! ### The single-letter entanglement-assisted converse -/

section SingleLetter

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The regularized mutual information is single-letter**: `regMutualInfo N = I_max(N)`. -/
theorem regMutualInfo_eq_chanMutualInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    regMutualInfo N = chanMutualInfo N := by
  rw [regMutualInfo_eq_chanMutualInfo_tensorPow_one hN, chanMutualInfo_tensorPow_one hN]

/-- `I_max(N^{⊗n}) = n · I_max(N)`. -/
theorem chanMutualInfo_tensorPow [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) (n : ℕ) :
    chanMutualInfo (N.tensorPow n) = n * chanMutualInfo N := by
  rw [chanMutualInfo_tensorPow_eq_mul hN, chanMutualInfo_tensorPow_one hN]

/-- **Every rate achievable with entanglement assistance is at most `I_max(N) / (2 log 2)`.** -/
theorem IsAchievableEARate.le_chanMutualInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    {R : ℝ} (hR : IsAchievableEARate N R) : R ≤ chanMutualInfo N / (2 * Real.log 2) :=
  regMutualInfo_eq_chanMutualInfo hN ▸ hR.le_regMutualInfo hN

/-- **The single-letter entanglement-assisted converse** (Bennett–Shor–Smolin–Thapliyal):
`Q_E(N) ≤ I_max(N) / (2 log 2)`, half the channel mutual information in bits. -/
theorem eaCapacity_le_chanMutualInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    eaCapacity N ≤ chanMutualInfo N / (2 * Real.log 2) :=
  regMutualInfo_eq_chanMutualInfo hN ▸ eaCapacity_le_regMutualInfo hN

end SingleLetter

end Capacity
