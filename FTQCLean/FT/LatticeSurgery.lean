/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.FT.Gadgets
import FTQCLean.FT.GateTeleportation
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.HGP
import FTQCLean.Stabilizer.Hilbert.Encoder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Lattice surgery and Pauli-based logical computation

Lattice surgery executes entangling logical gates and non-Clifford magic-state injection on planar
stabilizer and CSS codes without transversal inter-block two-qubit gates: instead, pairs of
encoded patches are merged along a boundary by measuring local seam stabilizers whose product is a
joint logical Pauli operator (`Z̄₁ ⊗ Z̄₂` or `X̄₁ ⊗ X̄₂`), then split back into separate patches.

This file formalizes four layers of lattice-surgery computation:

1. **General algebraic stabilizer merge and split**:
   - Given two stabilizer codes `S₁ : StabCode ι₁` and `S₂ : StabCode ι₂`, the two-block
     stabilizer `StabCode.sumBlock S₁ S₂ : StabCode (ι₁ ⊕ ι₂)` has `rank = S₁.rank + S₂.rank` and
     `numLogical = S₁.numLogical + S₂.numLogical`.
   - Measuring a Hermitian joint logical operator `M ∈ N(S₁ ⊕ S₂)` with `M.toSymp ∉ (S₁ ⊕ S₂).hat`
     and outcome `m : F2` produces the merged stabilizer `LatticeSurgery.mergeStab` with
     `rank = S₁.rank + S₂.rank + 1` and `numLogical = S₁.numLogical + S₂.numLogical - 1`, and the
     measurement projector `Pauli.measProj M m` maps `(sumBlock S₁ S₂).codeSpace` onto
     `(mergeStab ...).codeSpace`.
   - Splitting removes the seam operator `(-1)^m M`, embedding `(mergeStab ...).codeSpace` back
     into `(sumBlock S₁ S₂).codeSpace`.
   - On any two encoded logical qubit blocks `B₁, B₂ : LogicalBlock` (instantiated for any CSS
     code with a logical `(xLog, zLog)` pair, any `k = 1` stabilizer code, and `surfaceCode m`),
     we prove exact computational- and `X`-basis projections (`zzMerge_action_on_basis`,
     `zzMerge_fanout`, `xxMerge_action_on_basis`, `xxMerge_fanout`).
2. **Exact 3-block lattice-surgery logical `CNOT`** (Horsman et al. 2012, Sec. 4; Litinski 2019):
   - On control (`C`), ancilla (`A`, initialized in `|+̄⟩_A`), and target (`T`) blocks, applying
     `ZZ`-merge on `(C, A)` (outcome `m₁`), `XX`-merge on `(A, T)` (outcome `m₂`), `Z̄_A`
     measurement (outcome `m₃`), and Pauli-frame correction `Z̄_C^{m₂} X̄_T^{m₁ + m₃}` disentangles
     `A` into `|m₃⟩_A` and implements exact logical `CNOT(C → T)` on `(C, T)` up to the global sign
     `(-1)^{m₂ (m₁ + m₃)}`, with uniform branch probability `1 / 8` (`latticeSurgeryCNOT_exact`,
     `latticeSurgeryCNOT_prob`).
   - In the Heisenberg picture, the protocol transforms logical operators as `X̄_C ↦ X̄_C X̄_T`,
     `X̄_T ↦ X̄_T`, `Z̄_C ↦ Z̄_C`, `Z̄_T ↦ Z̄_C Z̄_T` (`latticeSurgeryCNOT_logical_heisenberg`).
3. **Lattice-surgery magic-state injection for `T` and `S` gates** (Litinski 2019):
   - Measuring `Z̄_D ⊗ Z̄_M` (outcome `m₁`) and `X̄_M` (outcome `m₂`) on data `|ψ⟩_D` and magic
     ancilla `|T̄⟩_M = (|0̄⟩ + e^{iπ/4}|1̄⟩)/√2` occurs with uniform probability `1 / 4` per branch;
     correction `Z̄_D^{m₂}` for `m₁ = 0` and Clifford correction `S̄_D Z̄_D^{m₂}` for `m₁ = 1`
     implement exact logical `T` (`latticeSurgeryT_exact`, `latticeSurgeryT_prob`).
   - With `|Ȳ⟩_M = (|0̄⟩ + i|1̄⟩)/√2`, the same protocol requires only the Pauli correction
     `Z̄_D^{m₁ + m₂}` to implement exact logical `S` (`latticeSurgeryS_exact`,
     `latticeSurgeryS_prob`).
4. **Concrete surface-code rough/smooth seam merge** (Horsman et al. 2012, Fig. 3):
   - Placing two copies of the unrotated surface code `surfaceCode m` (`[[(m+1)^2 + m^2, 1, m+1]]`)
     side-by-side across their length-`(m + 1)` boundary with `m` seam ancilla qubits, we construct
     explicit merged CSS check matrices `surfaceMergeHX m`, `surfaceMergeHZ m`.
   - We prove exact CSS orthogonality (`surfaceMerge_css`), that the `F2`-sum of the `m + 1` local
     weight-3/4 seam `Z`-checks equals the joint logical operator `Z̄₁ ⊕ Z̄₂`
     (`surfaceMerge_seam_prod_eq_ZZ`), that adjacent extended boundary `X`-checks merge across the
     seam (`surfaceMerge_boundaryX_sum_mem`), that the merged code has `numLogical = 1`
     (`surfaceMerge_numLogical_eq_one`), LDPC check weights `≤ 4` and qubit degrees `≤ 2`, and
     preserves full stabilizer distance `m + 1` (`surfaceMerge_distance`).

Source: C. Horsman, A. G. Fowler, S. Devitt, and R. Van Meter, *Surface code quantum computing by
lattice surgery*, New J. Phys. 14, 123011 (2012), arXiv:1111.4022; D. Litinski, *A Game of Surface
Codes*, Quantum 3, 128 (2019), arXiv:1808.02892; D. Gottesman, *Surviving as a Quantum Computer in
a Classical World* (draft of 7 May 2024), Chapters 19–20.

## Main definitions

* `StabCode.sumBlock`, `StabCode.adjoin`: two-block direct-sum stabilizer and adjunction of a
  commuting logical Pauli operator.
* `LatticeSurgery.blockPauli`, `LatticeSurgery.tensorSum`, `LatticeSurgery.mergeStab`: two-block
  Pauli operators, state tensor products, and merged stabilizer codes.
* `LatticeSurgery.LogicalBlock`, `LatticeSurgery.LogicalBlock.ofCSS`,
  `LatticeSurgery.LogicalBlock.ofLogicalFrame`, `LatticeSurgery.surfaceLogicalBlock`: encoded
  logical qubit abstraction and constructors for arbitrary CSS codes, `k = 1` stabilizer codes,
  and `surfaceCode m`.
* `LatticeSurgery.triBlockPauli`, `LatticeSurgery.tensorTri`, `LatticeSurgery.cnotBranchOp`,
  `LatticeSurgery.cnotCorr`: 3-block lattice-surgery logical `CNOT` operators.
* `LatticeSurgery.tInjectCorr`, `LatticeSurgery.sInjectCorr`, `LatticeSurgery.blockLogS`:
  adaptive corrections for lattice-surgery `T` and `S` magic-state injection.
* `LatticeSurgery.surfaceMergeHX`, `LatticeSurgery.surfaceMergeHZ`,
  `LatticeSurgery.surfaceMergeCode`: merged CSS check matrices and code for two side-by-side
  `surfaceCode m` patches.

## Main statements

* `StabCode.rank_sumBlock`, `StabCode.numLogical_sumBlock`: rank and logical-qubit additivity.
* `LatticeSurgery.rank_mergeStab`, `LatticeSurgery.numLogical_mergeStab`,
  `LatticeSurgery.measProj_maps_to_mergeStab`, `LatticeSurgery.map_measProj_codeSpace_sumBlock`,
  `LatticeSurgery.mergeStab_codeSpace_le_sumBlock`: merge/split stabilizer and code-space theorems.
* `LatticeSurgery.zzMerge_action_on_basis`, `LatticeSurgery.zzMerge_fanout`,
  `LatticeSurgery.xxMerge_action_on_basis`, `LatticeSurgery.xxMerge_fanout`: exact merge actions.
* `LatticeSurgery.latticeSurgeryCNOT_exact`, `LatticeSurgery.latticeSurgeryCNOT_prob`,
  `LatticeSurgery.latticeSurgeryCNOT_logical_heisenberg`: exact 3-block logical `CNOT`.
* `LatticeSurgery.latticeSurgeryT_exact`, `LatticeSurgery.latticeSurgeryT_prob`,
  `LatticeSurgery.latticeSurgeryS_exact`, `LatticeSurgery.latticeSurgeryS_prob`: exact
  magic-state `T` and `S` injection.
* `LatticeSurgery.surfaceMerge_css`, `LatticeSurgery.surfaceMerge_seam_prod_eq_ZZ`,
  `LatticeSurgery.surfaceMerge_numLogical_eq_one`, `LatticeSurgery.surfaceMerge_rowWeightLe_X`,
  `LatticeSurgery.surfaceMerge_rowWeightLe_Z`, `LatticeSurgery.surfaceMerge_distance`: concrete
  surface-code seam merge.
-/

open Finset Matrix Module

/-! ### Two-block stabilizer sum and single-operator adjunction -/

namespace StabCode

section SumBlock

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The two-block stabilizer `S₁ ⊕ S₂` on the disjoint union `ι₁ ⊕ ι₂`, consisting of all tensor
products `P₁ ⊗ P₂` with `P₁ ∈ S₁` and `P₂ ∈ S₂`. -/
def sumBlock (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) : StabCode (ι₁ ⊕ ι₂) where
  toSubgroup := (S₁.toSubgroup.prod S₂.toSubgroup).map GenPauli.tensor
  neg_one_notMem' := by
    rintro ⟨⟨P₁, P₂⟩, ⟨hP₁, hP₂⟩, hneg⟩
    have hsymp := congrArg GenPauli.toSymp hneg
    rw [GenPauli.toSymp_tensor, GenPauli.toSymp_neg, GenPauli.toSymp_one] at hsymp
    have h1 : P₁.toSymp = 0 := by
      have := congrArg Symp.fst hsymp
      simpa using this
    have h2 : P₂.toSymp = 0 := by
      have := congrArg Symp.snd hsymp
      simpa using this
    have hP1 : P₁ = 1 := S₁.eq_one_of_toSymp_eq_zero hP₁ h1
    have hP2 : P₂ = 1 := S₂.eq_one_of_toSymp_eq_zero hP₂ h2
    rw [hP1, hP2] at hneg
    change GenPauli.tensor (1 : Pauli ι₁ × Pauli ι₂) = -1 at hneg
    rw [map_one] at hneg
    exact GenPauli.neg_one_ne_one hneg.symm

/-- Membership in the two-block stabilizer `sumBlock S₁ S₂`. -/
theorem mem_sumBlock {S₁ : StabCode ι₁} {S₂ : StabCode ι₂} {P : Pauli (ι₁ ⊕ ι₂)} :
    P ∈ sumBlock S₁ S₂ ↔ ∃ P₁ ∈ S₁, ∃ P₂ ∈ S₂, GenPauli.tensor (P₁, P₂) = P := by
  change P ∈ (S₁.toSubgroup.prod S₂.toSubgroup).map GenPauli.tensor ↔ _
  simp only [Subgroup.mem_map, Subgroup.mem_prod, Prod.exists, mem_toSubgroup]
  constructor
  · rintro ⟨P₁, P₂, ⟨h1, h2⟩, h⟩; exact ⟨P₁, h1, P₂, h2, h⟩
  · rintro ⟨P₁, h1, P₂, h2, h⟩; exact ⟨P₁, P₂, ⟨h1, h2⟩, h⟩

/-- Every tensor product of stabilizer elements belongs to `sumBlock S₁ S₂`. -/
theorem tensor_mem_sumBlock {S₁ : StabCode ι₁} {S₂ : StabCode ι₂} {P₁ : Pauli ι₁} {P₂ : Pauli ι₂}
    (h₁ : P₁ ∈ S₁) (h₂ : P₂ ∈ S₂) : GenPauli.tensor (P₁, P₂) ∈ sumBlock S₁ S₂ :=
  mem_sumBlock.2 ⟨P₁, h₁, P₂, h₂, rfl⟩

/-- Symplectic membership in `(sumBlock S₁ S₂).hat`. -/
theorem mem_hat_sumBlock {S₁ : StabCode ι₁} {S₂ : StabCode ι₂} {v : Symp (ι₁ ⊕ ι₂) F2} :
    v ∈ (sumBlock S₁ S₂).hat ↔ Symp.fst v ∈ S₁.hat ∧ Symp.snd v ∈ S₂.hat := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := mem_sumBlock.1 hP
    rw [GenPauli.toSymp_tensor, Symp.fst_sumElim, Symp.snd_sumElim]
    exact ⟨toSymp_mem_hat hP₁, toSymp_mem_hat hP₂⟩
  · rintro ⟨⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩
    refine ⟨GenPauli.tensor (P₁, P₂), tensor_mem_sumBlock hP₁ hP₂, ?_⟩
    rw [GenPauli.toSymp_tensor, h1, h2, Symp.sumElim_fst_snd]

/-- The symplectic subspace `(sumBlock S₁ S₂).hat` is linearly isomorphic to `S₁.hat × S₂.hat`. -/
def hatSumBlockEquiv (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) :
    (sumBlock S₁ S₂).hat ≃ₗ[F2] S₁.hat × S₂.hat where
  toFun v := (⟨Symp.fst v.val, (mem_hat_sumBlock.1 v.property).1⟩,
    ⟨Symp.snd v.val, (mem_hat_sumBlock.1 v.property).2⟩)
  invFun p :=
    ⟨Symp.sumElim p.1.val p.2.val, mem_hat_sumBlock.2 (by simp [p.1.property, p.2.property])⟩
  map_add' _ _ := Prod.ext (Subtype.ext (map_add Symp.fst _ _))
    (Subtype.ext (map_add Symp.snd _ _))
  map_smul' _ _ := Prod.ext (Subtype.ext (map_smul Symp.fst _ _))
    (Subtype.ext (map_smul Symp.snd _ _))
  left_inv v := Subtype.ext (Symp.sumElim_fst_snd v.val)
  right_inv _ := Prod.ext (Subtype.ext (Symp.fst_sumElim _ _))
    (Subtype.ext (Symp.snd_sumElim _ _))

/-- The rank of `sumBlock S₁ S₂` is `S₁.rank + S₂.rank`. -/
theorem rank_sumBlock (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) :
    (sumBlock S₁ S₂).rank = S₁.rank + S₂.rank := by
  rw [rank, (hatSumBlockEquiv S₁ S₂).finrank_eq, Module.finrank_prod, rank, rank]

/-- The number of logical qubits of `sumBlock S₁ S₂` is `S₁.numLogical + S₂.numLogical`. -/
theorem numLogical_sumBlock (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) :
    (sumBlock S₁ S₂).numLogical = S₁.numLogical + S₂.numLogical := by
  have h0 := (sumBlock S₁ S₂).rank_add_numLogical
  have h1 := S₁.rank_add_numLogical
  have h2 := S₂.rank_add_numLogical
  rw [rank_sumBlock, Fintype.card_sum] at h0
  omega

/-- A tensor product of normalizer operators lies in the normalizer of `sumBlock S₁ S₂`. -/
theorem tensor_mem_normalizer_sumBlock {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}
    {L₁ : Pauli ι₁} {L₂ : Pauli ι₂} (h₁ : L₁ ∈ S₁.normalizer) (h₂ : L₂ ∈ S₂.normalizer) :
    GenPauli.tensor (L₁, L₂) ∈ (sumBlock S₁ S₂).normalizer := by
  rw [mem_normalizer]
  intro Q hQ
  obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := mem_sumBlock.1 hQ
  rw [Pauli.commute_iff, GenPauli.toSymp_tensor, GenPauli.toSymp_tensor, Symp.form_sumElim,
    Pauli.commute_iff.1 (h₁ P₁ hP₁), Pauli.commute_iff.1 (h₂ P₂ hP₂), add_zero]

end SumBlock

section Adjoin

variable {ι : Type*} [Fintype ι]

private theorem isHermitian_signed {b : F2} {P : Pauli ι} (hP : P.IsHermitian) :
    (Pauli.signed b P).IsHermitian := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simpa using hP
  · rw [Pauli.signed_one, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
    exact GenPauli.isHermitian_iff_mul_self.1 hP

private theorem commute_signed_right {b : F2} {N P : Pauli ι} (h : Commute N P) :
    Commute N (Pauli.signed b P) :=
  (GenPauli.commute_congr rfl (Pauli.toSymp_signed b P).symm).1 h

/-- Adjoin a Hermitian logical Pauli operator `(-1)^m M` (`M ∈ S.normalizer`, `M.toSymp ∉ S.hat`)
to a stabilizer `S`, producing a stabilizer of rank `S.rank + 1`. -/
def adjoin (S : StabCode ι) (M : Pauli ι) (hH : M.IsHermitian) (hN : M ∈ S.normalizer)
    (hnot : M.toSymp ∉ S.hat) (m : F2) : StabCode ι where
  toSubgroup :=
    { carrier := {P : Pauli ι | P ∈ S ∨ Pauli.signed m M * P ∈ S}
      one_mem' := Or.inl (one_mem S)
      mul_mem' := by
        have hMsq : Pauli.signed m M * Pauli.signed m M = 1 :=
          GenPauli.isHermitian_iff_mul_self.1 (isHermitian_signed hH)
        have hcomm : ∀ Q ∈ S, Commute Q (Pauli.signed m M) :=
          fun Q hQ => commute_signed_right (hN Q hQ)
        rintro P Q (hP | hP) (hQ | hQ)
        · exact Or.inl (mul_mem hP hQ)
        · right
          have heq : Pauli.signed m M * (P * Q) = P * (Pauli.signed m M * Q) := by
            rw [← mul_assoc, (hcomm P hP).symm.eq, mul_assoc]
          exact heq ▸ mul_mem hP hQ
        · right
          rw [← mul_assoc]
          exact mul_mem hP hQ
        · left
          have heq : (Pauli.signed m M * P) * (Pauli.signed m M * Q) = P * Q := by
            rw [← mul_assoc (Pauli.signed m M * P), (hcomm _ hP).eq, ← mul_assoc, hMsq, one_mul]
          exact heq ▸ mul_mem hP hQ
      inv_mem' := by
        have hMinv : (Pauli.signed m M)⁻¹ = Pauli.signed m M := isHermitian_signed hH
        have hMsq : Pauli.signed m M * Pauli.signed m M = 1 :=
          GenPauli.isHermitian_iff_mul_self.1 (isHermitian_signed hH)
        have hcomm : ∀ Q ∈ S, Commute Q (Pauli.signed m M) :=
          fun Q hQ => commute_signed_right (hN Q hQ)
        rintro P (hP | hP)
        · exact Or.inl (inv_mem hP)
        · right
          have hPcomm : Pauli.signed m M * P = P * Pauli.signed m M := by
            calc Pauli.signed m M * P
                = (Pauli.signed m M * P) * (Pauli.signed m M * Pauli.signed m M) := by
                  rw [hMsq, mul_one]
              _ = ((Pauli.signed m M * P) * Pauli.signed m M) * Pauli.signed m M := by
                  rw [← mul_assoc]
              _ = (Pauli.signed m M * (Pauli.signed m M * P)) * Pauli.signed m M := by
                  rw [(hcomm _ hP).eq]
              _ = P * Pauli.signed m M := by rw [← mul_assoc, hMsq, one_mul]
          have hinv : Pauli.signed m M * P⁻¹ = (Pauli.signed m M * P)⁻¹ := by
            rw [hPcomm, _root_.mul_inv_rev, hMinv]
          rw [hinv]
          exact inv_mem hP }
  neg_one_notMem' := by
    rintro (h1 | h2)
    · exact S.neg_one_notMem h1
    · apply hnot
      have hsymp : (Pauli.signed m M * (-1 : Pauli ι)).toSymp = M.toSymp := by
        rw [GenPauli.toSymp_mul, Pauli.toSymp_signed, GenPauli.toSymp_neg, GenPauli.toSymp_one,
          add_zero]
      exact hsymp ▸ toSymp_mem_hat h2

/-- Characterization of membership in `S.adjoin`. -/
theorem mem_adjoin_iff {S : StabCode ι} {M : Pauli ι} {hH : M.IsHermitian}
    {hN : M ∈ S.normalizer} {hnot : M.toSymp ∉ S.hat} {m : F2} {P : Pauli ι} :
    P ∈ S.adjoin M hH hN hnot m ↔ P ∈ S ∨ Pauli.signed m M * P ∈ S :=
  Iff.rfl

/-- `S` is contained in `S.adjoin M ... m`. -/
theorem le_adjoin (S : StabCode ι) (M : Pauli ι) (hH : M.IsHermitian)
    (hN : M ∈ S.normalizer) (hnot : M.toSymp ∉ S.hat) (m : F2) :
    S ≤ S.adjoin M hH hN hnot m :=
  fun _ hP => Or.inl hP

/-- The adjoined signed operator `(-1)^m M` belongs to `S.adjoin M ... m`. -/
theorem signed_mem_adjoin (S : StabCode ι) (M : Pauli ι) (hH : M.IsHermitian)
    (hN : M ∈ S.normalizer) (hnot : M.toSymp ∉ S.hat) (m : F2) :
    Pauli.signed m M ∈ S.adjoin M hH hN hnot m := by
  right
  rw [GenPauli.isHermitian_iff_mul_self.1 (isHermitian_signed hH)]
  exact one_mem S

/-- `S.adjoin` coincides with the subgroup generated by `S` and `(-1)^m M`. -/
theorem adjoin_toSubgroup_eq_closure (S : StabCode ι) (M : Pauli ι) (hH : M.IsHermitian)
    (hN : M ∈ S.normalizer) (hnot : M.toSymp ∉ S.hat) (m : F2) :
    (S.adjoin M hH hN hnot m).toSubgroup =
      Subgroup.closure (insert (Pauli.signed m M) (S : Set (Pauli ι))) := by
  have hMsq : Pauli.signed m M * Pauli.signed m M = 1 :=
    GenPauli.isHermitian_iff_mul_self.1 (isHermitian_signed hH)
  refine le_antisymm ?_ ?_
  · rintro P (hP | hP)
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hP)
    · have h1 : Pauli.signed m M ∈
          Subgroup.closure (insert (Pauli.signed m M) (S : Set (Pauli ι))) :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have h2 : Pauli.signed m M * P ∈
          Subgroup.closure (insert (Pauli.signed m M) (S : Set (Pauli ι))) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ hP)
      have heq : Pauli.signed m M * (Pauli.signed m M * P) = P := by
        rw [← mul_assoc, hMsq, one_mul]
      exact heq ▸ mul_mem h1 h2
  · rw [Subgroup.closure_le]
    rintro P (rfl | hP)
    · exact signed_mem_adjoin S M hH hN hnot m
    · exact le_adjoin S M hH hN hnot m hP

/-- The symplectic subspace of `S.adjoin` is `S.hat ⊔ F2 · M.toSymp`. -/
theorem hat_adjoin (S : StabCode ι) (M : Pauli ι) (hH : M.IsHermitian)
    (hN : M ∈ S.normalizer) (hnot : M.toSymp ∉ S.hat) (m : F2) :
    (S.adjoin M hH hN hnot m).hat = S.hat ⊔ Submodule.span F2 {M.toSymp} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨P, hP | hP, rfl⟩
    · exact Submodule.mem_sup_left (toSymp_mem_hat hP)
    · have hv : P.toSymp = (Pauli.signed m M * P).toSymp + M.toSymp := by
        rw [GenPauli.toSymp_mul, Pauli.toSymp_signed, add_comm M.toSymp P.toSymp, add_assoc,
          F2.vec_add_self, add_zero]
      rw [hv]
      exact Submodule.add_mem_sup (toSymp_mem_hat hP) (Submodule.subset_span rfl)
  · refine sup_le (hat_mono (le_adjoin S M hH hN hnot m)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨Pauli.signed m M, signed_mem_adjoin S M hH hN hnot m, Pauli.toSymp_signed m M⟩

/-- Adjoining an independent commuting logical operator increases stabilizer rank by `1`. -/
theorem rank_adjoin (S : StabCode ι) (M : Pauli ι) (hH : M.IsHermitian)
    (hN : M ∈ S.normalizer) (hnot : M.toSymp ∉ S.hat) (m : F2) :
    (S.adjoin M hH hN hnot m).rank = S.rank + 1 := by
  have hne : M.toSymp ≠ 0 := fun h0 => hnot (h0 ▸ S.hat.zero_mem)
  have hinf : S.hat ⊓ Submodule.span F2 {M.toSymp} = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨hvS, hvM⟩ := Submodule.mem_inf.1 hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hvM
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · simp
    · rw [one_smul] at hvS
      exact absurd hvS hnot
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S.hat (Submodule.span F2 {M.toSymp})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne] at hdim
  rw [rank, hat_adjoin, hdim, rank]

/-- Adjoining an independent commuting logical operator reduces `numLogical` by `1`. -/
theorem numLogical_adjoin (S : StabCode ι) (M : Pauli ι) (hH : M.IsHermitian)
    (hN : M ∈ S.normalizer) (hnot : M.toSymp ∉ S.hat) (m : F2) :
    (S.adjoin M hH hN hnot m).numLogical = S.numLogical - 1 := by
  have h1 := (S.adjoin M hH hN hnot m).rank_add_numLogical
  have h2 := S.rank_add_numLogical
  rw [rank_adjoin] at h1
  omega

/-- Measuring `M` with outcome `m` maps `S.codeSpace` into `(S.adjoin ... m).codeSpace`. -/
theorem measProj_mulVec_mem_adjoin [DecidableEq ι] (S : StabCode ι) (M : Pauli ι)
    (hH : M.IsHermitian) (hN : M ∈ S.normalizer) (hnot : M.toSymp ∉ S.hat) (m : F2)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    Pauli.measProj M m *ᵥ ψ ∈ (S.adjoin M hH hN hnot m).codeSpace := by
  have hsub : (S.adjoin M hH hN hnot m).toSubgroup = Pauli.measureSubgroup S.toSubgroup M m := by
    rw [adjoin_toSubgroup_eq_closure, Pauli.measureSubgroup]
    with_reducible congr 1
    ext Q
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_toSubgroup]
    constructor
    · rintro (rfl | hQ)
      · exact Or.inl rfl
      · exact Or.inr ⟨hQ, hN Q hQ⟩
    · rintro (rfl | ⟨hQ, _⟩)
      · exact Or.inl rfl
      · exact Or.inr hQ
  change Pauli.measProj M m *ᵥ ψ ∈
    Pauli.fixedSpace ((S.adjoin M hH hN hnot m).toSubgroup : Set (Pauli ι))
  rw [hsub]
  exact Pauli.measProj_mulVec_mem hH m hψ

/-- The measurement projector `Pauli.measProj M m` maps `S.codeSpace` surjectively onto
`(S.adjoin M hH hN hnot m).codeSpace`. -/
theorem map_measProj_codeSpace_adjoin [DecidableEq ι] (S : StabCode ι) (M : Pauli ι)
    (hH : M.IsHermitian) (hN : M ∈ S.normalizer) (hnot : M.toSymp ∉ S.hat) (m : F2) :
    S.codeSpace.map (Pauli.measProj M m).mulVecLin = (S.adjoin M hH hN hnot m).codeSpace := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact measProj_mulVec_mem_adjoin S M hH hN hnot m hψ
  · intro χ hχ
    refine ⟨χ, codeSpace_anti (le_adjoin S M hH hN hnot m) hχ, ?_⟩
    exact Pauli.measProj_mulVec_of_mem (signed_mem_adjoin S M hH hN hnot m) hχ

end Adjoin

end StabCode

namespace LatticeSurgery

/-! ### Part 1: General Algebraic Stabilizer Merge & Split -/

section TwoBlock

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Joint two-block Pauli operator `L₁ ⊗ L₂` on `ι₁ ⊕ ι₂`. -/
def blockPauli (L₁ : Pauli ι₁) (L₂ : Pauli ι₂) : Pauli (ι₁ ⊕ ι₂) :=
  GenPauli.tensor (L₁, L₂)

@[simp] theorem blockPauli_one_one : (blockPauli (1 : Pauli ι₁) (1 : Pauli ι₂)) = 1 :=
  map_one GenPauli.tensor

theorem blockPauli_mul (P₁ Q₁ : Pauli ι₁) (P₂ Q₂ : Pauli ι₂) :
    blockPauli (P₁ * Q₁) (P₂ * Q₂) = blockPauli P₁ P₂ * blockPauli Q₁ Q₂ :=
  map_mul GenPauli.tensor (P₁, P₂) (Q₁, Q₂)

theorem blockPauli_isHermitian {L₁ : Pauli ι₁} {L₂ : Pauli ι₂}
    (h₁ : L₁.IsHermitian) (h₂ : L₂.IsHermitian) : (blockPauli L₁ L₂).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, ← blockPauli_mul,
    GenPauli.isHermitian_iff_mul_self.1 h₁, GenPauli.isHermitian_iff_mul_self.1 h₂,
    blockPauli_one_one]

theorem blockPauli_mem_normalizer_sumBlock {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}
    {L₁ : Pauli ι₁} {L₂ : Pauli ι₂} (h₁ : L₁ ∈ S₁.normalizer) (h₂ : L₂ ∈ S₂.normalizer) :
    blockPauli L₁ L₂ ∈ (StabCode.sumBlock S₁ S₂).normalizer :=
  StabCode.tensor_mem_normalizer_sumBlock h₁ h₂

/-- A joint operator `L₁ ⊗ L₂` is nontrivial modulo `S₁ ⊕ S₂` whenever either factor is
nontrivial modulo its block stabilizer. -/
theorem blockPauli_toSymp_notMem_hat_sumBlock {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}
    {L₁ : Pauli ι₁} {L₂ : Pauli ι₂} (h : L₁.toSymp ∉ S₁.hat ∨ L₂.toSymp ∉ S₂.hat) :
    (blockPauli L₁ L₂).toSymp ∉ (StabCode.sumBlock S₁ S₂).hat := by
  rw [StabCode.mem_hat_sumBlock, blockPauli, GenPauli.toSymp_tensor, Symp.fst_sumElim,
    Symp.snd_sumElim]
  rintro ⟨h1, h2⟩
  exact h.elim (fun hn => hn h1) (fun hn => hn h2)

/-- The **merged stabilizer code** obtained by measuring a Hermitian joint logical Pauli operator
`M ∈ N(S₁ ⊕ S₂)` (`M.toSymp ∉ (S₁ ⊕ S₂).hat`) with outcome `m : F2` on `S₁ ⊕ S₂`. -/
def mergeStab (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (M : Pauli (ι₁ ⊕ ι₂))
    (hH : M.IsHermitian) (hN : M ∈ (StabCode.sumBlock S₁ S₂).normalizer)
    (hnot : M.toSymp ∉ (StabCode.sumBlock S₁ S₂).hat) (m : F2) : StabCode (ι₁ ⊕ ι₂) :=
  (StabCode.sumBlock S₁ S₂).adjoin M hH hN hnot m

/-- The unmerged two-block stabilizer is contained in `mergeStab`. -/
theorem sumBlock_le_mergeStab (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (M : Pauli (ι₁ ⊕ ι₂))
    (hH : M.IsHermitian) (hN : M ∈ (StabCode.sumBlock S₁ S₂).normalizer)
    (hnot : M.toSymp ∉ (StabCode.sumBlock S₁ S₂).hat) (m : F2) :
    StabCode.sumBlock S₁ S₂ ≤ mergeStab S₁ S₂ M hH hN hnot m :=
  StabCode.le_adjoin _ M hH hN hnot m

/-- The measured signed seam operator `(-1)^m M` belongs to `mergeStab`. -/
theorem signed_mem_mergeStab (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (M : Pauli (ι₁ ⊕ ι₂))
    (hH : M.IsHermitian) (hN : M ∈ (StabCode.sumBlock S₁ S₂).normalizer)
    (hnot : M.toSymp ∉ (StabCode.sumBlock S₁ S₂).hat) (m : F2) :
    Pauli.signed m M ∈ mergeStab S₁ S₂ M hH hN hnot m :=
  StabCode.signed_mem_adjoin _ M hH hN hnot m

/-- The rank of the merged stabilizer is `S₁.rank + S₂.rank + 1`. -/
theorem rank_mergeStab (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (M : Pauli (ι₁ ⊕ ι₂))
    (hH : M.IsHermitian) (hN : M ∈ (StabCode.sumBlock S₁ S₂).normalizer)
    (hnot : M.toSymp ∉ (StabCode.sumBlock S₁ S₂).hat) (m : F2) :
    (mergeStab S₁ S₂ M hH hN hnot m).rank = S₁.rank + S₂.rank + 1 := by
  rw [mergeStab, StabCode.rank_adjoin, StabCode.rank_sumBlock]

/-- Merging two stabilizer blocks reduces the total number of encoded logical qubits by `1`:
`k_merged = k₁ + k₂ - 1`. -/
theorem numLogical_mergeStab (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (M : Pauli (ι₁ ⊕ ι₂))
    (hH : M.IsHermitian) (hN : M ∈ (StabCode.sumBlock S₁ S₂).normalizer)
    (hnot : M.toSymp ∉ (StabCode.sumBlock S₁ S₂).hat) (m : F2) :
    (mergeStab S₁ S₂ M hH hN hnot m).numLogical = S₁.numLogical + S₂.numLogical - 1 := by
  rw [mergeStab, StabCode.numLogical_adjoin, StabCode.numLogical_sumBlock]

/-- Applying `Pauli.measProj M m` maps `(sumBlock S₁ S₂).codeSpace` into
`(mergeStab S₁ S₂ M hH hN hnot m).codeSpace`. -/
theorem measProj_maps_to_mergeStab [DecidableEq ι₁] [DecidableEq ι₂]
    (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (M : Pauli (ι₁ ⊕ ι₂))
    (hH : M.IsHermitian) (hN : M ∈ (StabCode.sumBlock S₁ S₂).normalizer)
    (hnot : M.toSymp ∉ (StabCode.sumBlock S₁ S₂).hat) (m : F2)
    {ψ : (ι₁ ⊕ ι₂ → F2) → ℂ} (hψ : ψ ∈ (StabCode.sumBlock S₁ S₂).codeSpace) :
    Pauli.measProj M m *ᵥ ψ ∈ (mergeStab S₁ S₂ M hH hN hnot m).codeSpace :=
  StabCode.measProj_mulVec_mem_adjoin _ M hH hN hnot m hψ

/-- The merge projection maps `(sumBlock S₁ S₂).codeSpace` surjectively onto
`(mergeStab S₁ S₂ M hH hN hnot m).codeSpace`. -/
theorem map_measProj_codeSpace_sumBlock [DecidableEq ι₁] [DecidableEq ι₂]
    (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (M : Pauli (ι₁ ⊕ ι₂))
    (hH : M.IsHermitian) (hN : M ∈ (StabCode.sumBlock S₁ S₂).normalizer)
    (hnot : M.toSymp ∉ (StabCode.sumBlock S₁ S₂).hat) (m : F2) :
    (StabCode.sumBlock S₁ S₂).codeSpace.map (Pauli.measProj M m).mulVecLin =
      (mergeStab S₁ S₂ M hH hN hnot m).codeSpace :=
  StabCode.map_measProj_codeSpace_adjoin _ M hH hN hnot m

/-- **Lattice-surgery split**: dropping the seam stabilizer `(-1)^m M` embeds the merged code
space directly inside `(sumBlock S₁ S₂).codeSpace`, preserving any entangled logical state
prepared during the merge. -/
theorem mergeStab_codeSpace_le_sumBlock [DecidableEq ι₁] [DecidableEq ι₂]
    (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (M : Pauli (ι₁ ⊕ ι₂))
    (hH : M.IsHermitian) (hN : M ∈ (StabCode.sumBlock S₁ S₂).normalizer)
    (hnot : M.toSymp ∉ (StabCode.sumBlock S₁ S₂).hat) (m : F2) :
    (mergeStab S₁ S₂ M hH hN hnot m).codeSpace ≤ (StabCode.sumBlock S₁ S₂).codeSpace :=
  StabCode.codeSpace_anti (sumBlock_le_mergeStab S₁ S₂ M hH hN hnot m)

/-- Tensor product of two state vectors `ψ₁` on `ι₁` and `ψ₂` on `ι₂`, yielding a state vector on
the two-block register `ι₁ ⊕ ι₂`. -/
def tensorSum {ι₁ ι₂ : Type*} (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    (ι₁ ⊕ ι₂ → F2) → ℂ :=
  fun s => ψ₁ (s ∘ Sum.inl) * ψ₂ (s ∘ Sum.inr)

omit [Fintype ι₁] [Fintype ι₂] in
theorem tensorSum_add_left (ψ₁ ψ₁' : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    tensorSum (ψ₁ + ψ₁') ψ₂ = tensorSum ψ₁ ψ₂ + tensorSum ψ₁' ψ₂ := by
  ext s; simp [tensorSum, add_mul]

omit [Fintype ι₁] [Fintype ι₂] in
theorem tensorSum_add_right (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ ψ₂' : (ι₂ → F2) → ℂ) :
    tensorSum ψ₁ (ψ₂ + ψ₂') = tensorSum ψ₁ ψ₂ + tensorSum ψ₁ ψ₂' := by
  ext s; simp [tensorSum, mul_add]

omit [Fintype ι₁] [Fintype ι₂] in
theorem tensorSum_smul_left (c : ℂ) (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    tensorSum (c • ψ₁) ψ₂ = c • tensorSum ψ₁ ψ₂ := by
  ext s; simp [tensorSum, mul_assoc]

omit [Fintype ι₁] [Fintype ι₂] in
theorem tensorSum_smul_right (c : ℂ) (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    tensorSum ψ₁ (c • ψ₂) = c • tensorSum ψ₁ ψ₂ := by
  ext s; simp [tensorSum]; ring

/-- Inner product of two-block product states factors across `ι₁ ⊕ ι₂`. -/
theorem star_tensorSum_dotProduct [DecidableEq ι₁] [DecidableEq ι₂]
    (ψ₁ ψ₁' : (ι₁ → F2) → ℂ) (ψ₂ ψ₂' : (ι₂ → F2) → ℂ) :
    star (tensorSum ψ₁ ψ₂) ⬝ᵥ tensorSum ψ₁' ψ₂' =
      (star ψ₁ ⬝ᵥ ψ₁') * (star ψ₂ ⬝ᵥ ψ₂') := by
  calc star (tensorSum ψ₁ ψ₂) ⬝ᵥ tensorSum ψ₁' ψ₂'
      = ∑ s : ι₁ ⊕ ι₂ → F2,
          (star (ψ₁ (s ∘ Sum.inl)) * ψ₁' (s ∘ Sum.inl)) *
            (star (ψ₂ (s ∘ Sum.inr)) * ψ₂' (s ∘ Sum.inr)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Pi.star_apply, tensorSum, star_mul']
          ring
    _ = ∑ p : (ι₁ → F2) × (ι₂ → F2),
          (star (ψ₁ p.1) * ψ₁' p.1) * (star (ψ₂ p.2) * ψ₂' p.2) :=
          Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι₁ ι₂ F2) _ _ fun _ => rfl
    _ = ∑ x : ι₁ → F2, ∑ y : ι₂ → F2,
          (star (ψ₁ x) * ψ₁' x) * (star (ψ₂ y) * ψ₂' y) :=
          Fintype.sum_prod_type _
    _ = (star ψ₁ ⬝ᵥ ψ₁') * (star ψ₂ ⬝ᵥ ψ₂') := by
          rw [← Finset.sum_mul_sum]
          rfl

/-- `blockPauli P₁ P₂` acts factorwise on `tensorSum ψ₁ ψ₂`. -/
theorem toMatrix_blockPauli_mulVec_tensorSum [DecidableEq ι₁] [DecidableEq ι₂]
    (P₁ : Pauli ι₁) (P₂ : Pauli ι₂) (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    Pauli.toMatrix (blockPauli P₁ P₂) *ᵥ tensorSum ψ₁ ψ₂ =
      tensorSum (Pauli.toMatrix P₁ *ᵥ ψ₁) (Pauli.toMatrix P₂ *ᵥ ψ₂) := by
  ext t
  simp only [Matrix.mulVec, dotProduct, tensorSum]
  have hL :
      (∑ s : ι₁ ⊕ ι₂ → F2,
        Pauli.toMatrix (blockPauli P₁ P₂) t s * (ψ₁ (s ∘ Sum.inl) * ψ₂ (s ∘ Sum.inr))) =
      ∑ p : (ι₁ → F2) × (ι₂ → F2),
        (Pauli.toMatrix P₁ (t ∘ Sum.inl) p.1 * ψ₁ p.1) *
          (Pauli.toMatrix P₂ (t ∘ Sum.inr) p.2 * ψ₂ p.2) := by
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι₁ ι₂ F2) _ _ fun s => ?_
    change Pauli.toMatrix (blockPauli P₁ P₂) t s * (ψ₁ (s ∘ Sum.inl) * ψ₂ (s ∘ Sum.inr)) =
      (Pauli.toMatrix P₁ (t ∘ Sum.inl) (s ∘ Sum.inl) * ψ₁ (s ∘ Sum.inl)) *
        (Pauli.toMatrix P₂ (t ∘ Sum.inr) (s ∘ Sum.inr) * ψ₂ (s ∘ Sum.inr))
    have hmat : Pauli.toMatrix (blockPauli P₁ P₂) t s =
        Pauli.toMatrix P₁ (t ∘ Sum.inl) (s ∘ Sum.inl) *
          Pauli.toMatrix P₂ (t ∘ Sum.inr) (s ∘ Sum.inr) := by
      have h := congrFun (congrFun
        (GenPauli.toMatrix_tensor Pauli.phaseChar (P₁, P₂)) t) s
      simpa [blockPauli, Pauli.toMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Equiv.sumArrowEquivProdArrow] using h
    rw [hmat]
    ring
  rw [hL, Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]

/-- The tensor product of codewords of `S₁` and `S₂` belongs to `(sumBlock S₁ S₂).codeSpace`. -/
theorem tensorSum_mem_codeSpace_sumBlock [DecidableEq ι₁] [DecidableEq ι₂]
    {S₁ : StabCode ι₁} {S₂ : StabCode ι₂} {ψ₁ : (ι₁ → F2) → ℂ} {ψ₂ : (ι₂ → F2) → ℂ}
    (h₁ : ψ₁ ∈ S₁.codeSpace) (h₂ : ψ₂ ∈ S₂.codeSpace) :
    tensorSum ψ₁ ψ₂ ∈ (StabCode.sumBlock S₁ S₂).codeSpace := by
  intro P hP
  obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := StabCode.mem_sumBlock.1 hP
  change Pauli.toMatrix (blockPauli P₁ P₂) *ᵥ tensorSum ψ₁ ψ₂ = tensorSum ψ₁ ψ₂
  rw [toMatrix_blockPauli_mulVec_tensorSum, h₁ P₁ hP₁, h₂ P₂ hP₂]

end TwoBlock

/-! ### Encoded logical qubit blocks and exact `ZZ` / `XX` merges -/

/-- A stabilizer code equipped with a single encoded logical qubit: anticommuting Hermitian
logical Pauli operators `logX`, `logZ ∈ N(code)` and a normalized encoded `|0̄⟩` state in
`code.codeSpace` fixed by `logZ`. -/
structure LogicalBlock (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The underlying stabilizer code. -/
  code : StabCode ι
  /-- Logical Pauli `X̄` operator. -/
  logX : Pauli ι
  /-- Logical Pauli `Z̄` operator. -/
  logZ : Pauli ι
  /-- `X̄` is Hermitian. -/
  isHermitian_logX : logX.IsHermitian
  /-- `Z̄` is Hermitian. -/
  isHermitian_logZ : logZ.IsHermitian
  /-- `X̄` lies in the normalizer of `code`. -/
  logX_mem_normalizer : logX ∈ code.normalizer
  /-- `Z̄` lies in the normalizer of `code`. -/
  logZ_mem_normalizer : logZ ∈ code.normalizer
  /-- `Z̄` and `X̄` anticommute: `Z̄ X̄ = -X̄ Z̄`. -/
  anticommute : logZ * logX = -(logX * logZ)
  /-- Normalized encoded `|0̄⟩` state. -/
  ket0 : (ι → F2) → ℂ
  /-- `|0̄⟩` lies in the code space. -/
  ket0_mem_codeSpace : ket0 ∈ code.codeSpace
  /-- `|0̄⟩` is a `+1`-eigenstate of `Z̄`. -/
  logZ_ket0 : Pauli.toMatrix logZ *ᵥ ket0 = ket0
  /-- `|0̄⟩` has unit squared norm. -/
  norm_ket0 : star ket0 ⬝ᵥ ket0 = 1

namespace LogicalBlock

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LogicalBlock ι)

/-- Encoded computational basis states `|0̄⟩` and `|1̄⟩ = X̄ |0̄⟩`. -/
noncomputable def ket (a : F2) : (ι → F2) → ℂ :=
  if a = 0 then B.ket0 else Pauli.toMatrix B.logX *ᵥ B.ket0

@[simp] theorem ket_zero : B.ket 0 = B.ket0 := rfl

@[simp] theorem ket_one : B.ket 1 = Pauli.toMatrix B.logX *ᵥ B.ket0 := rfl

/-- Encoded `X`-basis states `|+̄_a⟩ = (|0̄⟩ + (-1)^a |1̄⟩) / √2`. -/
noncomputable def ketX (a : F2) : (ι → F2) → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (B.ket 0 + ((-1 : ℂ) ^ a.val) • B.ket 1)

/-- Encoded `|+̄⟩ = (|0̄⟩ + |1̄⟩) / √2`. -/
noncomputable def ketPlus : (ι → F2) → ℂ := B.ketX 0

theorem ketPlus_eq : B.ketPlus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (B.ket 0 + B.ket 1) := by
  simp [ketPlus, ketX]

/-- Encoded phase magic state `|θ̄⟩ = (|0̄⟩ + θ |1̄⟩) / √2`. -/
noncomputable def ketPhase (θ : ℂ) : (ι → F2) → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (B.ket 0 + θ • B.ket 1)

/-- Encoded `T`-gate magic state `|T̄⟩ = (|0̄⟩ + e^{iπ/4} |1̄⟩) / √2`. -/
noncomputable def ketT : (ι → F2) → ℂ :=
  B.ketPhase (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))

/-- Encoded `S`-gate magic state `|Ȳ⟩ = (|0̄⟩ + i |1̄⟩) / √2`. -/
noncomputable def ketY : (ι → F2) → ℂ :=
  B.ketPhase Complex.I

/-- Logical phase gate `diag(1, θ)` on the encoded qubit: `Π_{Z̄,0} + θ Π_{Z̄,1}`. -/
noncomputable def logPhase (θ : ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Pauli.measProj B.logZ 0 + θ • Pauli.measProj B.logZ 1

/-- Logical Clifford phase gate `S̄ = diag(1, i)` on the encoded qubit. -/
noncomputable def logS : Matrix (ι → F2) (ι → F2) ℂ := B.logPhase Complex.I

/-- Logical non-Clifford `T̄ = diag(1, e^{iπ/4})` gate on the encoded qubit. -/
noncomputable def logT : Matrix (ι → F2) (ι → F2) ℂ :=
  B.logPhase (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))

theorem logX_mul_logX : B.logX * B.logX = 1 :=
  GenPauli.isHermitian_iff_mul_self.1 B.isHermitian_logX

theorem logZ_mul_logZ : B.logZ * B.logZ = 1 :=
  GenPauli.isHermitian_iff_mul_self.1 B.isHermitian_logZ

/-- `X̄` is nontrivial modulo the stabilizer `B.code`. -/
theorem logX_toSymp_notMem_hat : B.logX.toSymp ∉ B.code.hat := by
  intro h
  have hzd := StabCode.mem_normalizer_iff_toSymp.1 B.logZ_mem_normalizer
  have hform : Symp.form B.logX.toSymp B.logZ.toSymp = 0 :=
    Symp.mem_dual.1 hzd B.logX.toSymp h
  have hcomm : Commute B.logX B.logZ := Pauli.commute_iff.2 hform
  exact GenPauli.neg_ne_self (B.logX * B.logZ) (hcomm.symm.eq.symm.trans B.anticommute).symm

/-- `Z̄` is nontrivial modulo the stabilizer `B.code`. -/
theorem logZ_toSymp_notMem_hat : B.logZ.toSymp ∉ B.code.hat := by
  intro h
  have hxd := StabCode.mem_normalizer_iff_toSymp.1 B.logX_mem_normalizer
  have hform : Symp.form B.logZ.toSymp B.logX.toSymp = 0 :=
    Symp.mem_dual.1 hxd B.logZ.toSymp h
  have hcomm : Commute B.logZ B.logX := Pauli.commute_iff.2 hform
  exact GenPauli.neg_ne_self (B.logX * B.logZ) (hcomm.eq.symm.trans B.anticommute).symm

/-- Both computational basis states `|0̄⟩, |1̄⟩` lie in `B.code.codeSpace`. -/
theorem ket_mem_codeSpace (a : F2) : B.ket a ∈ B.code.codeSpace := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · exact B.ket0_mem_codeSpace
  · intro P hP
    rw [ket_one, Matrix.mulVec_mulVec, ← map_mul, B.logX_mem_normalizer P hP, map_mul,
      ← Matrix.mulVec_mulVec, B.ket0_mem_codeSpace P hP]

theorem ketX_mem_codeSpace (a : F2) : B.ketX a ∈ B.code.codeSpace :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ (B.ket_mem_codeSpace 0)
    (Submodule.smul_mem _ _ (B.ket_mem_codeSpace 1)))

theorem ketPlus_mem_codeSpace : B.ketPlus ∈ B.code.codeSpace :=
  B.ketX_mem_codeSpace 0

theorem ketPhase_mem_codeSpace (θ : ℂ) : B.ketPhase θ ∈ B.code.codeSpace :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ (B.ket_mem_codeSpace 0)
    (Submodule.smul_mem _ _ (B.ket_mem_codeSpace 1)))

theorem ketT_mem_codeSpace : B.ketT ∈ B.code.codeSpace :=
  B.ketPhase_mem_codeSpace _

theorem ketY_mem_codeSpace : B.ketY ∈ B.code.codeSpace :=
  B.ketPhase_mem_codeSpace _

/-- Logical `X̄` flips `|ā⟩ ↦ |a + 1⟩`. -/
theorem logX_mulVec_ket (a : F2) : Pauli.toMatrix B.logX *ᵥ B.ket a = B.ket (a + 1) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [ket]
  · simp only [ket, show (1 : F2) ≠ 0 by decide, ↓reduceIte, F2.add_self, Matrix.mulVec_mulVec,
      ← map_mul, B.logX_mul_logX, map_one, Matrix.one_mulVec]

/-- Logical `Z̄` acts diagonally on `|ā⟩` with eigenvalue `(-1)^a`. -/
theorem logZ_mulVec_ket (a : F2) :
    Pauli.toMatrix B.logZ *ᵥ B.ket a = ((-1 : ℂ) ^ a.val) • B.ket a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [ket, B.logZ_ket0]
  · simp only [ket, show (1 : F2) ≠ 0 by decide, ↓reduceIte, show (1 : F2).val = 1 from rfl,
      pow_one, neg_one_smul]
    rw [Matrix.mulVec_mulVec, ← map_mul, B.anticommute, Pauli.toMatrix_neg, map_mul,
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, B.logZ_ket0]

/-- Power action `X̄^m |ā⟩ = |a + m⟩`. -/
theorem logX_pow_mulVec_ket (m a : F2) :
    Pauli.toMatrix (B.logX ^ m.val) *ᵥ B.ket a = B.ket (a + m) := by
  rcases F2.eq_zero_or_eq_one m with rfl | rfl
  · simp
  · simpa [show (1 : F2).val = 1 from rfl] using B.logX_mulVec_ket a

/-- Power action `Z̄^m |ā⟩ = (-1)^{m a} |ā⟩`. -/
theorem logZ_pow_mulVec_ket (m a : F2) :
    Pauli.toMatrix (B.logZ ^ m.val) *ᵥ B.ket a = ((-1 : ℂ) ^ (m * a).val) • B.ket a := by
  rcases F2.eq_zero_or_eq_one m with rfl | rfl
  · simp
  · simpa [show (1 : F2).val = 1 from rfl] using B.logZ_mulVec_ket a

/-- The encoded computational basis states `|0̄⟩, |1̄⟩` are orthonormal. -/
theorem star_ket_dotProduct (a b : F2) :
    star (B.ket a) ⬝ᵥ B.ket b = if a = b then 1 else 0 := by
  have hZunit : (Pauli.toMatrix B.logZ)ᴴ * Pauli.toMatrix B.logZ = 1 :=
    Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup B.logZ)
  have hXunit : (Pauli.toMatrix B.logX)ᴴ * Pauli.toMatrix B.logX = 1 :=
    Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup B.logX)
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simpa using B.norm_ket0
  · simp only [show (0 : F2) ≠ 1 by decide, ↓reduceIte]
    have hneg : star (B.ket 0) ⬝ᵥ B.ket 1 = -(star (B.ket 0) ⬝ᵥ B.ket 1) := by
      calc star (B.ket 0) ⬝ᵥ B.ket 1
          = star (Pauli.toMatrix B.logZ *ᵥ B.ket 0) ⬝ᵥ (Pauli.toMatrix B.logZ *ᵥ B.ket 1) :=
            (Matrix.star_mulVec_dotProduct_mulVec_of_isometry hZunit _ _).symm
        _ = star (B.ket 0) ⬝ᵥ ((-1 : ℂ) • B.ket 1) := by
            rw [B.logZ_mulVec_ket 0, B.logZ_mulVec_ket 1]
            simp [show (1 : F2).val = 1 from rfl]
        _ = -(star (B.ket 0) ⬝ᵥ B.ket 1) := by rw [dotProduct_smul, neg_one_smul]
    exact CharZero.eq_neg_self_iff.1 hneg
  · simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte]
    have hneg : star (B.ket 1) ⬝ᵥ B.ket 0 = -(star (B.ket 1) ⬝ᵥ B.ket 0) := by
      calc star (B.ket 1) ⬝ᵥ B.ket 0
          = star (Pauli.toMatrix B.logZ *ᵥ B.ket 1) ⬝ᵥ (Pauli.toMatrix B.logZ *ᵥ B.ket 0) :=
            (Matrix.star_mulVec_dotProduct_mulVec_of_isometry hZunit _ _).symm
        _ = star ((-1 : ℂ) • B.ket 1) ⬝ᵥ B.ket 0 := by
            rw [B.logZ_mulVec_ket 0, B.logZ_mulVec_ket 1]
            simp [show (1 : F2).val = 1 from rfl]
        _ = -(star (B.ket 1) ⬝ᵥ B.ket 0) := by
            rw [star_smul, star_neg, star_one, smul_dotProduct, neg_one_smul]
    exact CharZero.eq_neg_self_iff.1 hneg
  · simp only [↓reduceIte, ket_one,
      Matrix.star_mulVec_dotProduct_mulVec_of_isometry hXunit, B.norm_ket0]

/-- Logical `X̄` acts diagonally on `|+̄_a⟩` with eigenvalue `(-1)^a`. -/
theorem logX_mulVec_ketX (a : F2) :
    Pauli.toMatrix B.logX *ᵥ B.ketX a = ((-1 : ℂ) ^ a.val) • B.ketX a := by
  simp only [ketX, Matrix.mulVec_smul, Matrix.mulVec_add, B.logX_mulVec_ket]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [F2.add_self, add_comm]
  · simp only [show (1 : F2).val = 1 from rfl, pow_one, zero_add, F2.add_self, neg_one_smul,
      smul_smul]
    ext x
    simp [Pi.add_apply, Pi.smul_apply]
    ring

/-- Logical `Z̄` flips `|+̄_a⟩ ↦ |+̄_{a + 1}⟩`. -/
theorem logZ_mulVec_ketX (a : F2) :
    Pauli.toMatrix B.logZ *ᵥ B.ketX a = B.ketX (a + 1) := by
  simp only [ketX, Matrix.mulVec_smul, Matrix.mulVec_add, B.logZ_mulVec_ket]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [show (1 : F2).val = 1 from rfl]
  · simp [show (1 : F2).val = 1 from rfl, F2.add_self]

private theorem star_inv_sqrt2_mul_self :
    star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem star_exp_pi_div_four_mul_self :
    star (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) *
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hconj : (starRingEnd ℂ) (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hconj, neg_add_cancel, Complex.exp_zero]

/-- The encoded `X`-basis states `|+̄_0⟩, |+̄_1⟩` are orthonormal. -/
theorem star_ketX_dotProduct (a b : F2) :
    star (B.ketX a) ⬝ᵥ B.ketX b = if a = b then 1 else 0 := by
  simp only [ketX, star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, smul_eq_mul, B.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide,
    show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
    star_pow, star_neg, star_one]
  have hfac :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
          (-1 : ℂ) ^ b.val * (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (-1 : ℂ) ^ a.val)) =
      (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
        (1 + (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val) := by ring
  rw [hfac, star_inv_sqrt2_mul_self]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl] <;>
    norm_num

/-- Every unit-modulus phase magic state `|θ̄⟩` is normalized. -/
theorem star_ketPhase_dotProduct {θ : ℂ} (hθ : star θ * θ = 1) :
    star (B.ketPhase θ) ⬝ᵥ B.ketPhase θ = 1 := by
  simp only [ketPhase, star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, smul_eq_mul, B.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide,
    show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
  have hfac :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) + θ * (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star θ)) =
      (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
        (1 + star θ * θ) := by ring
  rw [hfac, star_inv_sqrt2_mul_self, hθ]
  norm_num

theorem star_ketT_dotProduct : star B.ketT ⬝ᵥ B.ketT = 1 :=
  B.star_ketPhase_dotProduct star_exp_pi_div_four_mul_self

theorem star_ketY_dotProduct : star B.ketY ⬝ᵥ B.ketY = 1 :=
  B.star_ketPhase_dotProduct (by simp)

/-- Measurement of `X̄` on a computational basis state `|ā⟩` yields `|+̄_m⟩` with amplitude
`(-1)^{m a} / √2`. -/
theorem measProj_logX_mulVec_ket (m a : F2) :
    Pauli.measProj B.logX m *ᵥ B.ket a =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m * a).val) • B.ketX m := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ketX, smul_smul]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [Pauli.signed_zero, B.logX_mulVec_ket 0]
    simp [h2]
  · rw [Pauli.signed_zero, B.logX_mulVec_ket 1]
    simp only [F2.add_self, mul_one, show (0 : F2).val = 0 from rfl, pow_zero, mul_one, one_smul,
      h2]
    rw [add_comm]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, B.logX_mulVec_ket 0]
    simp [show (1 : F2).val = 1 from rfl, h2]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, B.logX_mulVec_ket 1]
    simp only [F2.add_self, mul_one, show (1 : F2).val = 1 from rfl, pow_one, mul_neg_one, neg_mul,
      h2, neg_one_smul]
    ext x
    simp [Pi.add_apply, Pi.smul_apply]
    ring

/-- Measurement of `Z̄` on a computational basis state `|ā⟩` projects onto `a = m`. -/
theorem measProj_logZ_mulVec_ket (m a : F2) :
    Pauli.measProj B.logZ m *ᵥ B.ket a = if a = m then B.ket a else 0 := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [Pauli.signed_zero, B.logZ_mulVec_ket 0]
    simp only [show (0 : F2).val = 0 from rfl, pow_zero, one_smul, ↓reduceIte,
      ← two_smul ℂ (B.ket 0), smul_smul]
    norm_num
  · rw [Pauli.signed_zero, B.logZ_mulVec_ket 1]
    simp [show (1 : F2).val = 1 from rfl, show (1 : F2) ≠ 0 by decide]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, B.logZ_mulVec_ket 0]
    simp [show (0 : F2) ≠ 1 by decide]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, B.logZ_mulVec_ket 1]
    simp only [show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul, neg_neg, ↓reduceIte,
      ← two_smul ℂ (B.ket 1), smul_smul]
    norm_num

/-- Action of the logical phase operator `logPhase θ` on computational basis states. -/
theorem logPhase_mulVec_ket (θ : ℂ) (a : F2) :
    B.logPhase θ *ᵥ B.ket a = (if a = 0 then (1 : ℂ) else θ) • B.ket a := by
  rw [logPhase, Matrix.add_mulVec, Matrix.smul_mulVec, B.measProj_logZ_mulVec_ket,
    B.measProj_logZ_mulVec_ket]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

/-- Action of `logS` on an encoded superposition `α |0̄⟩ + β |1̄⟩`. -/
theorem logS_mulVec_superpos (α β : ℂ) :
    B.logS *ᵥ (α • B.ket 0 + β • B.ket 1) = α • B.ket 0 + (Complex.I * β) • B.ket 1 := by
  rw [logS, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, B.logPhase_mulVec_ket,
    B.logPhase_mulVec_ket]
  simp [smul_smul, mul_comm]

/-- Action of `logT` on an encoded superposition `α |0̄⟩ + β |1̄⟩`. -/
theorem logT_mulVec_superpos (α β : ℂ) :
    B.logT *ᵥ (α • B.ket 0 + β • B.ket 1) =
      α • B.ket 0 + (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * β) • B.ket 1 := by
  rw [logT, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, B.logPhase_mulVec_ket,
    B.logPhase_mulVec_ket]
  simp [smul_smul, mul_comm]

private theorem measProj_isHermitian_of_isHermitian {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    (Pauli.measProj P b).IsHermitian := by
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  have hPb : (Pauli.signed b P).IsHermitian := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simpa using hP
    · rw [Pauli.signed_one, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
      exact GenPauli.isHermitian_iff_mul_self.1 hP
  rw [Pauli.measProj, Matrix.IsHermitian, Matrix.conjTranspose_smul, hhalf,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    (Pauli.isHermitian_toMatrix_iff.2 hPb).eq]

private theorem measProj_mul_self_of_isHermitian {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    Pauli.measProj P b * Pauli.measProj P b = Pauli.measProj P b := by
  have hPb : (Pauli.signed b P).IsHermitian := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simpa using hP
    · rw [Pauli.signed_one, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
      exact GenPauli.isHermitian_iff_mul_self.1 hP
  have hsq : Pauli.toMatrix (Pauli.signed b P) * Pauli.toMatrix (Pauli.signed b P) = 1 :=
    Pauli.toMatrix_mul_self_of_isHermitian hPb
  calc Pauli.measProj P b * Pauli.measProj P b
      = (1 / 2 : ℂ) • (1 + Pauli.toMatrix (Pauli.signed b P)) *
          ((1 / 2 : ℂ) • (1 + Pauli.toMatrix (Pauli.signed b P))) := rfl
    _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
          ((1 + Pauli.toMatrix (Pauli.signed b P)) * (1 + Pauli.toMatrix (Pauli.signed b P))) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
          ((2 : ℂ) • (1 + Pauli.toMatrix (Pauli.signed b P))) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hsq, two_smul]
        with_reducible congr 1
        abel
    _ = Pauli.measProj P b := by
        rw [smul_smul, Pauli.measProj]
        with_reducible congr 1
        norm_num

private theorem measProj_zero_mul_one {P : Pauli ι} (hP : P.IsHermitian) :
    Pauli.measProj P 0 * Pauli.measProj P 1 = 0 := by
  have hsq : Pauli.toMatrix P * Pauli.toMatrix P = 1 := Pauli.toMatrix_mul_self_of_isHermitian hP
  calc Pauli.measProj P 0 * Pauli.measProj P 1
      = (1 / 2 : ℂ) • (1 + Pauli.toMatrix P) * ((1 / 2 : ℂ) • (1 + -Pauli.toMatrix P)) := by
        simp [Pauli.measProj, Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg]
    _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
          ((1 + Pauli.toMatrix P) * (1 + -Pauli.toMatrix P)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • 0 :=
        congrArg (fun M => ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • M) (by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_neg, Matrix.mul_neg, Matrix.one_mul, hsq]
          abel)
    _ = 0 := smul_zero _

private theorem measProj_one_mul_zero {P : Pauli ι} (hP : P.IsHermitian) :
    Pauli.measProj P 1 * Pauli.measProj P 0 = 0 := by
  have hsq : Pauli.toMatrix P * Pauli.toMatrix P = 1 := Pauli.toMatrix_mul_self_of_isHermitian hP
  calc Pauli.measProj P 1 * Pauli.measProj P 0
      = (1 / 2 : ℂ) • (1 + -Pauli.toMatrix P) * ((1 / 2 : ℂ) • (1 + Pauli.toMatrix P)) := by
        simp [Pauli.measProj, Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg]
    _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
          ((1 + -Pauli.toMatrix P) * (1 + Pauli.toMatrix P)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • 0 :=
        congrArg (fun M => ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • M) (by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.neg_mul, Matrix.one_mul, hsq]
          abel)
    _ = 0 := smul_zero _

private theorem measProj_zero_add_one (P : Pauli ι) :
    Pauli.measProj P 0 + Pauli.measProj P 1 = 1 := by
  simp only [Pauli.measProj, Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg, ← smul_add]
  have hsum : (1 : Matrix (ι → F2) (ι → F2) ℂ) + Pauli.toMatrix P + (1 + -Pauli.toMatrix P) =
      (2 : ℂ) • 1 := by rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

/-- For any unit-modulus `θ`, `logPhase θ` is unitary on the full physical Hilbert space. -/
theorem logPhase_mem_unitaryGroup {θ : ℂ} (hθ : star θ * θ = 1) :
    B.logPhase θ ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, logPhase,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (measProj_isHermitian_of_isHermitian B.isHermitian_logZ 0).eq,
    (measProj_isHermitian_of_isHermitian B.isHermitian_logZ 1).eq,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    measProj_mul_self_of_isHermitian B.isHermitian_logZ 0,
    measProj_mul_self_of_isHermitian B.isHermitian_logZ 1,
    measProj_zero_mul_one B.isHermitian_logZ, measProj_one_mul_zero B.isHermitian_logZ,
    smul_zero, smul_zero, add_zero, zero_add, hθ, one_smul, measProj_zero_add_one]

/-- `logS` is unitary on the full physical Hilbert space. -/
theorem logS_mem_unitaryGroup : B.logS ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  B.logPhase_mem_unitaryGroup (by simp)

/-- `logT` is unitary on the full physical Hilbert space. -/
theorem logT_mem_unitaryGroup : B.logT ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  B.logPhase_mem_unitaryGroup star_exp_pi_div_four_mul_self

/-- `logPhase θ` preserves `B.code.codeSpace`. -/
theorem logPhase_maps_codeSpace (θ : ℂ) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ B.code.codeSpace) :
    B.logPhase θ *ᵥ ψ ∈ B.code.codeSpace := by
  intro P hP
  have hcommP : ∀ b : F2, Commute (Pauli.toMatrix P) (Pauli.measProj B.logZ b) := fun b => by
    have hcb : Commute (Pauli.toMatrix P) (Pauli.toMatrix (Pauli.signed b B.logZ)) :=
      GenPauli.toMatrix_commute Pauli.phaseChar
        ((GenPauli.commute_congr rfl (Pauli.toSymp_signed b B.logZ).symm).1
          (B.logZ_mem_normalizer P hP))
    simp only [Pauli.measProj, Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hcb.eq]
  rw [logPhase, Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_smul, (hcommP 0).eq,
    (hcommP 1).eq, ← Matrix.smul_mul, ← Matrix.add_mul, ← Matrix.mulVec_mulVec, hψ P hP]

/-- `logS` commutes with `Z̄` (`S̄ Z̄ S̄† = Z̄`). -/
theorem logS_conj_logZ : B.logS * Pauli.toMatrix B.logZ * B.logSᴴ = Pauli.toMatrix B.logZ := by
  have hcomm : Commute B.logS (Pauli.toMatrix B.logZ) := by
    have hc : ∀ b : F2, Commute (Pauli.measProj B.logZ b) (Pauli.toMatrix B.logZ) := fun b => by
      have hcb : Commute (Pauli.toMatrix (Pauli.signed b B.logZ)) (Pauli.toMatrix B.logZ) :=
        GenPauli.toMatrix_commute Pauli.phaseChar
          ((GenPauli.commute_congr (Pauli.toSymp_signed b B.logZ).symm rfl).1 (Commute.refl _))
      simp only [Pauli.measProj, Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hcb.eq]
    rw [logS, logPhase]
    simp only [Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, (hc 0).eq, (hc 1).eq]
  rw [hcomm.eq, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
    Unitary.mul_star_self_of_mem B.logS_mem_unitaryGroup, Matrix.mul_one]

/-- `logS` conjugates `X̄` to logical `Ȳ = i X̄ Z̄` (`S̄ X̄ S̄† = i X̄ Z̄`). -/
theorem logS_conj_logX :
    B.logS * Pauli.toMatrix B.logX * B.logSᴴ =
      Complex.I • Pauli.toMatrix (B.logX * B.logZ) := by
  have hZsq : Pauli.toMatrix B.logZ * Pauli.toMatrix B.logZ = 1 :=
    Pauli.toMatrix_mul_self_of_isHermitian B.isHermitian_logZ
  have hZX : Pauli.toMatrix B.logZ * Pauli.toMatrix B.logX =
      -(Pauli.toMatrix B.logX * Pauli.toMatrix B.logZ) := by
    rw [← map_mul, B.anticommute, Pauli.toMatrix_neg, map_mul]
  have hS : B.logS = ((1 + Complex.I) / 2 : ℂ) • 1 + ((1 - Complex.I) / 2 : ℂ) •
      Pauli.toMatrix B.logZ := by
    rw [logS, logPhase, Pauli.measProj, Pauli.measProj, Pauli.signed_zero, Pauli.signed_one,
      Pauli.toMatrix_neg]
    ext t s
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hSH : B.logSᴴ = ((1 - Complex.I) / 2 : ℂ) • 1 + ((1 + Complex.I) / 2 : ℂ) •
      Pauli.toMatrix B.logZ := by
    rw [hS, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (Pauli.isHermitian_toMatrix_iff.2 B.isHermitian_logZ).eq]
    have hc1 : star (((1 + Complex.I) / 2 : ℂ)) = (1 - Complex.I) / 2 := by
      simp [sub_eq_add_neg]
    have hc2 : star (((1 - Complex.I) / 2 : ℂ)) = (1 + Complex.I) / 2 := by
      simp [sub_eq_add_neg]
    rw [hc1, hc2]
  rw [hSH, hS, map_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hZX, Matrix.neg_mul, smul_neg, hZsq]
  ext t s
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring_nf

end Basic

/-! #### Constructors for `LogicalBlock` -/

/-- Build a `LogicalBlock` from any CSS code `C` equipped with `xLog ∈ C_Z^⊥` and `zLog ∈ C_X^⊥`
satisfying `xLog ⬝ᵥ zLog = 1`. -/
noncomputable def ofCSS {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)
    (xLog zLog : ι → F2) (hx : xLog ∈ C.C_Z.dual) (hz : zLog ∈ C.C_X.dual)
    (hdot : xLog ⬝ᵥ zLog = 1) : LogicalBlock ι where
  code := C.toStabCode
  logX := Pauli.ofX xLog
  logZ := Pauli.ofZ zLog
  isHermitian_logX := by
    rw [Pauli.isHermitian_iff_phase]
    simp
  isHermitian_logZ := by
    rw [Pauli.isHermitian_iff_phase]
    simp
  logX_mem_normalizer := CSSCode.ofX_mem_normalizer_toStabCode_iff.2 hx
  logZ_mem_normalizer := CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 hz
  anticommute := by
    rw [Pauli.mul_eq_neg_mul_iff, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofX, Symp.form_mk,
      zero_dotProduct, sub_zero, dotProduct_comm, hdot]
  ket0 := ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • C.cosetState 0
  ket0_mem_codeSpace := Submodule.smul_mem _ _ (C.cosetState_mem_codeSpace C.C_Z.dual.zero_mem)
  logZ_ket0 := by
    rw [Matrix.mulVec_smul, C.toMatrix_ofZ_mulVec_cosetState hz 0, dotProduct_zero,
      show (0 : F2).val = 0 from rfl, pow_zero, one_smul]
  norm_ket0 := by
    have hpos : 0 < Nat.card C.C_X :=
      Nat.card_pos_iff.2 ⟨⟨0, C.C_X.zero_mem⟩, inferInstance⟩
    have hnonneg : (0 : ℝ) ≤ (Nat.card C.C_X : ℝ) := by positivity
    have hne : (Nat.card C.C_X : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hnonneg, Complex.ofReal_natCast, C.star_cosetState_dotProduct_self 0,
      inv_mul_cancel₀ hne]

/-- For a CSS `LogicalBlock.ofCSS`, `|1̄⟩` is the normalized coset state `|xLog + C_X⟩`. -/
theorem ofCSS_ket_one {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)
    (xLog zLog : ι → F2) (hx : xLog ∈ C.C_Z.dual) (hz : zLog ∈ C.C_X.dual)
    (hdot : xLog ⬝ᵥ zLog = 1) :
    (ofCSS C xLog zLog hx hz hdot).ket 1 =
      ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • C.cosetState xLog := by
  simp [ket, ofCSS, Matrix.mulVec_smul, C.toMatrix_ofX_mulVec_cosetState]

/-- Build a `LogicalBlock` from any stabilizer code `S` equipped with a 1-qubit `LogicalFrame`
and an encoded `ZeroState`. -/
def ofLogicalFrame {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
    (L : S.LogicalFrame (Fin 1)) (z : L.ZeroState) : LogicalBlock ι where
  code := S
  logX := L.xbar 0
  logZ := L.zbar 0
  isHermitian_logX := L.isHermitian_xbar 0
  isHermitian_logZ := L.isHermitian_zbar 0
  logX_mem_normalizer := L.xbar_mem 0
  logZ_mem_normalizer := L.zbar_mem 0
  anticommute := L.zbar_mul_xbar 0
  ket0 := z.vec
  ket0_mem_codeSpace := z.mem_codeSpace
  logZ_ket0 := z.zbar_mulVec 0
  norm_ket0 := z.norm_eq

end LogicalBlock

/-! ### Exact `ZZ`-merge and `XX`-merge actions on arbitrary `LogicalBlock`s -/

section MergeActions

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable (B₁ : LogicalBlock ι₁) (B₂ : LogicalBlock ι₂)

/-- The joint logical `Z̄₁ ⊗ Z̄₂` operator on two blocks. -/
def zzOp : Pauli (ι₁ ⊕ ι₂) := blockPauli B₁.logZ B₂.logZ

/-- The joint logical `X̄₁ ⊗ X̄₂` operator on two blocks. -/
def xxOp : Pauli (ι₁ ⊕ ι₂) := blockPauli B₁.logX B₂.logX

theorem zzOp_isHermitian : (zzOp B₁ B₂).IsHermitian :=
  blockPauli_isHermitian B₁.isHermitian_logZ B₂.isHermitian_logZ

theorem xxOp_isHermitian : (xxOp B₁ B₂).IsHermitian :=
  blockPauli_isHermitian B₁.isHermitian_logX B₂.isHermitian_logX

theorem zzOp_mem_normalizer : zzOp B₁ B₂ ∈ (StabCode.sumBlock B₁.code B₂.code).normalizer :=
  blockPauli_mem_normalizer_sumBlock B₁.logZ_mem_normalizer B₂.logZ_mem_normalizer

theorem xxOp_mem_normalizer : xxOp B₁ B₂ ∈ (StabCode.sumBlock B₁.code B₂.code).normalizer :=
  blockPauli_mem_normalizer_sumBlock B₁.logX_mem_normalizer B₂.logX_mem_normalizer

theorem zzOp_toSymp_notMem_hat :
    (zzOp B₁ B₂).toSymp ∉ (StabCode.sumBlock B₁.code B₂.code).hat :=
  blockPauli_toSymp_notMem_hat_sumBlock (Or.inl B₁.logZ_toSymp_notMem_hat)

theorem xxOp_toSymp_notMem_hat :
    (xxOp B₁ B₂).toSymp ∉ (StabCode.sumBlock B₁.code B₂.code).hat :=
  blockPauli_toSymp_notMem_hat_sumBlock (Or.inl B₁.logX_toSymp_notMem_hat)

/-- **`ZZ`-merge action on computational basis states**: measuring `Z̄₁ ⊗ Z̄₂` with outcome `m : F2`
projects `|ā⟩₁ ⊗ |b̄⟩₂` onto the `a + b = m` parity sector. -/
theorem zzMerge_action_on_basis (m a b : F2) :
    Pauli.measProj (zzOp B₁ B₂) m *ᵥ tensorSum (B₁.ket a) (B₂.ket b) =
      if a + b = m then tensorSum (B₁.ket a) (B₂.ket b) else 0 := by
  have hZZ : Pauli.toMatrix (zzOp B₁ B₂) *ᵥ tensorSum (B₁.ket a) (B₂.ket b) =
      ((-1 : ℂ) ^ (a + b).val) • tensorSum (B₁.ket a) (B₂.ket b) := by
    rw [zzOp, toMatrix_blockPauli_mulVec_tensorSum, B₁.logZ_mulVec_ket, B₂.logZ_mulVec_ket,
      tensorSum_smul_left, tensorSum_smul_right, smul_smul]
    with_reducible congr 1
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [show (1 : F2).val = 1 from rfl, F2.add_self]
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
  all_goals
    simp only [Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, hZZ,
      add_zero, zero_add, F2.add_self, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, pow_zero, pow_one, one_smul, neg_one_smul, neg_neg,
      show (0 : F2) ≠ 1 by decide, show (1 : F2) ≠ 0 by decide, ↓reduceIte, add_neg_cancel,
      smul_zero]
  all_goals
    rw [← two_smul ℂ (tensorSum _ _), smul_smul]
    norm_num

/-- **Logical GHZ / fanout preparation via `ZZ`-merge**: measuring `Z̄₁ ⊗ Z̄₂` with outcome `m` on
`|ā⟩₁ ⊗ |+̄⟩₂` produces `(1/√2) |ā⟩₁ ⊗ |a + m⟩₂`. -/
theorem zzMerge_fanout (m a : F2) :
    Pauli.measProj (zzOp B₁ B₂) m *ᵥ tensorSum (B₁.ket a) B₂.ketPlus =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • tensorSum (B₁.ket a) (B₂.ket (a + m)) := by
  rw [LogicalBlock.ketPlus_eq, tensorSum_smul_right, tensorSum_add_right, Matrix.mulVec_smul,
    Matrix.mulVec_add, zzMerge_action_on_basis, zzMerge_action_on_basis]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [F2.add_self]

/-- `ZZ`-merge on an arbitrary logical superposition `α |0̄⟩₁ + β |1̄⟩₁` paired with `|+̄⟩₂`
prepares the entangled Bell/GHZ state `(α |0̄, m⟩ + β |1̄, 1 + m⟩) / √2`. -/
theorem zzMerge_fanout_superpos (m : F2) (α β : ℂ) :
    Pauli.measProj (zzOp B₁ B₂) m *ᵥ
        tensorSum (α • B₁.ket 0 + β • B₁.ket 1) B₂.ketPlus =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (α • tensorSum (B₁.ket 0) (B₂.ket m) + β • tensorSum (B₁.ket 1) (B₂.ket (1 + m))) := by
  rw [tensorSum_add_left, tensorSum_smul_left, tensorSum_smul_left, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, zzMerge_fanout, zzMerge_fanout, zero_add,
    smul_add, smul_comm, smul_comm ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ β]

/-- Each outcome `m : F2` of `ZZ`-merge fanout on `(α |0̄⟩₁ + β |1̄⟩₁) ⊗ |+̄⟩₂` occurs with exact
probability `1 / 2` (exact norm preservation up to `1 / √2`). -/
theorem zzMerge_fanout_prob (m : F2) (α β : ℂ) :
    let ψ₁ := α • B₁.ket 0 + β • B₁.ket 1
    let ψ_post := Pauli.measProj (zzOp B₁ B₂) m *ᵥ tensorSum ψ₁ B₂.ketPlus
    star ψ_post ⬝ᵥ ψ_post = (1 / 2 : ℂ) * (star ψ₁ ⬝ᵥ ψ₁) := by
  dsimp only
  rw [zzMerge_fanout_superpos]
  have hinv : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnorm₁ : star (α • B₁.ket 0 + β • B₁.ket 1) ⬝ᵥ (α • B₁.ket 0 + β • B₁.ket 1) =
      star α * α + star β * β := by
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, B₁.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
    ring
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hinv,
    hnorm₁]
  with_reducible congr 1
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, star_tensorSum_dotProduct, B₁.star_ket_dotProduct,
    B₂.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide, show (1 : F2) ≠ 0 by decide,
    ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero, mul_one]
  ring

/-- **`XX`-merge action on `X`-basis states**: measuring `X̄₁ ⊗ X̄₂` with outcome `m : F2` projects
`|+̄_a⟩₁ ⊗ |+̄_b⟩₂` onto the `a + b = m` parity sector. -/
theorem xxMerge_action_on_basis (m a b : F2) :
    Pauli.measProj (xxOp B₁ B₂) m *ᵥ tensorSum (B₁.ketX a) (B₂.ketX b) =
      if a + b = m then tensorSum (B₁.ketX a) (B₂.ketX b) else 0 := by
  have hXX : Pauli.toMatrix (xxOp B₁ B₂) *ᵥ tensorSum (B₁.ketX a) (B₂.ketX b) =
      ((-1 : ℂ) ^ (a + b).val) • tensorSum (B₁.ketX a) (B₂.ketX b) := by
    rw [xxOp, toMatrix_blockPauli_mulVec_tensorSum, B₁.logX_mulVec_ketX, B₂.logX_mulVec_ketX,
      tensorSum_smul_left, tensorSum_smul_right, smul_smul]
    with_reducible congr 1
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [show (1 : F2).val = 1 from rfl, F2.add_self]
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
  all_goals
    simp only [Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, hXX,
      add_zero, zero_add, F2.add_self, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, pow_zero, pow_one, one_smul, neg_one_smul, neg_neg,
      show (0 : F2) ≠ 1 by decide, show (1 : F2) ≠ 0 by decide, ↓reduceIte, add_neg_cancel,
      smul_zero]
  all_goals
    rw [← two_smul ℂ (tensorSum _ _), smul_smul]
    norm_num

/-- `XX`-merge action on computational basis states `|ā⟩₁ ⊗ |b̄⟩₂`. -/
theorem xxMerge_on_ket (m a b : F2) :
    Pauli.measProj (xxOp B₁ B₂) m *ᵥ tensorSum (B₁.ket a) (B₂.ket b) =
      (1 / 2 : ℂ) • (tensorSum (B₁.ket a) (B₂.ket b) +
        ((-1 : ℂ) ^ m.val) • tensorSum (B₁.ket (a + 1)) (B₂.ket (b + 1))) := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl
  · simp [Pauli.signed_zero, xxOp, toMatrix_blockPauli_mulVec_tensorSum,
      B₁.logX_mulVec_ket, B₂.logX_mulVec_ket]
  · simp [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, xxOp,
      toMatrix_blockPauli_mulVec_tensorSum, B₁.logX_mulVec_ket, B₂.logX_mulVec_ket,
      show (1 : F2).val = 1 from rfl]

/-- **Dual `X`-basis fanout via `XX`-merge**: measuring `X̄₁ ⊗ X̄₂` with outcome `m` on
`|0̄⟩₁ ⊗ |+̄_b⟩₂` produces `(1/√2) |+̄_{b + m}⟩₁ ⊗ |+̄_b⟩₂`. -/
theorem xxMerge_fanout (m b : F2) :
    Pauli.measProj (xxOp B₁ B₂) m *ᵥ tensorSum (B₁.ket 0) (B₂.ketX b) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • tensorSum (B₁.ketX (b + m)) (B₂.ketX b) := by
  have hket0 : B₁.ket 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (B₁.ketX 0 + B₁.ketX 1) := by
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    ext x
    simp only [LogicalBlock.ketX, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, pow_zero, pow_one]
    calc B₁.ket 0 x
        = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) * B₁.ket 0 x := by norm_num
      _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (B₁.ket 0 x + 1 * B₁.ket 1 x) +
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (B₁.ket 0 x + -1 * B₁.ket 1 x)) := by
          linear_combination -2 * B₁.ket 0 x * h2
  rw [hket0, tensorSum_smul_left, tensorSum_add_left, Matrix.mulVec_smul, Matrix.mulVec_add,
    xxMerge_action_on_basis, xxMerge_action_on_basis]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [F2.add_self]

/-- `XX`-merge on `|0̄⟩₁` paired with an arbitrary `X`-basis superposition
`α |+̄⟩₂ + β |-̄⟩₂` prepares the dual entangled state
`(α |+̄_m, +̄⟩ + β |+̄_{1 + m}, -̄⟩) / √2`. -/
theorem xxMerge_fanout_superpos (m : F2) (α β : ℂ) :
    Pauli.measProj (xxOp B₁ B₂) m *ᵥ
        tensorSum (B₁.ket 0) (α • B₂.ketX 0 + β • B₂.ketX 1) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (α • tensorSum (B₁.ketX m) (B₂.ketX 0) + β • tensorSum (B₁.ketX (1 + m)) (B₂.ketX 1)) := by
  rw [tensorSum_add_right, tensorSum_smul_right, tensorSum_smul_right, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, xxMerge_fanout, xxMerge_fanout, zero_add,
    smul_add, smul_comm, smul_comm ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ β]

end MergeActions

/-! ### Part 2: Exact 3-Block Lattice-Surgery Logical `CNOT` Protocol -/

section TriBlockCNOT

variable {ιC ιA ιT : Type*} [Fintype ιC] [DecidableEq ιC]
variable [Fintype ιA] [DecidableEq ιA] [Fintype ιT] [DecidableEq ιT]

/-- Three-block Pauli operator `P_C ⊗ P_A ⊗ P_T` on `(ιC ⊕ ιA) ⊕ ιT`. -/
def triBlockPauli (P_C : Pauli ιC) (P_A : Pauli ιA) (P_T : Pauli ιT) :
    Pauli ((ιC ⊕ ιA) ⊕ ιT) :=
  blockPauli (blockPauli P_C P_A) P_T

/-- Three-block tensor product state `ψ_C ⊗ ψ_A ⊗ ψ_T` on `(ιC ⊕ ιA) ⊕ ιT`. -/
def tensorTri (ψ_C : (ιC → F2) → ℂ) (ψ_A : (ιA → F2) → ℂ) (ψ_T : (ιT → F2) → ℂ) :
    ((ιC ⊕ ιA) ⊕ ιT → F2) → ℂ :=
  tensorSum (tensorSum ψ_C ψ_A) ψ_T

theorem toMatrix_triBlockPauli_mulVec_tensorTri
    (P_C : Pauli ιC) (P_A : Pauli ιA) (P_T : Pauli ιT)
    (ψ_C : (ιC → F2) → ℂ) (ψ_A : (ιA → F2) → ℂ) (ψ_T : (ιT → F2) → ℂ) :
    Pauli.toMatrix (triBlockPauli P_C P_A P_T) *ᵥ tensorTri ψ_C ψ_A ψ_T =
      tensorTri (Pauli.toMatrix P_C *ᵥ ψ_C) (Pauli.toMatrix P_A *ᵥ ψ_A)
        (Pauli.toMatrix P_T *ᵥ ψ_T) := by
  rw [triBlockPauli, tensorTri, toMatrix_blockPauli_mulVec_tensorSum,
    toMatrix_blockPauli_mulVec_tensorSum]
  rfl

theorem star_tensorTri_dotProduct
    (ψ_C ψ_C' : (ιC → F2) → ℂ) (ψ_A ψ_A' : (ιA → F2) → ℂ) (ψ_T ψ_T' : (ιT → F2) → ℂ) :
    star (tensorTri ψ_C ψ_A ψ_T) ⬝ᵥ tensorTri ψ_C' ψ_A' ψ_T' =
      (star ψ_C ⬝ᵥ ψ_C') * (star ψ_A ⬝ᵥ ψ_A') * (star ψ_T ⬝ᵥ ψ_T') := by
  rw [tensorTri, tensorTri, star_tensorSum_dotProduct, star_tensorSum_dotProduct]

/-- Step 1 operator of lattice-surgery CNOT: `Z̄_C ⊗ Z̄_A ⊗ I_T`. -/
def cnotZZ (BC : LogicalBlock ιC) (BA : LogicalBlock ιA) (ιT : Type*) [Fintype ιT] :
    Pauli ((ιC ⊕ ιA) ⊕ ιT) :=
  triBlockPauli BC.logZ BA.logZ 1

/-- Step 2 operator of lattice-surgery CNOT: `I_C ⊗ X̄_A ⊗ X̄_T`. -/
def cnotXX (ιC : Type*) [Fintype ιC] (BA : LogicalBlock ιA) (BT : LogicalBlock ιT) :
    Pauli ((ιC ⊕ ιA) ⊕ ιT) :=
  triBlockPauli 1 BA.logX BT.logX

/-- Step 3 operator of lattice-surgery CNOT: `I_C ⊗ Z̄_A ⊗ I_T`. -/
def cnotZA (ιC : Type*) [Fintype ιC] (BA : LogicalBlock ιA) (ιT : Type*) [Fintype ιT] :
    Pauli ((ιC ⊕ ιA) ⊕ ιT) :=
  triBlockPauli 1 BA.logZ 1

/-- Step 4 Pauli frame correction of lattice-surgery CNOT: `Z̄_C^{m₂} ⊗ I_A ⊗ X̄_T^{m₁ + m₃}`. -/
def cnotCorr (BC : LogicalBlock ιC) (ιA : Type*) [Fintype ιA] (BT : LogicalBlock ιT)
    (m₁ m₂ m₃ : F2) : Pauli ((ιC ⊕ ιA) ⊕ ιT) :=
  triBlockPauli (BC.logZ ^ m₂.val) 1 (BT.logX ^ (m₁ + m₃).val)

/-- The complete branch operator for 3-block lattice-surgery logical `CNOT` with outcomes
`(m₁, m₂, m₃)`: `ZZ`-merge on `(C, A)`, `XX`-merge on `(A, T)`, `Z`-measurement on `A`, and Pauli
frame correction `Z̄_C^{m₂} X̄_T^{m₁ + m₃}`. -/
noncomputable def cnotBranchOp (BC : LogicalBlock ιC) (BA : LogicalBlock ιA) (BT : LogicalBlock ιT)
    (m₁ m₂ m₃ : F2) : Matrix ((ιC ⊕ ιA) ⊕ ιT → F2) ((ιC ⊕ ιA) ⊕ ιT → F2) ℂ :=
  Pauli.toMatrix (cnotCorr BC ιA BT m₁ m₂ m₃) *
    Pauli.measProj (cnotZA ιC BA ιT) m₃ *
    Pauli.measProj (cnotXX ιC BA BT) m₂ *
    Pauli.measProj (cnotZZ BC BA ιT) m₁

private theorem measProj_cnotZZ_basis (BC : LogicalBlock ιC) (BA : LogicalBlock ιA)
    (BT : LogicalBlock ιT) (m₁ a x b : F2) :
    Pauli.measProj (cnotZZ BC BA ιT) m₁ *ᵥ tensorTri (BC.ket a) (BA.ket x) (BT.ket b) =
      if a + x = m₁ then tensorTri (BC.ket a) (BA.ket x) (BT.ket b) else 0 := by
  have h1 : Pauli.toMatrix (cnotZZ BC BA ιT) *ᵥ tensorTri (BC.ket a) (BA.ket x) (BT.ket b) =
      ((-1 : ℂ) ^ (a + x).val) • tensorTri (BC.ket a) (BA.ket x) (BT.ket b) := by
    rw [cnotZZ, toMatrix_triBlockPauli_mulVec_tensorTri, BC.logZ_mulVec_ket, BA.logZ_mulVec_ket,
      map_one, Matrix.one_mulVec, tensorTri, tensorSum_smul_left, tensorSum_smul_right,
      tensorSum_smul_left, tensorSum_smul_left, smul_smul]
    congr 1
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
      simp [show (1 : F2).val = 1 from rfl, F2.add_self]
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
  all_goals
    simp only [Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, h1,
      add_zero, zero_add, F2.add_self, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, pow_zero, pow_one, one_smul, neg_one_smul, neg_neg,
      show (0 : F2) ≠ 1 by decide, show (1 : F2) ≠ 0 by decide, ↓reduceIte, add_neg_cancel,
      smul_zero]
  all_goals
    rw [← two_smul ℂ (tensorTri _ _ _), smul_smul]
    norm_num

private theorem measProj_cnotZZ_plus (BC : LogicalBlock ιC) (BA : LogicalBlock ιA)
    (BT : LogicalBlock ιT) (m₁ a b : F2) :
    Pauli.measProj (cnotZZ BC BA ιT) m₁ *ᵥ tensorTri (BC.ket a) BA.ketPlus (BT.ket b) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • tensorTri (BC.ket a) (BA.ket (a + m₁)) (BT.ket b) := by
  rw [tensorTri, LogicalBlock.ketPlus_eq, tensorSum_smul_right, tensorSum_add_right,
    tensorSum_smul_left, tensorSum_add_left, Matrix.mulVec_smul, Matrix.mulVec_add]
  change ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (Pauli.measProj (cnotZZ BC BA ιT) m₁ *ᵥ tensorTri (BC.ket a) (BA.ket 0) (BT.ket b) +
       Pauli.measProj (cnotZZ BC BA ιT) m₁ *ᵥ tensorTri (BC.ket a) (BA.ket 1) (BT.ket b)) = _
  rw [measProj_cnotZZ_basis, measProj_cnotZZ_basis]
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [F2.add_self]

private theorem measProj_cnotXX_basis (BC : LogicalBlock ιC) (BA : LogicalBlock ιA)
    (BT : LogicalBlock ιT) (m₂ a x b : F2) :
    Pauli.measProj (cnotXX ιC BA BT) m₂ *ᵥ tensorTri (BC.ket a) (BA.ket x) (BT.ket b) =
      (1 / 2 : ℂ) • (tensorTri (BC.ket a) (BA.ket x) (BT.ket b) +
        ((-1 : ℂ) ^ m₂.val) • tensorTri (BC.ket a) (BA.ket (x + 1)) (BT.ket (b + 1))) := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl
  · simp [Pauli.signed_zero, cnotXX, toMatrix_triBlockPauli_mulVec_tensorTri,
      BA.logX_mulVec_ket, BT.logX_mulVec_ket]
  · simp [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, cnotXX,
      toMatrix_triBlockPauli_mulVec_tensorTri, BA.logX_mulVec_ket, BT.logX_mulVec_ket,
      show (1 : F2).val = 1 from rfl]

private theorem measProj_cnotZA_basis (BC : LogicalBlock ιC) (BA : LogicalBlock ιA)
    (BT : LogicalBlock ιT) (m₃ a x b : F2) :
    Pauli.measProj (cnotZA ιC BA ιT) m₃ *ᵥ tensorTri (BC.ket a) (BA.ket x) (BT.ket b) =
      if x = m₃ then tensorTri (BC.ket a) (BA.ket x) (BT.ket b) else 0 := by
  have h1 : Pauli.toMatrix (cnotZA ιC BA ιT) *ᵥ tensorTri (BC.ket a) (BA.ket x) (BT.ket b) =
      ((-1 : ℂ) ^ x.val) • tensorTri (BC.ket a) (BA.ket x) (BT.ket b) := by
    rw [cnotZA, toMatrix_triBlockPauli_mulVec_tensorTri, BA.logZ_mulVec_ket, tensorTri,
      tensorSum_smul_right, tensorSum_smul_left]
    simp only [map_one, Matrix.one_mulVec]
    rfl
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m₃ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
  all_goals
    simp only [Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, h1,
      show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, pow_zero, pow_one,
      one_smul, neg_one_smul, neg_neg, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, add_neg_cancel, smul_zero]
  all_goals
    rw [← two_smul ℂ (tensorTri _ _ _), smul_smul]
    norm_num

private theorem inv_two_mul_inv_sqrt2 :
    (1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  push_cast
  rw [mul_inv, one_div]

private theorem cnotBranchOp_basis (BC : LogicalBlock ιC) (BA : LogicalBlock ιA)
    (BT : LogicalBlock ιT) (m₁ m₂ m₃ a b : F2) :
    cnotBranchOp BC BA BT m₁ m₂ m₃ *ᵥ tensorTri (BC.ket a) BA.ketPlus (BT.ket b) =
      (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) •
        tensorTri (BC.ket a) (BA.ket m₃) (BT.ket (b + a)) := by
  have hcorr : ∀ y : F2,
      Pauli.toMatrix (cnotCorr BC ιA BT m₁ m₂ m₃) *ᵥ
        tensorTri (BC.ket a) (BA.ket m₃) (BT.ket y) =
      ((-1 : ℂ) ^ (m₂ * a).val) •
        tensorTri (BC.ket a) (BA.ket m₃) (BT.ket (y + (m₁ + m₃))) := fun y => by
    rw [cnotCorr, toMatrix_triBlockPauli_mulVec_tensorTri, BC.logZ_pow_mulVec_ket,
      map_one, Matrix.one_mulVec, BT.logX_pow_mulVec_ket, tensorTri, tensorSum_smul_left,
      tensorSum_smul_left]
    rfl
  rw [cnotBranchOp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    measProj_cnotZZ_plus, Matrix.mulVec_smul, measProj_cnotXX_basis,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, measProj_cnotZA_basis, Matrix.mulVec_smul, measProj_cnotZA_basis,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  by_cases h : a + m₁ = m₃
  · have hne : a + m₁ + 1 ≠ m₃ := by
      rw [h]
      generalize m₃ = x
      revert x; decide
    have hma : m₁ + m₃ = a := by
      rw [← h]
      generalize a = x; generalize m₁ = y
      revert x y; decide
    rw [ite_eq_left h, ite_eq_right hne, Matrix.mulVec_zero, smul_zero, add_zero, h, hcorr b,
      hma, smul_smul, smul_smul]
    with_reducible congr 1
    rw [← inv_two_mul_inv_sqrt2]
    ring
  · have h1 : a + m₁ + 1 = m₃ := by
      generalize a + m₁ = x at h ⊢; generalize m₃ = y at h ⊢
      revert x y h; decide
    have hma : m₁ + m₃ = a + 1 := by
      rw [← h1]
      generalize a = x; generalize m₁ = y
      revert x y; decide
    have hba : b + 1 + (a + 1) = b + a := by
      generalize b = x; generalize a = y
      revert x y; decide
    have hsign : ((-1 : ℂ) ^ m₂.val) * ((-1 : ℂ) ^ (m₂ * a).val) =
        (-1 : ℂ) ^ (m₂ * (a + 1)).val := by
      rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
        simp [show (1 : F2).val = 1 from rfl, F2.add_self]
    rw [ite_eq_right h, ite_eq_left h1, Matrix.mulVec_zero, zero_add, h1, hcorr (b + 1),
      hma, hba, smul_smul, smul_smul, smul_smul]
    with_reducible congr 1
    rw [← inv_two_mul_inv_sqrt2, ← hsign]
    ring

/-- **Exact 3-block lattice-surgery logical `CNOT` theorem** (Horsman et al. 2012, Sec. 4;
Litinski 2019). For every outcome triple `(m₁, m₂, m₃) : F2 × F2 × F2` and every 2-qubit logical
input state `∑_{a,b} c_{a,b} |ā⟩_C ⊗ |+̄⟩_A ⊗ |b̄⟩_T`, applying `ZZ`-merge on `(C, A)`, `XX`-merge
on `(A, T)`, `Z̄_A`-measurement, and Pauli frame correction `Z̄_C^{m₂} X̄_T^{m₁ + m₃}` disentangles
the ancilla into `|m₃⟩_A` and implements exact logical `CNOT(C → T)` (up to the state-independent
global sign `(-1)^{m₂ (m₁ + m₃)}`). -/
theorem latticeSurgeryCNOT_exact (BC : LogicalBlock ιC) (BA : LogicalBlock ιA)
    (BT : LogicalBlock ιT) (m₁ m₂ m₃ : F2) (c : F2 → F2 → ℂ) :
    Pauli.toMatrix (cnotCorr BC ιA BT m₁ m₂ m₃) *ᵥ
        (Pauli.measProj (cnotZA ιC BA ιT) m₃ *ᵥ
          (Pauli.measProj (cnotXX ιC BA BT) m₂ *ᵥ
            (Pauli.measProj (cnotZZ BC BA ιT) m₁ *ᵥ
              (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b))))) =
      (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) •
        (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) (BA.ket m₃) (BT.ket (b + a))) := by
  have hL :
      Pauli.toMatrix (cnotCorr BC ιA BT m₁ m₂ m₃) *ᵥ
        (Pauli.measProj (cnotZA ιC BA ιT) m₃ *ᵥ
          (Pauli.measProj (cnotXX ιC BA BT) m₂ *ᵥ
            (Pauli.measProj (cnotZZ BC BA ιT) m₁ *ᵥ
              (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b))))) =
      cnotBranchOp BC BA BT m₁ m₂ m₃ *ᵥ
        (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)) := by
    simp only [cnotBranchOp, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hL, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mulVec_smul, cnotBranchOp_basis, smul_comm]

/-- Each of the 8 outcome triples `(m₁, m₂, m₃)` in 3-block lattice-surgery logical `CNOT` occurs
with exact uniform probability `1 / 8`, independent of the input logical state `c`. -/
theorem latticeSurgeryCNOT_prob (BC : LogicalBlock ιC) (BA : LogicalBlock ιA)
    (BT : LogicalBlock ιT) (m₁ m₂ m₃ : F2) (c : F2 → F2 → ℂ) :
    let ψ_in := ∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)
    let ψ_post := Pauli.measProj (cnotZA ιC BA ιT) m₃ *ᵥ
      (Pauli.measProj (cnotXX ιC BA BT) m₂ *ᵥ (Pauli.measProj (cnotZZ BC BA ιT) m₁ *ᵥ ψ_in))
    star ψ_post ⬝ᵥ ψ_post = (1 / 8 : ℂ) * (star ψ_in ⬝ᵥ ψ_in) := by
  dsimp only
  set ψ_in := ∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)
  set ψ_post := Pauli.measProj (cnotZA ιC BA ιT) m₃ *ᵥ
    (Pauli.measProj (cnotXX ιC BA BT) m₂ *ᵥ (Pauli.measProj (cnotZZ BC BA ιT) m₁ *ᵥ ψ_in))
  have hU : (Pauli.toMatrix (cnotCorr BC ιA BT m₁ m₂ m₃))ᴴ *
      Pauli.toMatrix (cnotCorr BC ιA BT m₁ m₂ m₃) = 1 :=
    Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup _)
  have hnorm_in : star ψ_in ⬝ᵥ ψ_in = ∑ a : F2, ∑ b : F2, star (c a b) * c a b := by
    have hplus : star BA.ketPlus ⬝ᵥ BA.ketPlus = 1 := by
      simpa [LogicalBlock.ketPlus] using BA.star_ketX_dotProduct 0 0
    simp only [ψ_in, star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, star_tensorTri_dotProduct, BC.star_ket_dotProduct, hplus,
      BT.star_ket_dotProduct, mul_one]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hnorm_out :
      star (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) (BA.ket m₃) (BT.ket (b + a))) ⬝ᵥ
        (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) (BA.ket m₃) (BT.ket (b + a))) =
      ∑ a : F2, ∑ b : F2, star (c a b) * c a b := by
    simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, star_tensorTri_dotProduct, BC.star_ket_dotProduct,
      BA.star_ket_dotProduct, BT.star_ket_dotProduct, ↓reduceIte, mul_one]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro b' _ hb'
        have hne : b' + a ≠ b + a := fun h => hb' (add_right_cancel h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hscale :
      star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) *
        (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) = (1 / 8 : ℂ) := by
    have hsign : star ((-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val = 1 := by
      rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    have hinv : star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
        (1 / 8 : ℂ) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul]
      have h8 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = (8 : ℝ) := by
        calc (2 * Real.sqrt 2) * (2 * Real.sqrt 2)
            = 4 * (Real.sqrt 2 * Real.sqrt 2) := by ring
          _ = 4 * 2 := by rw [Real.mul_self_sqrt (by norm_num)]
          _ = 8 := by norm_num
      rw [h8]
      norm_num
    calc star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) *
          (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val)
        = (star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (star ((-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) := by
          rw [star_mul']
          ring
      _ = (1 / 8 : ℂ) := by rw [hinv, hsign, mul_one]
  rw [← Matrix.star_mulVec_dotProduct_mulVec_of_isometry hU,
    latticeSurgeryCNOT_exact BC BA BT m₁ m₂ m₃ c, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, hscale, hnorm_out, hnorm_in]

/-- **Heisenberg-picture logical operator transformation of 3-block lattice-surgery `CNOT`**:
on every encoded input state `ψ_in = ∑_{a,b} c_{a,b} |ā⟩_C ⊗ |+̄⟩_A ⊗ |b̄⟩_T`, the branch operator
`cnotBranchOp` conjugates the four logical Pauli generators by the CNOT action:
* `X̄_C ↦ X̄_C X̄_T`,
* `X̄_T ↦ X̄_T`,
* `Z̄_C ↦ Z̄_C`,
* `Z̄_T ↦ Z̄_C Z̄_T`. -/
theorem latticeSurgeryCNOT_logical_heisenberg (BC : LogicalBlock ιC) (BA : LogicalBlock ιA)
    (BT : LogicalBlock ιT) (m₁ m₂ m₃ : F2) (c : F2 → F2 → ℂ) :
    let ψ_in := ∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)
    let U := cnotBranchOp BC BA BT m₁ m₂ m₃
    (U *ᵥ (Pauli.toMatrix (triBlockPauli BC.logX 1 1) *ᵥ ψ_in) =
      Pauli.toMatrix (triBlockPauli BC.logX 1 BT.logX) *ᵥ (U *ᵥ ψ_in)) ∧
    (U *ᵥ (Pauli.toMatrix (triBlockPauli 1 1 BT.logX) *ᵥ ψ_in) =
      Pauli.toMatrix (triBlockPauli 1 1 BT.logX) *ᵥ (U *ᵥ ψ_in)) ∧
    (U *ᵥ (Pauli.toMatrix (triBlockPauli BC.logZ 1 1) *ᵥ ψ_in) =
      Pauli.toMatrix (triBlockPauli BC.logZ 1 1) *ᵥ (U *ᵥ ψ_in)) ∧
    (U *ᵥ (Pauli.toMatrix (triBlockPauli 1 1 BT.logZ) *ᵥ ψ_in) =
      Pauli.toMatrix (triBlockPauli BC.logZ 1 BT.logZ) *ᵥ (U *ᵥ ψ_in)) := by
  dsimp only
  have hU_sum : ∀ d : F2 → F2 → ℂ,
      cnotBranchOp BC BA BT m₁ m₂ m₃ *ᵥ
        (∑ a : F2, ∑ b : F2, d a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)) =
      (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) •
        (∑ a : F2, ∑ b : F2, d a b • tensorTri (BC.ket a) (BA.ket m₃) (BT.ket (b + a))) := by
    intro d
    simpa only [cnotBranchOp, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
      latticeSurgeryCNOT_exact BC BA BT m₁ m₂ m₃ d
  have hswap : ∀ f : F2 → ((ιC ⊕ ιA) ⊕ ιT → F2) → ℂ,
      ∑ x : F2, f (x + 1) = ∑ x : F2, f x := fun f =>
    Fintype.sum_equiv (Equiv.addRight (1 : F2)) _ _ fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- X̄_C ↦ X̄_C X̄_T
    have hL : Pauli.toMatrix (triBlockPauli BC.logX 1 1) *ᵥ
        (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)) =
        ∑ a : F2, ∑ b : F2, c (a + 1) b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b) := by
      rw [Matrix.mulVec_sum, ← hswap (fun a => ∑ b : F2, c (a + 1) b •
        tensorTri (BC.ket a) BA.ketPlus (BT.ket b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mulVec_smul, toMatrix_triBlockPauli_mulVec_tensorTri, BC.logX_mulVec_ket,
        add_assoc, F2.add_self, add_zero]
      simp only [map_one, Matrix.one_mulVec]
    rw [hL, hU_sum, hU_sum, Matrix.mulVec_smul]
    with_reducible congr 1
    rw [Matrix.mulVec_sum, ← hswap (fun a => ∑ b : F2, c (a + 1) b •
      tensorTri (BC.ket a) (BA.ket m₃) (BT.ket (b + a)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mulVec_smul, toMatrix_triBlockPauli_mulVec_tensorTri, BC.logX_mulVec_ket,
      BT.logX_mulVec_ket, add_assoc, F2.add_self, add_zero, add_assoc]
    simp only [map_one, Matrix.one_mulVec]
  · -- X̄_T ↦ X̄_T
    have hL : Pauli.toMatrix (triBlockPauli 1 1 BT.logX) *ᵥ
        (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)) =
        ∑ a : F2, ∑ b : F2, c a (b + 1) • tensorTri (BC.ket a) BA.ketPlus (BT.ket b) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_sum, ← hswap (fun b => c a (b + 1) •
        tensorTri (BC.ket a) BA.ketPlus (BT.ket b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mulVec_smul, toMatrix_triBlockPauli_mulVec_tensorTri,
        BT.logX_mulVec_ket, add_assoc, F2.add_self, add_zero]
      simp only [map_one, Matrix.one_mulVec]
    rw [hL, hU_sum, hU_sum, Matrix.mulVec_smul]
    with_reducible congr 1
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_sum, ← hswap (fun b => c a (b + 1) •
      tensorTri (BC.ket a) (BA.ket m₃) (BT.ket (b + a)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mulVec_smul, toMatrix_triBlockPauli_mulVec_tensorTri,
      BT.logX_mulVec_ket, add_assoc, F2.add_self, add_zero, add_right_comm]
    simp only [map_one, Matrix.one_mulVec]
  · -- Z̄_C ↦ Z̄_C
    have hL : Pauli.toMatrix (triBlockPauli BC.logZ 1 1) *ᵥ
        (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)) =
        ∑ a : F2, ∑ b : F2, (((-1 : ℂ) ^ a.val) * c a b) •
          tensorTri (BC.ket a) BA.ketPlus (BT.ket b) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mulVec_smul, toMatrix_triBlockPauli_mulVec_tensorTri, BC.logZ_mulVec_ket]
      simp only [map_one, Matrix.one_mulVec, tensorTri, tensorSum_smul_left, smul_smul, mul_comm]
    rw [hL, hU_sum, hU_sum, Matrix.mulVec_smul]
    with_reducible congr 1
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mulVec_smul, toMatrix_triBlockPauli_mulVec_tensorTri, BC.logZ_mulVec_ket]
    simp only [map_one, Matrix.one_mulVec, tensorTri, tensorSum_smul_left, smul_smul, mul_comm]
  · -- Z̄_T ↦ Z̄_C Z̄_T
    have hL : Pauli.toMatrix (triBlockPauli 1 1 BT.logZ) *ᵥ
        (∑ a : F2, ∑ b : F2, c a b • tensorTri (BC.ket a) BA.ketPlus (BT.ket b)) =
        ∑ a : F2, ∑ b : F2, (((-1 : ℂ) ^ b.val) * c a b) •
          tensorTri (BC.ket a) BA.ketPlus (BT.ket b) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mulVec_smul, toMatrix_triBlockPauli_mulVec_tensorTri, BT.logZ_mulVec_ket]
      simp only [map_one, Matrix.one_mulVec, tensorTri, tensorSum_smul_right, smul_smul, mul_comm]
    rw [hL, hU_sum, hU_sum, Matrix.mulVec_smul]
    with_reducible congr 1
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mulVec_smul, toMatrix_triBlockPauli_mulVec_tensorTri, BC.logZ_mulVec_ket,
      BT.logZ_mulVec_ket]
    simp only [map_one, Matrix.one_mulVec, tensorTri, tensorSum_smul_left, tensorSum_smul_right,
      smul_smul]
    with_reducible congr 1
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [show (1 : F2).val = 1 from rfl, F2.add_self]

end TriBlockCNOT

/-! ### Part 3: Lattice-Surgery Magic-State Injection (`T` and `S` Gates) -/

section MagicStateInjection

variable {ιD ιM : Type*} [Fintype ιD] [DecidableEq ιD] [Fintype ιM] [DecidableEq ιM]
/-- Logical `S̄_D ⊗ I_M` operator acting on the data block of `ιD ⊕ ιM`. -/
noncomputable def blockLogS (BD : LogicalBlock ιD) (ιM : Type*) [Fintype ιM] [DecidableEq ιM] :
    Matrix (ιD ⊕ ιM → F2) (ιD ⊕ ιM → F2) ℂ :=
  Pauli.measProj (blockPauli BD.logZ 1) 0 + Complex.I • Pauli.measProj (blockPauli BD.logZ 1) 1

/-- Adaptive correction for lattice-surgery `T`-gate injection: pure Pauli `Z̄_D^{m₂}` when
`m₁ = 0`, and Clifford correction `S̄_D Z̄_D^{m₂}` when `m₁ = 1`. -/
noncomputable def tInjectCorr (BD : LogicalBlock ιD) (ιM : Type*) [Fintype ιM] [DecidableEq ιM]
    (m₁ m₂ : F2) : Matrix (ιD ⊕ ιM → F2) (ιD ⊕ ιM → F2) ℂ :=
  if m₁ = 0 then
    Pauli.toMatrix (blockPauli (BD.logZ ^ m₂.val) 1)
  else
    blockLogS BD ιM * Pauli.toMatrix (blockPauli (BD.logZ ^ m₂.val) 1)

/-- Adaptive correction for lattice-surgery `S`-gate injection: purely Pauli `Z̄_D^{m₁ + m₂}` for
all outcomes `(m₁, m₂)` (zero non-Pauli feed-forward). -/
noncomputable def sInjectCorr (BD : LogicalBlock ιD) (ιM : Type*) [Fintype ιM] [DecidableEq ιM]
    (m₁ m₂ : F2) : Matrix (ιD ⊕ ιM → F2) (ιD ⊕ ιM → F2) ℂ :=
  Pauli.toMatrix (blockPauli (BD.logZ ^ (m₁ + m₂).val) 1)

private theorem measProj_dataZ_tensorSum (BD : LogicalBlock ιD) (m a : F2) (φ : (ιM → F2) → ℂ) :
    Pauli.measProj (blockPauli BD.logZ 1) m *ᵥ tensorSum (BD.ket a) φ =
      if a = m then tensorSum (BD.ket a) φ else 0 := by
  have hZ : Pauli.toMatrix (blockPauli BD.logZ 1) *ᵥ tensorSum (BD.ket a) φ =
      ((-1 : ℂ) ^ a.val) • tensorSum (BD.ket a) φ := by
    rw [toMatrix_blockPauli_mulVec_tensorSum, BD.logZ_mulVec_ket, map_one, Matrix.one_mulVec,
      tensorSum_smul_left]
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
  all_goals
    simp only [Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, hZ,
      show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, pow_zero, pow_one,
      one_smul, neg_one_smul, neg_neg, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, add_neg_cancel, smul_zero]
  all_goals
    rw [← two_smul ℂ (tensorSum _ _), smul_smul]
    norm_num

private theorem blockLogS_mulVec_tensorSum (BD : LogicalBlock ιD) (a : F2) (φ : (ιM → F2) → ℂ) :
    blockLogS BD ιM *ᵥ tensorSum (BD.ket a) φ =
      (if a = 0 then (1 : ℂ) else Complex.I) • tensorSum (BD.ket a) φ := by
  rw [blockLogS, Matrix.add_mulVec, Matrix.smul_mulVec, measProj_dataZ_tensorSum,
    measProj_dataZ_tensorSum]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

private theorem measProj_ancX_tensorSum (BM : LogicalBlock ιM) (m₂ b : F2) (ψ : (ιD → F2) → ℂ) :
    Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ tensorSum ψ (BM.ket b) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * b).val) • tensorSum ψ (BM.ketX m₂) := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    LogicalBlock.ketX, tensorSum_smul_right, tensorSum_add_right, tensorSum_smul_right, smul_smul]
  rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [Pauli.signed_zero, toMatrix_blockPauli_mulVec_tensorSum, map_one, Matrix.one_mulVec,
      BM.logX_mulVec_ket 0]
    simp [h2]
  · rw [Pauli.signed_zero, toMatrix_blockPauli_mulVec_tensorSum, map_one, Matrix.one_mulVec,
      BM.logX_mulVec_ket 1]
    simp only [F2.add_self, mul_one, show (0 : F2).val = 0 from rfl, pow_zero, mul_one, one_smul,
      h2]
    rw [add_comm]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec,
      toMatrix_blockPauli_mulVec_tensorSum, map_one, Matrix.one_mulVec, BM.logX_mulVec_ket 0]
    simp [show (1 : F2).val = 1 from rfl, h2]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec,
      toMatrix_blockPauli_mulVec_tensorSum, map_one, Matrix.one_mulVec, BM.logX_mulVec_ket 1]
    simp only [F2.add_self, mul_one, show (1 : F2).val = 1 from rfl, pow_one, mul_neg_one, neg_mul,
      h2, neg_one_smul]
    ext x
    simp [Pi.add_apply, Pi.smul_apply]
    ring

/-- Post-measurement state after `ZZ`-merge (outcome `m₁`) and ancilla `X̄_M`-measurement (outcome
`m₂`) on `(α |0̄⟩_D + β |1̄⟩_D) ⊗ |θ̄⟩_M` for an arbitrary phase `θ : ℂ`. -/
theorem latticeSurgeryPhase_post (BD : LogicalBlock ιD) (BM : LogicalBlock ιM)
    (θ : ℂ) (m₁ m₂ : F2) (α β : ℂ) :
    Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ
        (Pauli.measProj (zzOp BD BM) m₁ *ᵥ
          tensorSum (α • BD.ket 0 + β • BD.ket 1) (BM.ketPhase θ)) =
      (1 / 2 : ℂ) • tensorSum
        (if m₁ = 0 then
          α • BD.ket 0 + (((-1 : ℂ) ^ m₂.val) * θ * β) • BD.ket 1
        else
          (((-1 : ℂ) ^ m₂.val) * θ * α) • BD.ket 0 + β • BD.ket 1)
        (BM.ketX m₂) := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [LogicalBlock.ketPhase, tensorSum_smul_right, tensorSum_add_right, tensorSum_smul_right,
    tensorSum_add_left, tensorSum_add_left, tensorSum_smul_left, tensorSum_smul_left,
    tensorSum_smul_left, tensorSum_smul_left]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, zzMerge_action_on_basis]
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl
  · simp only [add_zero, zero_add, F2.add_self, ↓reduceIte, show (1 : F2) ≠ 0 by decide,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add,
      measProj_ancX_tensorSum, mul_zero, mul_one, show (0 : F2).val = 0 from rfl, pow_zero,
      mul_one, tensorSum_add_left, tensorSum_smul_left]
    ext s
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (α * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * tensorSum (BD.ket 0) (BM.ketX m₂) s) +
              θ * (β * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ m₂.val *
                tensorSum (BD.ket 1) (BM.ketX m₂) s)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (α * tensorSum (BD.ket 0) (BM.ketX m₂) s +
              (-1 : ℂ) ^ m₂.val * θ * β * tensorSum (BD.ket 1) (BM.ketX m₂) s) := by ring
      _ = _ := by rw [h2]
  · simp only [add_zero, zero_add, F2.add_self, ↓reduceIte, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, Matrix.mulVec_zero, smul_zero, add_zero, zero_add,
      measProj_ancX_tensorSum, mul_zero, mul_one,
      show (0 : F2).val = 0 from rfl, pow_zero, mul_one, tensorSum_add_left, tensorSum_smul_left]
    ext s
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (β * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * tensorSum (BD.ket 1) (BM.ketX m₂) s) +
              θ * (α * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ m₂.val *
                tensorSum (BD.ket 0) (BM.ketX m₂) s)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            ((-1 : ℂ) ^ m₂.val * θ * α * tensorSum (BD.ket 0) (BM.ketX m₂) s +
              β * tensorSum (BD.ket 1) (BM.ketX m₂) s) := by ring
      _ = _ := by rw [h2]

/-- Every outcome pair `(m₁, m₂)` in magic-state phase injection with unit-modulus `θ` occurs with
exact uniform probability `1 / 4`. -/
theorem latticeSurgeryPhase_prob (BD : LogicalBlock ιD) (BM : LogicalBlock ιM)
    {θ : ℂ} (hθ : star θ * θ = 1) (m₁ m₂ : F2) (α β : ℂ) :
    let ψ_D := α • BD.ket 0 + β • BD.ket 1
    let ψ_post := Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ
      (Pauli.measProj (zzOp BD BM) m₁ *ᵥ tensorSum ψ_D (BM.ketPhase θ))
    star ψ_post ⬝ᵥ ψ_post = (1 / 4 : ℂ) * (star ψ_D ⬝ᵥ ψ_D) := by
  dsimp only
  rw [latticeSurgeryPhase_post]
  have hnorm_D : star (α • BD.ket 0 + β • BD.ket 1) ⬝ᵥ (α • BD.ket 0 + β • BD.ket 1) =
      star α * α + star β * β := by
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, BD.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
    ring
  have hsign : star ((-1 : ℂ) ^ m₂.val) * (-1 : ℂ) ^ m₂.val = 1 := by
    rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hphase : star (((-1 : ℂ) ^ m₂.val) * θ) * (((-1 : ℂ) ^ m₂.val) * θ) = 1 := by
    calc star (((-1 : ℂ) ^ m₂.val) * θ) * (((-1 : ℂ) ^ m₂.val) * θ)
        = (star ((-1 : ℂ) ^ m₂.val) * (-1 : ℂ) ^ m₂.val) * (star θ * θ) := by
          rw [star_mul']; ring
      _ = 1 := by rw [hsign, hθ, mul_one]
  have hhalf : star (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hhalf,
    star_tensorSum_dotProduct, BM.star_ketX_dotProduct, ite_eq_left rfl, mul_one, hnorm_D]
  with_reducible congr 1
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl
  · simp only [↓reduceIte, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, BD.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, mul_zero, zero_add, add_zero, mul_one]
    calc α * star α + (-1 : ℂ) ^ m₂.val * θ * β * star ((-1 : ℂ) ^ m₂.val * θ * β)
        = star α * α + (star (((-1 : ℂ) ^ m₂.val) * θ) * (((-1 : ℂ) ^ m₂.val) * θ)) *
            (star β * β) := by rw [star_mul']; ring
      _ = star α * α + star β * β := by rw [hphase, one_mul]
  · simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte, star_add, star_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, BD.star_ket_dotProduct,
      show (0 : F2) ≠ 1 by decide, mul_zero, zero_add, add_zero, mul_one]
    calc (-1 : ℂ) ^ m₂.val * θ * α * star ((-1 : ℂ) ^ m₂.val * θ * α) + β * star β
        = (star (((-1 : ℂ) ^ m₂.val) * θ) * (((-1 : ℂ) ^ m₂.val) * θ)) *
            (star α * α) + star β * β := by rw [star_mul']; ring
      _ = star α * α + star β * β := by rw [hphase, one_mul]

private theorem exp_pi_div_four_mul_self :
    Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) =
      Complex.I := by
  rw [← Complex.exp_add]
  have harg : (Real.pi / 4 : ℝ) * Complex.I + (Real.pi / 4 : ℝ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

/-- **Exact lattice-surgery `T`-gate magic-state injection** (Litinski 2019). Measuring
`Z̄_D ⊗ Z̄_M` (outcome `m₁`) and `X̄_M` (outcome `m₂`) on `(α |0̄⟩_D + β |1̄⟩_D) ⊗ |T̄⟩_M`, followed
by `tInjectCorr BD ιM m₁ m₂` (`Z̄_D^{m₂}` for `m₁ = 0`, Clifford `S̄_D Z̄_D^{m₂}` for `m₁ = 1`),
implements exact logical `T` (up to the unit-modulus global phase `(-1)^{m₂} e^{iπ/4}` when
`m₁ = 1`). -/
theorem latticeSurgeryT_exact (BD : LogicalBlock ιD) (BM : LogicalBlock ιM)
    (m₁ m₂ : F2) (α β : ℂ) :
    tInjectCorr BD ιM m₁ m₂ *ᵥ
        (Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ
          (Pauli.measProj (zzOp BD BM) m₁ *ᵥ
            tensorSum (α • BD.ket 0 + β • BD.ket 1) BM.ketT)) =
      ((1 / 2 : ℂ) *
        (if m₁ = 0 then (1 : ℂ)
         else (-1 : ℂ) ^ m₂.val * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))) •
        tensorSum (BD.logT *ᵥ (α • BD.ket 0 + β • BD.ket 1)) (BM.ketX m₂) := by
  rw [LogicalBlock.ketT, latticeSurgeryPhase_post, BD.logT_mulVec_superpos]
  have hsign_sq : ((-1 : ℂ) ^ m₂.val) * ((-1 : ℂ) ^ m₂.val) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl
  · simp only [tInjectCorr, ↓reduceIte, mul_one, Matrix.mulVec_smul, tensorSum_add_left,
      tensorSum_smul_left, Matrix.mulVec_add, toMatrix_blockPauli_mulVec_tensorSum,
      BD.logZ_pow_mulVec_ket, map_one, Matrix.one_mulVec, mul_zero, mul_one,
      show (0 : F2).val = 0 from rfl, pow_zero, one_smul, smul_smul]
    with_reducible congr 1
    with_reducible congr 1
    with_reducible congr 1
    calc ((-1 : ℂ) ^ m₂.val * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * β) *
            (-1 : ℂ) ^ m₂.val
        = (((-1 : ℂ) ^ m₂.val) * ((-1 : ℂ) ^ m₂.val)) *
            (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * β) := by ring
      _ = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * β := by rw [hsign_sq, one_mul]
  · simp only [tInjectCorr, show (1 : F2) ≠ 0 by decide, ↓reduceIte, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, tensorSum_add_left, tensorSum_smul_left, Matrix.mulVec_add,
      toMatrix_blockPauli_mulVec_tensorSum, BD.logZ_pow_mulVec_ket, map_one, Matrix.one_mulVec,
      mul_zero, mul_one, show (0 : F2).val = 0 from rfl, pow_zero, one_smul,
      blockLogS_mulVec_tensorSum, smul_smul, smul_add]
    with_reducible congr 1
    · with_reducible congr 1; ring
    · with_reducible congr 1
      calc (1 / 2 : ℂ) * β * ((-1 : ℂ) ^ m₂.val * Complex.I)
          = (1 / 2 : ℂ) * ((-1 : ℂ) ^ m₂.val *
              (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
                Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) * β) := by
              rw [exp_pi_div_four_mul_self]; ring
        _ = (1 / 2 : ℂ) * ((-1 : ℂ) ^ m₂.val * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) *
              (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * β) := by ring

/-- Every outcome pair `(m₁, m₂)` in lattice-surgery `T`-gate injection occurs with exact
probability `1 / 4`. -/
theorem latticeSurgeryT_prob (BD : LogicalBlock ιD) (BM : LogicalBlock ιM)
    (m₁ m₂ : F2) (α β : ℂ) :
    let ψ_D := α • BD.ket 0 + β • BD.ket 1
    let ψ_post := Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ
      (Pauli.measProj (zzOp BD BM) m₁ *ᵥ tensorSum ψ_D BM.ketT)
    star ψ_post ⬝ᵥ ψ_post = (1 / 4 : ℂ) * (star ψ_D ⬝ᵥ ψ_D) := by
  refine latticeSurgeryPhase_prob BD BM ?_ m₁ m₂ α β
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hconj : (starRingEnd ℂ) (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hconj, neg_add_cancel, Complex.exp_zero]

/-- **Exact lattice-surgery `S`-gate magic-state injection** (Litinski 2019). With the `|Ȳ⟩_M`
magic state, measuring `Z̄_D ⊗ Z̄_M` (outcome `m₁`) and `X̄_M` (outcome `m₂`) requires ONLY the
Pauli correction `Z̄_D^{m₁ + m₂}` to implement exact logical `S` (up to the unit-modulus global
phase `(-1)^{m₂} i` when `m₁ = 1`). -/
theorem latticeSurgeryS_exact (BD : LogicalBlock ιD) (BM : LogicalBlock ιM)
    (m₁ m₂ : F2) (α β : ℂ) :
    sInjectCorr BD ιM m₁ m₂ *ᵥ
        (Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ
          (Pauli.measProj (zzOp BD BM) m₁ *ᵥ
            tensorSum (α • BD.ket 0 + β • BD.ket 1) BM.ketY)) =
      ((1 / 2 : ℂ) *
        (if m₁ = 0 then (1 : ℂ) else (-1 : ℂ) ^ m₂.val * Complex.I)) •
        tensorSum (BD.logS *ᵥ (α • BD.ket 0 + β • BD.ket 1)) (BM.ketX m₂) := by
  rw [LogicalBlock.ketY, latticeSurgeryPhase_post, BD.logS_mulVec_superpos]
  have hsign_sq : ((-1 : ℂ) ^ m₂.val) * ((-1 : ℂ) ^ m₂.val) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl
  · simp only [sInjectCorr, zero_add, ↓reduceIte, mul_one, Matrix.mulVec_smul, tensorSum_add_left,
      tensorSum_smul_left, Matrix.mulVec_add, toMatrix_blockPauli_mulVec_tensorSum,
      BD.logZ_pow_mulVec_ket, map_one, Matrix.one_mulVec, mul_zero, mul_one,
      show (0 : F2).val = 0 from rfl, pow_zero, one_smul, smul_smul]
    with_reducible congr 1
    with_reducible congr 1
    with_reducible congr 1
    calc ((-1 : ℂ) ^ m₂.val * Complex.I * β) * (-1 : ℂ) ^ m₂.val
        = (((-1 : ℂ) ^ m₂.val) * ((-1 : ℂ) ^ m₂.val)) * (Complex.I * β) := by ring
      _ = Complex.I * β := by rw [hsign_sq, one_mul]
  · simp only [sInjectCorr, show (1 : F2) ≠ 0 by decide, ↓reduceIte, Matrix.mulVec_smul,
      tensorSum_add_left, tensorSum_smul_left, Matrix.mulVec_add,
      toMatrix_blockPauli_mulVec_tensorSum, BD.logZ_pow_mulVec_ket, map_one, Matrix.one_mulVec,
      mul_zero, mul_one, show (0 : F2).val = 0 from rfl, pow_zero, one_smul, smul_smul, smul_add]
    with_reducible congr 1
    · with_reducible congr 1; ring
    · with_reducible congr 1
      rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl
      · simp only [add_zero, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl,
          pow_zero, pow_one]
        ring_nf
        simp only [Complex.I_sq]
        ring
      · simp only [F2.add_self, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl,
          pow_zero, pow_one]
        ring_nf
        simp only [Complex.I_sq]
        ring

/-- Every outcome pair `(m₁, m₂)` in lattice-surgery `S`-gate injection occurs with exact
probability `1 / 4`. -/
theorem latticeSurgeryS_prob (BD : LogicalBlock ιD) (BM : LogicalBlock ιM)
    (m₁ m₂ : F2) (α β : ℂ) :
    let ψ_D := α • BD.ket 0 + β • BD.ket 1
    let ψ_post := Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ
      (Pauli.measProj (zzOp BD BM) m₁ *ᵥ tensorSum ψ_D BM.ketY)
    star ψ_post ⬝ᵥ ψ_post = (1 / 4 : ℂ) * (star ψ_D ⬝ᵥ ψ_D) :=
  latticeSurgeryPhase_prob BD BM (by simp) m₁ m₂ α β

end MagicStateInjection

/-! ### Part 4: Concrete Surface-Code Rough/Smooth Seam Merge (`surfaceCode m`) -/

section SurfaceCodeMerge

/-- The qubit index type of the unrotated surface code `surfaceCode m`:
`(m + 1)^2` primal qubits `Sum.inl (r, c)` and `m^2` dual qubits `Sum.inr (i, j)`. -/
abbrev SurfaceQubit (m : ℕ) : Type :=
  (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)

/-- Horizontal logical `X` string along top row `r = 0` of `surfaceCode m`. -/
def surfaceXLog (m : ℕ) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.1 = 0 then 1 else 0) (fun _ => 0)

/-- Vertical logical `Z` string along the right boundary column `c = Fin.last m` of
`surfaceCode m`. -/
def surfaceZLogRight (m : ℕ) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.2 = Fin.last m then 1 else 0) (fun _ => 0)

/-- Vertical logical `Z` string along the left boundary column `c = 0` of `surfaceCode m`. -/
def surfaceZLogLeft (m : ℕ) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.2 = 0 then 1 else 0) (fun _ => 0)

theorem surfaceXLog_mem_dual_C_Z (m : ℕ) :
    surfaceXLog m ∈ (surfaceCode m).C_Z.dual := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext ⟨r, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, surfaceXLog, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, add_zero, Pi.zero_apply]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte, mul_one]
      have hne : j.castSucc ≠ j.succ := fun h => by
        have := congrArg Fin.val h; simp at this
      have hsupp : ∀ c : Fin (m + 1), c ∉ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) →
          openRepCheck m j c = 0 := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        have h1 : c.val ≠ j.val := fun h => hc.1 (Fin.ext h)
        have h2 : c.val ≠ j.val + 1 := fun h => hc.2 (Fin.ext h)
        simp [openRepCheck, h1, h2]
      rw [← Finset.sum_subset (Finset.subset_univ {j.castSucc, j.succ})
        (fun c _ hc => hsupp c hc), Finset.sum_pair hne]
      simp [openRepCheck, F2.add_self]
    · simp [hr]
  · intro r' _ hr'
    exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hr']
  · intro h; exact absurd (Finset.mem_univ r) h

private theorem surfaceZLog_col_mem_dual_C_X (m : ℕ) (c₀ : Fin (m + 1)) :
    (Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) => if p.2 = c₀ then (1 : F2) else 0)
      (fun _ : Fin m × Fin m => 0)) ∈ (surfaceCode m).C_X.dual := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext ⟨i, c⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHX_apply_inl, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, add_zero, Pi.zero_apply]
  have hswap : ∀ r : Fin (m + 1),
      ∑ c' : Fin (m + 1), (if c = c' then openRepCheck m i r else 0) *
        (if c' = c₀ then (1 : F2) else 0) =
      if c = c₀ then openRepCheck m i r else 0 := fun r => by
    rw [Finset.sum_eq_single c]
    · by_cases hc : c = c₀ <;> simp [hc]
    · intro c' _ hc'; simp [Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ c) h
  simp_rw [hswap]
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte]
    have hne : i.castSucc ≠ i.succ := fun h => by
      have := congrArg Fin.val h; simp at this
    have hsupp : ∀ r : Fin (m + 1), r ∉ ({i.castSucc, i.succ} : Finset (Fin (m + 1))) →
        openRepCheck m i r = 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have h1 : r.val ≠ i.val := fun h => hr.1 (Fin.ext h)
      have h2 : r.val ≠ i.val + 1 := fun h => hr.2 (Fin.ext h)
      simp [openRepCheck, h1, h2]
    rw [← Finset.sum_subset (Finset.subset_univ {i.castSucc, i.succ})
      (fun r _ hr => hsupp r hr), Finset.sum_pair hne]
    simp [openRepCheck, F2.add_self]
  · simp [hc]

theorem surfaceZLogRight_mem_dual_C_X (m : ℕ) :
    surfaceZLogRight m ∈ (surfaceCode m).C_X.dual :=
  surfaceZLog_col_mem_dual_C_X m (Fin.last m)

theorem surfaceZLogLeft_mem_dual_C_X (m : ℕ) :
    surfaceZLogLeft m ∈ (surfaceCode m).C_X.dual :=
  surfaceZLog_col_mem_dual_C_X m 0

private theorem surfaceXLog_dotProduct_col (m : ℕ) (c₀ : Fin (m + 1)) :
    surfaceXLog m ⬝ᵥ
      Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) => if p.2 = c₀ then (1 : F2) else 0)
        (fun _ : Fin m × Fin m => 0) = 1 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, surfaceXLog,
    Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [Finset.sum_eq_single c₀]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ => by simp [hr]
  · intro h; exact absurd (Finset.mem_univ 0) h

theorem surfaceXLog_dotProduct_surfaceZLogRight (m : ℕ) :
    surfaceXLog m ⬝ᵥ surfaceZLogRight m = 1 :=
  surfaceXLog_dotProduct_col m (Fin.last m)

theorem surfaceXLog_dotProduct_surfaceZLogLeft (m : ℕ) :
    surfaceXLog m ⬝ᵥ surfaceZLogLeft m = 1 :=
  surfaceXLog_dotProduct_col m 0

/-- Concrete `LogicalBlock` instance for the unrotated surface code `surfaceCode m`
(with logical `Z̄` supported on the right boundary `c = Fin.last m`). -/
noncomputable def surfaceLogicalBlock (m : ℕ) : LogicalBlock (SurfaceQubit m) :=
  LogicalBlock.ofCSS (surfaceCode m) (surfaceXLog m) (surfaceZLogRight m)
    (surfaceXLog_mem_dual_C_Z m) (surfaceZLogRight_mem_dual_C_X m)
    (surfaceXLog_dotProduct_surfaceZLogRight m)

/-- Concrete `LogicalBlock` instance for `surfaceCode m` with logical `Z̄` supported on the left
boundary `c = 0`. -/
noncomputable def surfaceLogicalBlockLeft (m : ℕ) : LogicalBlock (SurfaceQubit m) :=
  LogicalBlock.ofCSS (surfaceCode m) (surfaceXLog m) (surfaceZLogLeft m)
    (surfaceXLog_mem_dual_C_Z m) (surfaceZLogLeft_mem_dual_C_X m)
    (surfaceXLog_dotProduct_surfaceZLogLeft m)

private local instance instFintypeSurfaceQubit (m : ℕ) : Fintype (SurfaceQubit m) :=
  inferInstanceAs (Fintype ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)))

private local instance instDecidableEqSurfaceQubit (m : ℕ) : DecidableEq (SurfaceQubit m) :=
  inferInstanceAs (DecidableEq ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)))

/-- Three-block lattice-surgery logical `CNOT` instantiated on three `surfaceCode m` patches. -/
theorem surfaceCode_latticeSurgeryCNOT (m : ℕ) (m₁ m₂ m₃ : F2) (c : F2 → F2 → ℂ) :
    let B := surfaceLogicalBlock m
    Pauli.toMatrix (cnotCorr B (SurfaceQubit m) B m₁ m₂ m₃) *ᵥ
        (Pauli.measProj (cnotZA (SurfaceQubit m) B (SurfaceQubit m)) m₃ *ᵥ
          (Pauli.measProj (cnotXX (SurfaceQubit m) B B) m₂ *ᵥ
            (Pauli.measProj (cnotZZ B B (SurfaceQubit m)) m₁ *ᵥ
              (∑ a : F2, ∑ b : F2, c a b • tensorTri (B.ket a) B.ketPlus (B.ket b))))) =
      (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) •
        (∑ a : F2, ∑ b : F2, c a b • tensorTri (B.ket a) (B.ket m₃) (B.ket (b + a))) :=
  latticeSurgeryCNOT_exact (surfaceLogicalBlock m) (surfaceLogicalBlock m)
    (surfaceLogicalBlock m) m₁ m₂ m₃ c

/-- Lattice-surgery `T`-gate magic-state injection instantiated on two `surfaceCode m` patches. -/
theorem surfaceCode_latticeSurgeryT (m : ℕ) (m₁ m₂ : F2) (α β : ℂ) :
    let BD := surfaceLogicalBlock m
    let BM := surfaceLogicalBlockLeft m
    tInjectCorr BD (SurfaceQubit m) m₁ m₂ *ᵥ
        (Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ
          (Pauli.measProj (zzOp BD BM) m₁ *ᵥ
            tensorSum (α • BD.ket 0 + β • BD.ket 1) BM.ketT)) =
      ((1 / 2 : ℂ) *
        (if m₁ = 0 then (1 : ℂ)
         else (-1 : ℂ) ^ m₂.val * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))) •
        tensorSum (BD.logT *ᵥ (α • BD.ket 0 + β • BD.ket 1)) (BM.ketX m₂) :=
  latticeSurgeryT_exact (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m) m₁ m₂ α β

/-- Lattice-surgery `S`-gate magic-state injection instantiated on two `surfaceCode m` patches. -/
theorem surfaceCode_latticeSurgeryS (m : ℕ) (m₁ m₂ : F2) (α β : ℂ) :
    let BD := surfaceLogicalBlock m
    let BM := surfaceLogicalBlockLeft m
    sInjectCorr BD (SurfaceQubit m) m₁ m₂ *ᵥ
        (Pauli.measProj (blockPauli 1 BM.logX) m₂ *ᵥ
          (Pauli.measProj (zzOp BD BM) m₁ *ᵥ
            tensorSum (α • BD.ket 0 + β • BD.ket 1) BM.ketY)) =
      ((1 / 2 : ℂ) *
        (if m₁ = 0 then (1 : ℂ) else (-1 : ℂ) ^ m₂.val * Complex.I)) •
        tensorSum (BD.logS *ᵥ (α • BD.ket 0 + β • BD.ket 1)) (BM.ketX m₂) :=
  latticeSurgeryS_exact (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m) m₁ m₂ α β

/-! #### Explicit side-by-side seam merge check matrices on two `surfaceCode m` patches -/

/-- The qubit register of two side-by-side `surfaceCode m` patches joined across a seam with `m`
intermediate seam ancilla qubits: `(Copy1 ⊕ Copy2) ⊕ SeamAnc`. -/
abbrev SurfaceMergeQubit (m : ℕ) : Type :=
  (SurfaceQubit m ⊕ SurfaceQubit m) ⊕ Fin m

/-- Index type of merged `X`-checks: Copy 1 `X`-checks (boundary column `c = m` extended to seam
ancillas) and Copy 2 `X`-checks (boundary column `c = 0` extended to seam ancillas). -/
abbrev SurfaceMergeXCheck (m : ℕ) : Type :=
  (Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1))

/-- Index type of merged `Z`-checks: Copy 1 `Z`-checks, Copy 2 `Z`-checks, and the `m + 1` local
weight-3/4 seam `Z`-checks bridging the two boundaries. -/
abbrev SurfaceMergeZCheck (m : ℕ) : Type :=
  ((Fin (m + 1) × Fin m) ⊕ (Fin (m + 1) × Fin m)) ⊕ Fin (m + 1)

/-- Explicit merged `X`-check matrix `surfaceMergeHX m` for two side-by-side `surfaceCode m`
patches: interior `X`-checks are unchanged, while boundary `X`-checks at Copy 1 column `c = m`
and Copy 2 column `c = 0` couple to seam ancilla qubit `i` (keeping check weight `≤ 4` and making
their sum the seam-bridging merged boundary `X`-check). -/
def surfaceMergeHX (m : ℕ) : Matrix (SurfaceMergeXCheck m) (SurfaceMergeQubit m) F2 :=
  Matrix.of fun row q =>
    match row, q with
    | Sum.inl (i, c), Sum.inl (Sum.inl q₁) =>
        hgpHX (openRepCheck m) (openRepCheck m) (i, c) q₁
    | Sum.inl _, Sum.inl (Sum.inr _) => 0
    | Sum.inl (i, c), Sum.inr i' =>
        if i = i' ∧ c = Fin.last m then 1 else 0
    | Sum.inr _, Sum.inl (Sum.inl _) => 0
    | Sum.inr (i, c), Sum.inl (Sum.inr q₂) =>
        hgpHX (openRepCheck m) (openRepCheck m) (i, c) q₂
    | Sum.inr (i, c), Sum.inr i' =>
        if i = i' ∧ c = 0 then 1 else 0

/-- Explicit merged `Z`-check matrix `surfaceMergeHZ m` for two side-by-side `surfaceCode m`
patches: all original `Z`-checks of Copy 1 and Copy 2 are preserved, and `m + 1` local weight-3/4
seam `Z`-checks `Sum.inr r` bridge Copy 1's boundary qubit `(r, m)`, Copy 2's boundary qubit
`(r, 0)`, and the adjacent seam ancilla qubits `i` with `r ∈ {i, i + 1}`. -/
def surfaceMergeHZ (m : ℕ) : Matrix (SurfaceMergeZCheck m) (SurfaceMergeQubit m) F2 :=
  Matrix.of fun row q =>
    match row, q with
    | Sum.inl (Sum.inl (r, j)), Sum.inl (Sum.inl q₁) =>
        hgpHZ (openRepCheck m) (openRepCheck m) (r, j) q₁
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => 0
    | Sum.inl (Sum.inl _), Sum.inr _ => 0
    | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr (r, j)), Sum.inl (Sum.inr q₂) =>
        hgpHZ (openRepCheck m) (openRepCheck m) (r, j) q₂
    | Sum.inl (Sum.inr _), Sum.inr _ => 0
    | Sum.inr r, Sum.inl (Sum.inl (Sum.inl (r', c))) =>
        if r = r' ∧ c = Fin.last m then 1 else 0
    | Sum.inr _, Sum.inl (Sum.inl (Sum.inr _)) => 0
    | Sum.inr r, Sum.inl (Sum.inr (Sum.inl (r', c))) =>
        if r = r' ∧ c = 0 then 1 else 0
    | Sum.inr _, Sum.inl (Sum.inr (Sum.inr _)) => 0
    | Sum.inr r, Sum.inr i =>
        openRepCheck m i r

/-! #### Coordinate isomorphism with `HGP(openRepCheck m, openRepCheck (2 * m + 1))` -/

private def colEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin (2 * m + 2) where
  toFun
    | Sum.inl c => ⟨c.val, by omega⟩
    | Sum.inr c => ⟨m + 1 + c.val, by omega⟩
  invFun c :=
    if h : c.val < m + 1 then Sum.inl ⟨c.val, h⟩
    else Sum.inr ⟨c.val - (m + 1), by omega⟩
  left_inv
    | Sum.inl c => by simp [c.isLt]
    | Sum.inr c => by
      have h : ¬ (m + 1 + c.val < m + 1) := by omega
      simp [h]
  right_inv c := by
    by_cases h : c.val < m + 1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp
      omega

private def dualColEquiv (m : ℕ) : (Fin m ⊕ Fin m) ⊕ Unit ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl (Sum.inl j) => ⟨j.val, by omega⟩
    | Sum.inl (Sum.inr j) => ⟨m + 1 + j.val, by omega⟩
    | Sum.inr () => ⟨m, by omega⟩
  invFun j :=
    if h1 : j.val < m then Sum.inl (Sum.inl ⟨j.val, h1⟩)
    else if h2 : j.val = m then Sum.inr ()
    else Sum.inl (Sum.inr ⟨j.val - (m + 1), by omega⟩)
  left_inv
    | Sum.inl (Sum.inl j) => by simp [j.isLt]
    | Sum.inl (Sum.inr j) => by
      have h1 : ¬ (m + 1 + j.val < m) := by omega
      have h2 : ¬ (m + 1 + j.val = m) := by omega
      simp [h1, h2]
    | Sum.inr () => by simp
  right_inv j := by
    by_cases h1 : j.val < m
    · simp [h1]
    · by_cases h2 : j.val = m
      · dsimp only
        rw [dite_eq_right h1, dite_eq_left h2]
        ext; exact h2.symm
      · simp only [h1, h2, ↓reduceDIte]
        ext; dsimp; omega

/-- Equivalence identifying `SurfaceMergeQubit m` with the qubit register of the wide hypergraph
product `CSSCode.hgp (openRepCheck m) (openRepCheck (2 * m + 1))`. -/
def surfaceMergeQubitEquiv (m : ℕ) :
    SurfaceMergeQubit m ≃ ((Fin (m + 1) × Fin (2 * m + 2)) ⊕ (Fin m × Fin (2 * m + 1))) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (r, c))) => Sum.inl (r, colEquiv m (Sum.inl c))
    | Sum.inl (Sum.inl (Sum.inr (i, j))) => Sum.inr (i, dualColEquiv m (Sum.inl (Sum.inl j)))
    | Sum.inl (Sum.inr (Sum.inl (r, c))) => Sum.inl (r, colEquiv m (Sum.inr c))
    | Sum.inl (Sum.inr (Sum.inr (i, j))) => Sum.inr (i, dualColEquiv m (Sum.inl (Sum.inr j)))
    | Sum.inr i => Sum.inr (i, dualColEquiv m (Sum.inr ()))
  invFun
    | Sum.inl (r, c) =>
        match (colEquiv m).symm c with
        | Sum.inl c₁ => Sum.inl (Sum.inl (Sum.inl (r, c₁)))
        | Sum.inr c₂ => Sum.inl (Sum.inr (Sum.inl (r, c₂)))
    | Sum.inr (i, j) =>
        match (dualColEquiv m).symm j with
        | Sum.inl (Sum.inl j₁) => Sum.inl (Sum.inl (Sum.inr (i, j₁)))
        | Sum.inl (Sum.inr j₂) => Sum.inl (Sum.inr (Sum.inr (i, j₂)))
        | Sum.inr () => Sum.inr i
  left_inv
    | Sum.inl (Sum.inl (Sum.inl (r, c))) => by simp
    | Sum.inl (Sum.inl (Sum.inr (i, j))) => by simp
    | Sum.inl (Sum.inr (Sum.inl (r, c))) => by simp
    | Sum.inl (Sum.inr (Sum.inr (i, j))) => by simp
    | Sum.inr i => by simp
  right_inv
    | Sum.inl (r, c) => by
      rcases h : (colEquiv m).symm c with c₁ | c₂
      · dsimp only
        rw [h]
        dsimp only
        rw [← h, Equiv.apply_symm_apply]
      · dsimp only
        rw [h]
        dsimp only
        rw [← h, Equiv.apply_symm_apply]
    | Sum.inr (i, j) => by
      rcases h : (dualColEquiv m).symm j with (j₁ | j₂) | ⟨⟩
      · dsimp only
        rw [h]
        dsimp only
        rw [← h, Equiv.apply_symm_apply]
      · dsimp only
        rw [h]
        dsimp only
        rw [← h, Equiv.apply_symm_apply]
      · dsimp only
        rw [h]
        dsimp only
        rw [← h, Equiv.apply_symm_apply]

/-- Equivalence matching `SurfaceMergeXCheck m` to the `X`-check rows of
`hgpHX (openRepCheck m) (openRepCheck (2 * m + 1))`. -/
def surfaceMergeXCheckEquiv (m : ℕ) :
    SurfaceMergeXCheck m ≃ Fin m × Fin (2 * m + 2) where
  toFun
    | Sum.inl (i, c) => (i, colEquiv m (Sum.inl c))
    | Sum.inr (i, c) => (i, colEquiv m (Sum.inr c))
  invFun p :=
    match (colEquiv m).symm p.2 with
    | Sum.inl c => Sum.inl (p.1, c)
    | Sum.inr c => Sum.inr (p.1, c)
  left_inv
    | Sum.inl (i, c) => by simp
    | Sum.inr (i, c) => by simp
  right_inv p := by
    rcases h : (colEquiv m).symm p.2 with c | c
    · dsimp only
      rw [h]
      dsimp only
      rw [← h, Equiv.apply_symm_apply]
    · dsimp only
      rw [h]
      dsimp only
      rw [← h, Equiv.apply_symm_apply]

/-- Equivalence matching `SurfaceMergeZCheck m` to the `Z`-check rows of
`hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1))`. -/
def surfaceMergeZCheckEquiv (m : ℕ) :
    SurfaceMergeZCheck m ≃ Fin (m + 1) × Fin (2 * m + 1) where
  toFun
    | Sum.inl (Sum.inl (r, j)) => (r, dualColEquiv m (Sum.inl (Sum.inl j)))
    | Sum.inl (Sum.inr (r, j)) => (r, dualColEquiv m (Sum.inl (Sum.inr j)))
    | Sum.inr r => (r, dualColEquiv m (Sum.inr ()))
  invFun p :=
    match (dualColEquiv m).symm p.2 with
    | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl (p.1, j))
    | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr (p.1, j))
    | Sum.inr () => Sum.inr p.1
  left_inv
    | Sum.inl (Sum.inl (r, j)) => by simp
    | Sum.inl (Sum.inr (r, j)) => by simp
    | Sum.inr r => by simp
  right_inv p := by
    rcases h : (dualColEquiv m).symm p.2 with (j | j) | ⟨⟩
    · dsimp only
      rw [h]
      dsimp only
      rw [← h, Equiv.apply_symm_apply]
    · dsimp only
      rw [h]
      dsimp only
      rw [← h, Equiv.apply_symm_apply]
    · dsimp only
      rw [h]
      dsimp only
      rw [← h, Equiv.apply_symm_apply]

/-- `surfaceMergeHX m` coincides with `hgpHX (openRepCheck m) (openRepCheck (2 * m + 1))` up to
the explicit coordinate equivalences `surfaceMergeXCheckEquiv m` and `surfaceMergeQubitEquiv m`. -/
theorem surfaceMergeHX_eq_submatrix_hgpHX (m : ℕ) :
    surfaceMergeHX m =
      (hgpHX (openRepCheck m) (openRepCheck (2 * m + 1))).submatrix
        (surfaceMergeXCheckEquiv m) (surfaceMergeQubitEquiv m) := by
  ext row q
  rcases row with ⟨i, c⟩ | ⟨i, c⟩ <;>
    rcases q with (((⟨r', c'⟩ | ⟨i', j'⟩) | (⟨r', c'⟩ | ⟨i', j'⟩)) | i')
  · -- inl (i, c) on Copy1 primal (r', c')
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inl]
    have hiff : (colEquiv m (Sum.inl c) = colEquiv m (Sum.inl c')) ↔ c = c' := by
      simp
    simp [hiff]
  · -- inl (i, c) on Copy1 dual (i', j')
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inr, openRepCheck, colEquiv,
      dualColEquiv]
  · -- inl (i, c) on Copy2 primal (r', c')
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inl]
    have hne : colEquiv m (Sum.inl c) ≠ colEquiv m (Sum.inr c') := fun h =>
      Sum.inl_ne_inr ((colEquiv m).injective h)
    simp [hne]
  · -- inl (i, c) on Copy2 dual (i', j')
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inr, openRepCheck, colEquiv,
      dualColEquiv]
    have h1 : c.val ≠ m + 1 + j'.val := by omega
    have h2 : c.val ≠ m + 1 + j'.val + 1 := by omega
    simp [h1, h2]
  · -- inl (i, c) on seam ancilla i'
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inr, openRepCheck, colEquiv,
      dualColEquiv]
    have hiff : (c.val = m ∨ c.val = m + 1) ↔ c = Fin.last m := by
      constructor
      · rintro (h | h)
        · exact Fin.ext h
        · omega
      · rintro rfl; left; rfl
    by_cases hi : i = i' <;> simp [hi, hiff]
  · -- inr (i, c) on Copy1 primal (r', c')
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inl]
    have hne : colEquiv m (Sum.inr c) ≠ colEquiv m (Sum.inl c') := fun h =>
      Sum.inr_ne_inl ((colEquiv m).injective h)
    simp [hne]
  · -- inr (i, c) on Copy1 dual (i', j')
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inr, openRepCheck, colEquiv,
      dualColEquiv]
    have h1 : m + 1 + c.val ≠ j'.val := by omega
    have h2 : m + 1 + c.val ≠ j'.val + 1 := by omega
    simp [h1, h2]
  · -- inr (i, c) on Copy2 primal (r', c')
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inl]
    have hiff : (colEquiv m (Sum.inr c) = colEquiv m (Sum.inr c')) ↔ c = c' := by
      simp
    simp [hiff]
  · -- inr (i, c) on Copy2 dual (i', j')
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inr, openRepCheck, colEquiv,
      dualColEquiv]
    have hiff : m + 1 + c.val = m + 1 + j'.val + 1 ↔ c.val = j'.val + 1 := by omega
    simp [hiff]
  · -- inr (i, c) on seam ancilla i'
    simp only [surfaceMergeHX, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeXCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHX_apply_inr, openRepCheck, colEquiv,
      dualColEquiv]
    have h1 : m + 1 + c.val ≠ m := by omega
    by_cases hi : i = i' <;> simp [hi, h1]

/-- `surfaceMergeHZ m` coincides with `hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1))` up to
the explicit coordinate equivalences `surfaceMergeZCheckEquiv m` and `surfaceMergeQubitEquiv m`. -/
theorem surfaceMergeHZ_eq_submatrix_hgpHZ (m : ℕ) :
    surfaceMergeHZ m =
      (hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1))).submatrix
        (surfaceMergeZCheckEquiv m) (surfaceMergeQubitEquiv m) := by
  ext row q
  rcases row with ((⟨r, j⟩ | ⟨r, j⟩) | r) <;>
    rcases q with (((⟨r', c'⟩ | ⟨i', j'⟩) | (⟨r', c'⟩ | ⟨i', j'⟩)) | i')
  · -- Copy1 Z-check (r, j) on Copy1 primal (r', c')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inl, openRepCheck, colEquiv,
      dualColEquiv]
  · -- Copy1 Z-check (r, j) on Copy1 dual (i', j')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr]
    have hiff : dualColEquiv m (Sum.inl (Sum.inl j)) = dualColEquiv m (Sum.inl (Sum.inl j')) ↔
        j = j' := by simp
    simp [hiff]
  · -- Copy1 Z-check (r, j) on Copy2 primal (r', c')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inl, openRepCheck, colEquiv,
      dualColEquiv]
    have h1 : m + 1 + c'.val ≠ j.val := by omega
    have h2 : m + 1 + c'.val ≠ j.val + 1 := by omega
    simp [h1, h2]
  · -- Copy1 Z-check (r, j) on Copy2 dual (i', j')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr]
    have hne : dualColEquiv m (Sum.inl (Sum.inl j)) ≠ dualColEquiv m (Sum.inl (Sum.inr j')) :=
      fun h => Sum.inl_ne_inr (Sum.inl.inj ((dualColEquiv m).injective h))
    simp [hne]
  · -- Copy1 Z-check (r, j) on seam ancilla i'
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr]
    have hne : dualColEquiv m (Sum.inl (Sum.inl j)) ≠ dualColEquiv m (Sum.inr ()) :=
      fun h => Sum.inl_ne_inr ((dualColEquiv m).injective h)
    simp [hne]
  · -- Copy2 Z-check (r, j) on Copy1 primal (r', c')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inl, openRepCheck, colEquiv,
      dualColEquiv]
    have h1 : c'.val ≠ m + 1 + j.val := by omega
    have h2 : c'.val ≠ m + 1 + j.val + 1 := by omega
    simp [h1, h2]
  · -- Copy2 Z-check (r, j) on Copy1 dual (i', j')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr]
    have hne : dualColEquiv m (Sum.inl (Sum.inr j)) ≠ dualColEquiv m (Sum.inl (Sum.inl j')) :=
      fun h => Sum.inr_ne_inl (Sum.inl.inj ((dualColEquiv m).injective h))
    simp [hne]
  · -- Copy2 Z-check (r, j) on Copy2 primal (r', c')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inl, openRepCheck, colEquiv,
      dualColEquiv]
    have hiff : m + 1 + c'.val = m + 1 + j.val + 1 ↔ c'.val = j.val + 1 := by omega
    simp [hiff]
  · -- Copy2 Z-check (r, j) on Copy2 dual (i', j')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr]
    have hiff : dualColEquiv m (Sum.inl (Sum.inr j)) = dualColEquiv m (Sum.inl (Sum.inr j')) ↔
        j = j' := by simp
    simp [hiff]
  · -- Copy2 Z-check (r, j) on seam ancilla i'
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr]
    have hne : dualColEquiv m (Sum.inl (Sum.inr j)) ≠ dualColEquiv m (Sum.inr ()) :=
      fun h => Sum.inl_ne_inr ((dualColEquiv m).injective h)
    simp [hne]
  · -- Seam Z-check r on Copy1 primal (r', c')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inl, openRepCheck, colEquiv,
      dualColEquiv]
    have hiff : (c'.val = m ∨ c'.val = m + 1) ↔ c' = Fin.last m := by
      constructor
      · rintro (h | h)
        · exact Fin.ext h
        · omega
      · rintro rfl; left; rfl
    by_cases hr : r = r' <;> simp [hr, hiff]
  · -- Seam Z-check r on Copy1 dual (i', j')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr]
    have hne : dualColEquiv m (Sum.inr ()) ≠ dualColEquiv m (Sum.inl (Sum.inl j')) :=
      fun h => Sum.inr_ne_inl ((dualColEquiv m).injective h)
    simp [hne]
  · -- Seam Z-check r on Copy2 primal (r', c')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inl, openRepCheck, colEquiv,
      dualColEquiv]
    have h1 : m + 1 + c'.val ≠ m := by omega
    by_cases hr : r = r' <;> simp [hr, h1]
  · -- Seam Z-check r on Copy2 dual (i', j')
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr]
    have hne : dualColEquiv m (Sum.inr ()) ≠ dualColEquiv m (Sum.inl (Sum.inr j')) :=
      fun h => Sum.inr_ne_inl ((dualColEquiv m).injective h)
    simp [hne]
  · -- Seam Z-check r on seam ancilla i'
    simp only [surfaceMergeHZ, Matrix.of_apply, Matrix.submatrix_apply, surfaceMergeZCheckEquiv,
      surfaceMergeQubitEquiv, Equiv.coe_fn_mk, hgpHZ_apply_inr, ↓reduceIte]

/-- **CSS orthogonality of the surface-code seam merge**:
`surfaceMergeHX m * (surfaceMergeHZ m)ᵀ = 0`. -/
theorem surfaceMerge_css (m : ℕ) :
    surfaceMergeHX m * (surfaceMergeHZ m)ᵀ = 0 := by
  rw [surfaceMergeHX_eq_submatrix_hgpHX, surfaceMergeHZ_eq_submatrix_hgpHZ]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.zero_apply]
  have hsum :
      (∑ q : SurfaceMergeQubit m,
        hgpHX (openRepCheck m) (openRepCheck (2 * m + 1)) (surfaceMergeXCheckEquiv m i)
          (surfaceMergeQubitEquiv m q) *
        hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1)) (surfaceMergeZCheckEquiv m j)
          (surfaceMergeQubitEquiv m q)) =
      (hgpHX (openRepCheck m) (openRepCheck (2 * m + 1)) *
        (hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1)))ᵀ)
          (surfaceMergeXCheckEquiv m i) (surfaceMergeZCheckEquiv m j) := by
    rw [Matrix.mul_apply]
    exact Fintype.sum_equiv (surfaceMergeQubitEquiv m) _ _ fun _ => rfl
  rw [hsum, hgpHX_mul_hgpHZ_transpose, Matrix.zero_apply]

/-- The merged surface CSS code on two side-by-side `surfaceCode m` patches plus `m` seam ancilla
qubits. -/
def surfaceMergeCode (m : ℕ) : CSSCode (SurfaceMergeQubit m) :=
  CSSCode.ofCheck (surfaceMergeHX m) (surfaceMergeHZ m) (surfaceMerge_css m)

/-- **Seam product equals joint logical `Z̄₁ ⊕ Z̄₂`**: the `F2`-sum of the `m + 1` local seam
`Z`-checks cancels all `m` seam ancilla qubits and equals the exact joint logical operator
`surfaceZLogRight m ⊕ surfaceZLogLeft m ⊕ 0`. -/
theorem surfaceMerge_seam_prod_eq_ZZ (m : ℕ) :
    (∑ r : Fin (m + 1), (surfaceMergeHZ m).row (Sum.inr r)) =
      Sum.elim (Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)) 0 := by
  funext q
  simp only [Finset.sum_apply, Matrix.row_apply]
  rcases q with (((⟨r', c'⟩ | ⟨i', j'⟩) | (⟨r', c'⟩ | ⟨i', j'⟩)) | i')
  · -- Copy1 primal (r', c')
    simp only [surfaceMergeHZ, Matrix.of_apply, Sum.elim_inl, surfaceZLogRight]
    rw [Finset.sum_eq_single r']
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ r') h
  · -- Copy1 dual
    simp [surfaceMergeHZ, surfaceZLogRight]
  · -- Copy2 primal (r', c')
    simp only [surfaceMergeHZ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, surfaceZLogLeft]
    rw [Finset.sum_eq_single r']
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ r') h
  · -- Copy2 dual
    simp [surfaceMergeHZ, surfaceZLogLeft]
  · -- Seam ancilla i': appears in exactly r = i'.castSucc and r = i'.succ, so 1 + 1 = 0
    simp only [surfaceMergeHZ, Matrix.of_apply, Sum.elim_inr, Pi.zero_apply]
    have hne : i'.castSucc ≠ i'.succ := fun h => by
      have := congrArg Fin.val h; simp at this
    have hsupp : ∀ r : Fin (m + 1), r ∉ ({i'.castSucc, i'.succ} : Finset (Fin (m + 1))) →
        openRepCheck m i' r = 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have h1 : r.val ≠ i'.val := fun h => hr.1 (Fin.ext h)
      have h2 : r.val ≠ i'.val + 1 := fun h => hr.2 (Fin.ext h)
      simp [openRepCheck, h1, h2]
    rw [← Finset.sum_subset (Finset.subset_univ {i'.castSucc, i'.succ})
      (fun r _ hr => hsupp r hr), Finset.sum_pair hne]
    simp [openRepCheck, F2.add_self]

/-- Pauli-group product form of `surfaceMerge_seam_prod_eq_ZZ`: the commuting product of the
`m + 1` local seam `Z`-check Pauli operators equals `Pauli.ofZ (Z̄₁ ⊕ Z̄₂ ⊕ 0)`. -/
theorem surfaceMerge_seam_noncommProd_eq_ZZ (m : ℕ)
    (hcomm : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).Pairwise
      (Function.onFun Commute
        (fun r => (Pauli.ofZ ((surfaceMergeHZ m).row (Sum.inr r)) :
          Pauli (SurfaceMergeQubit m))))) :
    (Finset.univ : Finset (Fin (m + 1))).noncommProd
        (fun r => (Pauli.ofZ ((surfaceMergeHZ m).row (Sum.inr r)) : Pauli (SurfaceMergeQubit m)))
        hcomm =
      Pauli.ofZ
        (Sum.elim (Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)) (0 : Fin m → F2)) := by
  have hprod : ∀ (S : Finset (Fin (m + 1)))
      (hc : (S : Set (Fin (m + 1))).Pairwise
        (Function.onFun Commute
          (fun r => (Pauli.ofZ ((surfaceMergeHZ m).row (Sum.inr r)) :
            Pauli (SurfaceMergeQubit m))))),
      S.noncommProd
          (fun r => (Pauli.ofZ ((surfaceMergeHZ m).row (Sum.inr r)) : Pauli (SurfaceMergeQubit m)))
          hc =
        Pauli.ofZ (∑ r ∈ S, (surfaceMergeHZ m).row (Sum.inr r)) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro hc
      rw [Finset.noncommProd_empty, Finset.sum_empty, GenPauli.ofZ_zero]
    | insert a S ha ih =>
      intro hc
      rw [Finset.noncommProd_insert_of_notMem S a _ hc ha,
        ih (hc.mono (Finset.subset_insert a S)), Finset.sum_insert ha, ← GenPauli.ofZ_add]
  rw [hprod Finset.univ hcomm, surfaceMerge_seam_prod_eq_ZZ]

/-- Pauli-group membership form of `surfaceMerge_seam_prod_eq_ZZ`: `Z̄₁ ⊗ Z̄₂ ⊗ I_anc` belongs to
`(surfaceMergeCode m).toStabCode`. -/
theorem surfaceMerge_ZZ_mem_stab (m : ℕ) :
    Pauli.ofZ (Sum.elim (Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)) (0 : Fin m → F2)) ∈
      (surfaceMergeCode m).toStabCode := by
  rw [CSSCode.ofZ_mem_toStabCode_iff, ← surfaceMerge_seam_prod_eq_ZZ]
  exact Submodule.sum_mem _ fun r _ => LinearCode.row_mem_ofGenerator (surfaceMergeHZ m) (Sum.inr r)

/-- For every `i : Fin m`, summing the two adjacent boundary `X`-checks across the seam cancels
seam ancilla `i`, yielding the merged boundary `X`-check `X₁(i, m) ⊕ X₂(i, 0) ⊕ 0` inside
`(surfaceMergeCode m).C_X`. -/
theorem surfaceMerge_boundaryX_sum_mem (m : ℕ) (i : Fin m) :
    (surfaceMergeHX m).row (Sum.inl (i, Fin.last m)) +
      (surfaceMergeHX m).row (Sum.inr (i, 0)) =
      Sum.elim
        (Sum.elim ((hgpHX (openRepCheck m) (openRepCheck m)).row (i, Fin.last m))
          ((hgpHX (openRepCheck m) (openRepCheck m)).row (i, 0)))
        0 ∧
    Sum.elim
        (Sum.elim ((hgpHX (openRepCheck m) (openRepCheck m)).row (i, Fin.last m))
          ((hgpHX (openRepCheck m) (openRepCheck m)).row (i, 0)))
        0 ∈ (surfaceMergeCode m).C_X := by
  have heq : (surfaceMergeHX m).row (Sum.inl (i, Fin.last m)) +
      (surfaceMergeHX m).row (Sum.inr (i, 0)) =
      Sum.elim
        (Sum.elim ((hgpHX (openRepCheck m) (openRepCheck m)).row (i, Fin.last m))
          ((hgpHX (openRepCheck m) (openRepCheck m)).row (i, 0)))
        0 := by
    funext q
    rcases q with ((q₁ | q₂) | i')
    · simp [surfaceMergeHX, Matrix.row]
    · simp [surfaceMergeHX, Matrix.row]
    · by_cases hi : i = i' <;> simp [surfaceMergeHX, Matrix.row, hi, F2.add_self]
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact Submodule.add_mem _
    (LinearCode.row_mem_ofGenerator (surfaceMergeHX m) (Sum.inl (i, Fin.last m)))
    (LinearCode.row_mem_ofGenerator (surfaceMergeHX m) (Sum.inr (i, 0)))

private theorem rank_submatrix_equiv' {m' n' m n : Type*} [Finite n'] [Finite n]
    (H : Matrix m n F2) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (H.submatrix e₁ e₂).rank = H.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le H e₁ e₂) ?_
  have h := Matrix.rank_submatrix_le (H.submatrix e₁ e₂) e₁.symm e₂.symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h
  exact h

/-- **Exact logical-qubit count of the merged surface code (`k : 1 + 1 → 1`)**:
`(surfaceMergeCode m).toStabCode.numLogical = 1`. -/
theorem surfaceMerge_numLogical_eq_one (m : ℕ) :
    (surfaceMergeCode m).toStabCode.numLogical = 1 := by
  have hnum := CSSCode.numLogical_ofCheck_add (surfaceMergeHX m) (surfaceMergeHZ m)
    (surfaceMerge_css m)
  have hnum_wide := CSSCode.numLogical_ofCheck_add
    (hgpHX (openRepCheck m) (openRepCheck (2 * m + 1)))
    (hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1)))
    (hgpHX_mul_hgpHZ_transpose (openRepCheck m) (openRepCheck (2 * m + 1)))
  have hwide_k :
      (CSSCode.hgp (openRepCheck m) (openRepCheck (2 * m + 1))).toStabCode.numLogical = 1 := by
    rw [CSSCode.numLogical_hgp, finrank_ofCheck_openRepCheck, finrank_ofCheck_openRepCheck,
      finrank_ofCheck_openRepCheck_transpose, finrank_ofCheck_openRepCheck_transpose]
  have hrX : (surfaceMergeHX m).rank =
      (hgpHX (openRepCheck m) (openRepCheck (2 * m + 1))).rank := by
    rw [surfaceMergeHX_eq_submatrix_hgpHX]
    exact rank_submatrix_equiv' _ (surfaceMergeXCheckEquiv m) (surfaceMergeQubitEquiv m)
  have hrZ : (surfaceMergeHZ m).rank =
      (hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1))).rank := by
    rw [surfaceMergeHZ_eq_submatrix_hgpHZ]
    exact rank_submatrix_equiv' _ (surfaceMergeZCheckEquiv m) (surfaceMergeQubitEquiv m)
  have hcard : Fintype.card (SurfaceMergeQubit m) =
      Fintype.card ((Fin (m + 1) × Fin (2 * m + 1 + 1)) ⊕ (Fin m × Fin (2 * m + 1))) :=
    Fintype.card_congr (surfaceMergeQubitEquiv m)
  rw [hrX, hrZ, hcard] at hnum
  change (CSSCode.hgp (openRepCheck m) (openRepCheck (2 * m + 1))).toStabCode.numLogical + _ + _ =
    _ at hnum_wide
  rw [hwide_k] at hnum_wide
  change (surfaceMergeCode m).toStabCode.numLogical + _ + _ = _ at hnum
  omega

/-- Every `X`-check of the merged surface code has weight at most `4` (LDPC sparsity). -/
theorem surfaceMerge_rowWeightLe_X (m : ℕ) : (surfaceMergeHX m).RowWeightLe 4 := by
  intro i
  have hrow : (surfaceMergeHX m).row i =
      (hgpHX (openRepCheck m) (openRepCheck (2 * m + 1))).row (surfaceMergeXCheckEquiv m i) ∘
        surfaceMergeQubitEquiv m := by
    funext q
    rw [Matrix.row_apply, surfaceMergeHX_eq_submatrix_hgpHX]
    rfl
  rw [hrow, hammingNorm_comp_equiv]
  exact rowWeightLe_hgpHX (rowWeightLe_openRepCheck m) (colWeightLe_openRepCheck (2 * m + 1)) _

/-- Every `Z`-check of the merged surface code (including all `m + 1` seam `Z`-checks) has weight
at most `4` (LDPC sparsity). -/
theorem surfaceMerge_rowWeightLe_Z (m : ℕ) : (surfaceMergeHZ m).RowWeightLe 4 := by
  intro i
  have hrow : (surfaceMergeHZ m).row i =
      (hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1))).row (surfaceMergeZCheckEquiv m i) ∘
        surfaceMergeQubitEquiv m := by
    funext q
    rw [Matrix.row_apply, surfaceMergeHZ_eq_submatrix_hgpHZ]
    rfl
  rw [hrow, hammingNorm_comp_equiv]
  exact rowWeightLe_hgpHZ (colWeightLe_openRepCheck m) (rowWeightLe_openRepCheck (2 * m + 1)) _

/-- Every physical qubit participates in at most `2` `X`-checks of the merged surface code. -/
theorem surfaceMerge_colWeightLe_X (m : ℕ) : (surfaceMergeHX m).ColWeightLe 2 := by
  intro q
  have hcol : (surfaceMergeHX m).col q =
      (hgpHX (openRepCheck m) (openRepCheck (2 * m + 1))).col (surfaceMergeQubitEquiv m q) ∘
        surfaceMergeXCheckEquiv m := by
    funext i
    rw [Matrix.col_apply, surfaceMergeHX_eq_submatrix_hgpHX]
    rfl
  rw [hcol, hammingNorm_comp_equiv]
  exact colWeightLe_hgpHX (colWeightLe_openRepCheck m) (rowWeightLe_openRepCheck (2 * m + 1)) _

/-- Every physical qubit participates in at most `2` `Z`-checks of the merged surface code. -/
theorem surfaceMerge_colWeightLe_Z (m : ℕ) : (surfaceMergeHZ m).ColWeightLe 2 := by
  intro q
  have hcol : (surfaceMergeHZ m).col q =
      (hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1))).col (surfaceMergeQubitEquiv m q) ∘
        surfaceMergeZCheckEquiv m := by
    funext i
    rw [Matrix.col_apply, surfaceMergeHZ_eq_submatrix_hgpHZ]
    rfl
  rw [hcol, hammingNorm_comp_equiv]
  exact colWeightLe_hgpHZ (rowWeightLe_openRepCheck m) (colWeightLe_openRepCheck (2 * m + 1)) _

private theorem surfaceMerge_xDistGE_iff (m d : ℕ) :
    (surfaceMergeCode m).XDistGE d ↔
      (CSSCode.hgp (openRepCheck m) (openRepCheck (2 * m + 1))).XDistGE d := by
  let eQ := surfaceMergeQubitEquiv m
  let eX := surfaceMergeXCheckEquiv m
  let eZ := surfaceMergeZCheckEquiv m
  let HX := hgpHX (openRepCheck m) (openRepCheck (2 * m + 1))
  let HZ := hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1))
  have hmul : ∀ v : SurfaceMergeQubit m → F2,
      surfaceMergeHZ m *ᵥ v = 0 ↔ HZ *ᵥ (v ∘ eQ.symm) = 0 := by
    intro v
    have hcomp : ∀ r : SurfaceMergeZCheck m,
        (surfaceMergeHZ m *ᵥ v) r = (HZ *ᵥ (v ∘ eQ.symm)) (eZ r) := by
      intro r
      simp only [Matrix.mulVec, dotProduct, surfaceMergeHZ_eq_submatrix_hgpHZ,
        Matrix.submatrix_apply]
      exact Fintype.sum_equiv eQ _ _ fun q => by simp [eQ, eZ, HZ]
    constructor
    · intro hv
      funext r'
      simpa using (hcomp (eZ.symm r')).symm.trans (congrFun hv (eZ.symm r'))
    · intro hv
      funext r
      exact (hcomp r).trans (congrFun hv (eZ r))
  have hgen : ∀ v : SurfaceMergeQubit m → F2,
      v ∈ LinearCode.ofGenerator (surfaceMergeHX m) ↔
        v ∘ eQ.symm ∈ LinearCode.ofGenerator HX := by
    intro v
    simp only [LinearCode.mem_ofGenerator]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ eX.symm, ?_⟩
      funext q'
      have h := congrFun hu (eQ.symm q')
      simp only [Matrix.vecMul, dotProduct, surfaceMergeHX_eq_submatrix_hgpHX,
        Matrix.submatrix_apply, Function.comp_apply] at h ⊢
      rw [← h]
      exact (Fintype.sum_equiv eX
        (fun i => u i * HX (eX i) (eQ (eQ.symm q')))
        (fun i' => u (eX.symm i') * HX i' q')
        (fun i => by simp [eX, eQ])).symm
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ eX, ?_⟩
      funext q
      have h := congrFun hu (eQ q)
      simp only [Matrix.vecMul, dotProduct, surfaceMergeHX_eq_submatrix_hgpHX,
        Matrix.submatrix_apply, Function.comp_apply] at h ⊢
      rw [eQ.symm_apply_apply] at h
      rw [← h]
      exact Fintype.sum_equiv eX
        (fun i => u (eX i) * HX (eX i) (eQ q))
        (fun i' => u i' * HX i' (eQ q))
        (fun _ => rfl)
  simp only [surfaceMergeCode, CSSCode.hgp, CSSCode.xDistGE_ofCheck_iff]
  constructor
  · intro h v hv hw
    have hv' : surfaceMergeHZ m *ᵥ (v ∘ eQ) = 0 :=
      (hmul (v ∘ eQ)).2 (by simpa [Function.comp_assoc] using hv)
    have hw' : hammingNorm (v ∘ eQ) < d := by rwa [hammingNorm_comp_equiv]
    have hmem := (hgen (v ∘ eQ)).1 (h (v ∘ eQ) hv' hw')
    simpa [Function.comp_assoc] using hmem
  · intro h v hv hw
    have hw' : hammingNorm (v ∘ eQ.symm) < d := by rwa [hammingNorm_comp_equiv]
    exact (hgen v).2 (h (v ∘ eQ.symm) ((hmul v).1 hv) hw')

private theorem surfaceMerge_zDistGE_iff (m d : ℕ) :
    (surfaceMergeCode m).ZDistGE d ↔
      (CSSCode.hgp (openRepCheck m) (openRepCheck (2 * m + 1))).ZDistGE d := by
  let eQ := surfaceMergeQubitEquiv m
  let eX := surfaceMergeXCheckEquiv m
  let eZ := surfaceMergeZCheckEquiv m
  let HX := hgpHX (openRepCheck m) (openRepCheck (2 * m + 1))
  let HZ := hgpHZ (openRepCheck m) (openRepCheck (2 * m + 1))
  have hmul : ∀ v : SurfaceMergeQubit m → F2,
      surfaceMergeHX m *ᵥ v = 0 ↔ HX *ᵥ (v ∘ eQ.symm) = 0 := by
    intro v
    have hcomp : ∀ r : SurfaceMergeXCheck m,
        (surfaceMergeHX m *ᵥ v) r = (HX *ᵥ (v ∘ eQ.symm)) (eX r) := by
      intro r
      simp only [Matrix.mulVec, dotProduct, surfaceMergeHX_eq_submatrix_hgpHX,
        Matrix.submatrix_apply]
      exact Fintype.sum_equiv eQ _ _ fun q => by simp [eQ, eX, HX]
    constructor
    · intro hv
      funext r'
      simpa using (hcomp (eX.symm r')).symm.trans (congrFun hv (eX.symm r'))
    · intro hv
      funext r
      exact (hcomp r).trans (congrFun hv (eX r))
  have hgen : ∀ v : SurfaceMergeQubit m → F2,
      v ∈ LinearCode.ofGenerator (surfaceMergeHZ m) ↔
        v ∘ eQ.symm ∈ LinearCode.ofGenerator HZ := by
    intro v
    simp only [LinearCode.mem_ofGenerator]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ eZ.symm, ?_⟩
      funext q'
      have h := congrFun hu (eQ.symm q')
      simp only [Matrix.vecMul, dotProduct, surfaceMergeHZ_eq_submatrix_hgpHZ,
        Matrix.submatrix_apply, Function.comp_apply] at h ⊢
      rw [← h]
      exact (Fintype.sum_equiv eZ
        (fun i => u i * HZ (eZ i) (eQ (eQ.symm q')))
        (fun i' => u (eZ.symm i') * HZ i' q')
        (fun i => by simp [eZ, eQ])).symm
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ eZ, ?_⟩
      funext q
      have h := congrFun hu (eQ q)
      simp only [Matrix.vecMul, dotProduct, surfaceMergeHZ_eq_submatrix_hgpHZ,
        Matrix.submatrix_apply, Function.comp_apply] at h ⊢
      rw [eQ.symm_apply_apply] at h
      rw [← h]
      exact Fintype.sum_equiv eZ
        (fun i => u (eZ i) * HZ (eZ i) (eQ q))
        (fun i' => u i' * HZ i' (eQ q))
        (fun _ => rfl)
  simp only [surfaceMergeCode, CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff]
  constructor
  · intro h v hv hw
    have hv' : surfaceMergeHX m *ᵥ (v ∘ eQ) = 0 :=
      (hmul (v ∘ eQ)).2 (by simpa [Function.comp_assoc] using hv)
    have hw' : hammingNorm (v ∘ eQ) < d := by rwa [hammingNorm_comp_equiv]
    have hmem := (hgen (v ∘ eQ)).1 (h (v ∘ eQ) hv' hw')
    simpa [Function.comp_assoc] using hmem
  · intro h v hv hw
    have hw' : hammingNorm (v ∘ eQ.symm) < d := by rwa [hammingNorm_comp_equiv]
    exact (hgen v).2 (h (v ∘ eQ.symm) ((hmul v).1 hv) hw')

private theorem enat_eq_of_forall_natCast_le_iff {a b : ℕ∞}
    (h : ∀ d : ℕ, (d : ℕ∞) ≤ a ↔ (d : ℕ∞) ≤ b) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe n =>
      have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := (h (n + 1)).1 le_top
      exact absurd (Nat.cast_le.1 h1) (by omega)
  | coe k =>
    cases b with
    | top =>
      have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := (h (k + 1)).2 le_top
      exact absurd (Nat.cast_le.1 h1) (by omega)
    | coe n =>
      have hkn : k ≤ n := Nat.cast_le.1 ((h k).1 le_rfl)
      have hnk : n ≤ k := Nat.cast_le.1 ((h n).2 le_rfl)
      exact congrArg Nat.cast (le_antisymm hkn hnk)

/-- The `X`-distance of the `ZZ`-merged surface code doubles to `2 * m + 2`. -/
theorem surfaceMerge_xDistance (m : ℕ) :
    (surfaceMergeCode m).xDistance = (2 * m + 2 : ℕ) := by
  have heq : (surfaceMergeCode m).xDistance =
      (CSSCode.hgp (openRepCheck m) (openRepCheck (2 * m + 1))).xDistance := by
    refine enat_eq_of_forall_natCast_le_iff fun d => ?_
    rw [CSSCode.le_xDistance_iff, CSSCode.le_xDistance_iff, surfaceMerge_xDistGE_iff]
  rw [heq]
  refine le_antisymm ?_ ?_
  · have hne : LinearCode.ofCheck (openRepCheck m) ≠ ⊥ := by
      intro h
      have hf := finrank_ofCheck_openRepCheck m
      rw [h, finrank_bot] at hf
      omega
    exact (CSSCode.xDistance_hgp_le_right _ _ hne).trans
      (by simpa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using
        (minDist_ofCheck_openRepCheck (2 * m + 1)).le)
  · have hlb := CSSCode.min_minDist_le_xDistance_hgp (openRepCheck m) (openRepCheck (2 * m + 1))
    rw [minDist_ofCheck_openRepCheck, ofCheck_openRepCheck_transpose_eq_bot,
      LinearCode.minDist_bot, min_top_right] at hlb
    simpa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using hlb

/-- The `Z`-distance of the `ZZ`-merged surface code stays equal to `m + 1`. -/
theorem surfaceMerge_zDistance (m : ℕ) :
    (surfaceMergeCode m).zDistance = (m + 1 : ℕ) := by
  have heq : (surfaceMergeCode m).zDistance =
      (CSSCode.hgp (openRepCheck m) (openRepCheck (2 * m + 1))).zDistance := by
    refine enat_eq_of_forall_natCast_le_iff fun d => ?_
    rw [CSSCode.le_zDistance_iff, CSSCode.le_zDistance_iff, surfaceMerge_zDistGE_iff]
  rw [heq]
  refine le_antisymm ?_ ?_
  · have hne : LinearCode.ofCheck (openRepCheck (2 * m + 1)) ≠ ⊥ := by
      intro h
      have hf := finrank_ofCheck_openRepCheck (2 * m + 1)
      rw [h, finrank_bot] at hf
      omega
    exact (CSSCode.zDistance_hgp_le_left _ _ hne).trans (minDist_ofCheck_openRepCheck m).le
  · have hlb := CSSCode.min_minDist_le_zDistance_hgp (openRepCheck m) (openRepCheck (2 * m + 1))
    rw [minDist_ofCheck_openRepCheck, ofCheck_openRepCheck_transpose_eq_bot,
      LinearCode.minDist_bot, min_top_right] at hlb
    exact hlb

/-- **Fault-tolerant distance preservation during surface-code seam merge**:
`(surfaceMergeCode m).toStabCode.distance = m + 1`. -/
theorem surfaceMerge_distance (m : ℕ) :
    (surfaceMergeCode m).toStabCode.distance = (m + 1 : ℕ) := by
  rw [CSSCode.distance_toStabCode, surfaceMerge_xDistance, surfaceMerge_zDistance,
    min_eq_right (Nat.cast_le.2 (by omega))]

/-- The merged logical `X̄` operator is the horizontal string `X̄₁ ⊕ X̄₂ ⊕ 0` spanning both patches:
it commutes with all merged `Z`-checks (`∈ C_Z^⊥`), anticommutes with `Z̄₁ ⊕ 0 ⊕ 0`, and therefore
represents the single surviving logical `X` of `surfaceMergeCode m`. -/
theorem surfaceMerge_logicalX_eq_XX (m : ℕ) :
    let xMerged : SurfaceMergeQubit m → F2 :=
      Sum.elim (Sum.elim (surfaceXLog m) (surfaceXLog m)) 0
    let zMerged : SurfaceMergeQubit m → F2 :=
      Sum.elim (Sum.elim (surfaceZLogRight m) 0) 0
    xMerged ∈ (surfaceMergeCode m).C_Z.dual ∧
      zMerged ∈ (surfaceMergeCode m).C_X.dual ∧
      xMerged ⬝ᵥ zMerged = 1 ∧
      xMerged ∉ (surfaceMergeCode m).C_X ∧
      zMerged ∉ (surfaceMergeCode m).C_Z := by
  dsimp only
  set xMerged : SurfaceMergeQubit m → F2 :=
    Sum.elim (Sum.elim (surfaceXLog m) (surfaceXLog m)) 0
  set zMerged : SurfaceMergeQubit m → F2 :=
    Sum.elim (Sum.elim (surfaceZLogRight m) 0) 0
  have hx : xMerged ∈ (surfaceMergeCode m).C_Z.dual := by
    rw [surfaceMergeCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    funext row
    rcases row with ((⟨r, j⟩ | ⟨r, j⟩) | r)
    · have h1 := congrFun (LinearCode.mem_ofCheck.1 (by
        simpa [surfaceCode, CSSCode.hgp, LinearCode.dual_ofGenerator] using
          surfaceXLog_mem_dual_C_Z m)) (r, j)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, surfaceMergeHZ, xMerged] using h1
    · have h2 := congrFun (LinearCode.mem_ofCheck.1 (by
        simpa [surfaceCode, CSSCode.hgp, LinearCode.dual_ofGenerator] using
          surfaceXLog_mem_dual_C_Z m)) (r, j)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, surfaceMergeHZ, xMerged] using h2
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        surfaceMergeHZ, Matrix.of_apply, xMerged, Sum.elim_inl, Sum.elim_inr, surfaceXLog,
        mul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply]
      have hL : ∑ r' : Fin (m + 1), ∑ c' : Fin (m + 1),
          (if r = r' ∧ c' = Fin.last m then (1 : F2) else 0) * (if r' = 0 then 1 else 0) =
          if r = 0 then 1 else 0 := by
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single (Fin.last m)]
          · simp
          · intro c' _ hc'; simp [hc']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ r) h
      have hR : ∑ r' : Fin (m + 1), ∑ c' : Fin (m + 1),
          (if r = r' ∧ c' = 0 then (1 : F2) else 0) * (if r' = 0 then 1 else 0) =
          if r = 0 then 1 else 0 := by
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp
          · intro c' _ hc'; simp [hc']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hL, hR, F2.add_self]
  have hz : zMerged ∈ (surfaceMergeCode m).C_X.dual := by
    rw [surfaceMergeCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    funext row
    rcases row with ⟨i, c⟩ | ⟨i, c⟩
    · have h1 := congrFun (LinearCode.mem_ofCheck.1 (by
        simpa [surfaceCode, CSSCode.hgp, LinearCode.dual_ofGenerator] using
          surfaceZLogRight_mem_dual_C_X m)) (i, c)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, surfaceMergeHX, zMerged] using h1
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, surfaceMergeHX, zMerged]
  have hdot : xMerged ⬝ᵥ zMerged = 1 := by
    calc xMerged ⬝ᵥ zMerged
        = ∑ q : SurfaceMergeQubit m, xMerged q * zMerged q := rfl
      _ = ∑ q : SurfaceQubit m ⊕ SurfaceQubit m,
            Sum.elim (surfaceXLog m) (surfaceXLog m) q *
              Sum.elim (surfaceZLogRight m) 0 q +
            ∑ i : Fin m, (0 : F2) * 0 := Fintype.sum_sum_type _
      _ = surfaceXLog m ⬝ᵥ surfaceZLogRight m := by
            simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
              Finset.sum_const_zero, add_zero]
            rw [dotProduct, Fintype.sum_sum_type]
      _ = 1 := surfaceXLog_dotProduct_surfaceZLogRight m
  refine ⟨hx, hz, hdot, ?_, ?_⟩
  · intro hx_in
    have h0 : xMerged ⬝ᵥ zMerged = 0 := LinearCode.mem_dual.1 hz xMerged hx_in
    exact one_ne_zero (hdot.symm.trans h0)
  · intro hz_in
    have h0 : xMerged ⬝ᵥ zMerged = 0 := by
      rw [dotProduct_comm]
      exact LinearCode.mem_dual.1 hx zMerged hz_in
    exact one_ne_zero (hdot.symm.trans h0)

end SurfaceCodeMerge

end LatticeSurgery
