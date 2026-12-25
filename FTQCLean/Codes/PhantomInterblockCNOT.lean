/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.PhantomCodes
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# `CNOT` circuits between two phantom codeblocks

arXiv:2601.20927 (phantom codes), App. `app:basics/addressable_cnots`,
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`: an arbitrary logical `CNOT`
circuit between two codeblocks of a CSS phantom code needs at most four transversal `CNOT`
layers, up to a permutation of the logical qubits, and at most two when all `CNOT`s point the same
way.

A `CNOT` circuit on the `2k` logical qubits of two blocks is described by the invertible binary
matrix `X ∈ GL(2k, F₂)` (the top-left block of its symplectic matrix), with rows and columns
indexed by `lam ⊕ lam`. The layers are

* in-block circuits `diag(C₁, C₂)`, `C₁, C₂ ∈ GL(k, F₂)`, which a phantom code realizes by qubit
  permutations (`CSSCode.LogicalBasis.phantomIn_iff`) and which therefore cost no depth;
* the transversal `CNOT` from block 1 to block 2, `[[1, 1], [0, 1]]`, and the reverse one,
  `[[1, 0], [1, 1]]`, each of physical depth one.

## Main results

* `CSSCode.Interblock.upper_eq_eval`: eq. `cb_from_ib`, `[[1, U], [0, 1]] =
  diag(U, 1) · T · diag(U⁻¹, 1)` for invertible `U`.
* `CSSCode.Interblock.exists_upper`, `exists_lower`: unidirectional circuits need depth at most
  two (eq. `cb_additive`).
* `CSSCode.Interblock.exists_of_det_toBlocks₁₁_ne_zero`: a circuit whose top-left block is
  invertible needs depth at most four (block LDU decomposition, eq. `PLDU` with `P = 1`).
* `CSSCode.Interblock.exists_submatrix_eq_eval`: the general statement, up to a permutation of
  the logical qubits.
* `CSSCode.LogicalBasis.PhantomIn.exists_inBlock`: the in-block layers are qubit permutations of
  the two blocks.

**Scope restriction (cited matrix facts):** two linear-algebra facts used by the source are
hypotheses. `SumTwoUnits` is [Malcolm et al., Lemma IX.7] as cited in the proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks` (every binary `k × k` matrix is
invertible or a sum of two invertible matrices), taken as the hypothesis `hsum`; and the existence
of a row permutation making the top-left block invertible (the footnote to eq. `PLDU`) is the
hypothesis `hP` of `exists_submatrix_eq_eval`. Documented in
`docs/paper-gaps/koh26_phantom_codes_scope.tex`. Both facts are proved in
`Codes/PhantomMatrixSum.lean` (`det_ne_zero_or_sumTwoUnits`,
`exists_perm_det_toBlocks₁₁_ne_zero`), which states the hypothesis-free depth bound
`exists_submatrix_eq_eval_of_det_ne_zero`.
-/

open Matrix

namespace CSSCode

namespace Interblock

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

/-- A layer of a logical `CNOT` circuit on two codeblocks (arXiv:2601.20927, proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`): an in-block circuit
`diag(C₁, C₂)`, or a transversal `CNOT` from block 1 to block 2 (`down`) or back (`up`). -/
inductive Gate (lam : Type*) [Fintype lam] [DecidableEq lam] where
  | inBlock (C₁ C₂ : Matrix lam lam F2) (h₁ : C₁.det ≠ 0) (h₂ : C₂.det ≠ 0)
  | down
  | up

/-- The binary matrix of a layer. -/
def Gate.toMatrix : Gate lam → Matrix (lam ⊕ lam) (lam ⊕ lam) F2
  | .inBlock C₁ C₂ _ _ => fromBlocks C₁ 0 0 C₂
  | .down => fromBlocks 1 1 0 1
  | .up => fromBlocks 1 0 1 1

/-- The physical depth of a layer: in-block layers are qubit permutations in a phantom code and
cost nothing; a transversal `CNOT` has depth one. -/
def Gate.depth : Gate lam → ℕ
  | .inBlock .. => 0
  | .down => 1
  | .up => 1

/-- The binary matrix of a sequence of layers. -/
def eval (L : List (Gate lam)) : Matrix (lam ⊕ lam) (lam ⊕ lam) F2 :=
  (L.map Gate.toMatrix).prod

/-- The physical depth of a sequence of layers. -/
def depth (L : List (Gate lam)) : ℕ :=
  (L.map Gate.depth).sum

theorem eval_append (L L' : List (Gate lam)) : eval (L ++ L') = eval L * eval L' := by
  simp [eval]

theorem depth_append (L L' : List (Gate lam)) : depth (L ++ L') = depth L + depth L' := by
  simp [depth]

theorem det_one_ne_zero : (1 : Matrix lam lam F2).det ≠ 0 := by
  rw [det_one]
  exact one_ne_zero

theorem det_inv_ne_zero {U : Matrix lam lam F2} (hU : U.det ≠ 0) : U⁻¹.det ≠ 0 :=
  (isUnit_nonsing_inv_det U (isUnit_iff_ne_zero.2 hU)).ne_zero

/-- **One transversal `CNOT` between in-block circuits** (arXiv:2601.20927, eq. `cb_from_ib`):
`[[1, U], [0, 1]] = diag(U, 1) · [[1, 1], [0, 1]] · diag(U⁻¹, 1)` for invertible `U`. -/
theorem upper_eq_eval {U : Matrix lam lam F2} (hU : U.det ≠ 0) :
    fromBlocks 1 U 0 1 = eval [.inBlock U 1 hU det_one_ne_zero, .down,
      .inBlock U⁻¹ 1 (det_inv_ne_zero hU) det_one_ne_zero] := by
  have hUU : U * U⁻¹ = 1 := mul_nonsing_inv U (isUnit_iff_ne_zero.2 hU)
  simp [eval, Gate.toMatrix, fromBlocks_multiply, hUU]

/-- The lower-triangular analogue: `[[1, 0], [L, 1]] = diag(1, L) · [[1, 0], [1, 1]] ·
diag(1, L⁻¹)`. -/
theorem lower_eq_eval {L : Matrix lam lam F2} (hL : L.det ≠ 0) :
    fromBlocks 1 0 L 1 = eval [.inBlock 1 L det_one_ne_zero hL, .up,
      .inBlock 1 L⁻¹ det_one_ne_zero (det_inv_ne_zero hL)] := by
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL)
  simp [eval, Gate.toMatrix, fromBlocks_multiply, hLL]

/-- A binary matrix is a **sum of two invertible matrices** ([Malcolm et al., Lemma IX.7], as
cited in arXiv:2601.20927, proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`). -/
def SumTwoUnits (U : Matrix lam lam F2) : Prop :=
  ∃ U₁ U₂ : Matrix lam lam F2, U₁.det ≠ 0 ∧ U₂.det ≠ 0 ∧ U = U₁ + U₂

/-- **Unidirectional circuits need depth at most two** (arXiv:2601.20927,
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`, second part, and eqs.
`cb_from_ib`, `cb_additive`): `[[1, U], [0, 1]]` is in-block layers and at most two transversal
`CNOT`s, when `U` is invertible or a sum of two invertible matrices. -/
theorem exists_upper {U : Matrix lam lam F2} (hU : U.det ≠ 0 ∨ SumTwoUnits U) :
    ∃ L : List (Gate lam), eval L = fromBlocks 1 U 0 1 ∧ depth L ≤ 2 := by
  rcases hU with hU | ⟨U₁, U₂, h₁, h₂, rfl⟩
  · exact ⟨_, (upper_eq_eval hU).symm, by simp [depth, Gate.depth]⟩
  · refine ⟨[.inBlock U₁ 1 h₁ det_one_ne_zero, .down,
      .inBlock U₁⁻¹ 1 (det_inv_ne_zero h₁) det_one_ne_zero] ++
      [.inBlock U₂ 1 h₂ det_one_ne_zero, .down,
      .inBlock U₂⁻¹ 1 (det_inv_ne_zero h₂) det_one_ne_zero], ?_, ?_⟩
    · rw [eval_append, ← upper_eq_eval h₁, ← upper_eq_eval h₂]
      simp [fromBlocks_multiply, add_comm]
    · simp [depth, Gate.depth]

/-- The lower-triangular analogue of `exists_upper`. -/
theorem exists_lower {L : Matrix lam lam F2} (hL : L.det ≠ 0 ∨ SumTwoUnits L) :
    ∃ W : List (Gate lam), eval W = fromBlocks 1 0 L 1 ∧ depth W ≤ 2 := by
  rcases hL with hL | ⟨L₁, L₂, h₁, h₂, rfl⟩
  · exact ⟨_, (lower_eq_eval hL).symm, by simp [depth, Gate.depth]⟩
  · refine ⟨[.inBlock 1 L₁ det_one_ne_zero h₁, .up,
      .inBlock 1 L₁⁻¹ det_one_ne_zero (det_inv_ne_zero h₁)] ++
      [.inBlock 1 L₂ det_one_ne_zero h₂, .up,
      .inBlock 1 L₂⁻¹ det_one_ne_zero (det_inv_ne_zero h₂)], ?_, ?_⟩
    · rw [eval_append, ← lower_eq_eval h₁, ← lower_eq_eval h₂]
      simp [fromBlocks_multiply]
    · simp [depth, Gate.depth]

/-- **Depth four when the top-left block is invertible** (arXiv:2601.20927, eq. `PLDU` with
`P = 1`, block LDU decomposition): `X = [[1, 0], [C A⁻¹, 1]] · diag(A, D - C A⁻¹ B) ·
[[1, A⁻¹ B], [0, 1]]`, the Schur complement being invertible since `det X = det A · det S`. -/
theorem exists_of_det_toBlocks₁₁_ne_zero {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2}
    (hX : X.det ≠ 0) (hA : X.toBlocks₁₁.det ≠ 0)
    (hsum : ∀ U : Matrix lam lam F2, U.det ≠ 0 ∨ SumTwoUnits U) :
    ∃ L : List (Gate lam), eval L = X ∧ depth L ≤ 4 := by
  set A := X.toBlocks₁₁
  set B := X.toBlocks₁₂
  set C := X.toBlocks₂₁
  set D := X.toBlocks₂₂
  have : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.2 hA)
  have hX' : X = fromBlocks A B C D := (fromBlocks_toBlocks X).symm
  have hS : (D - C * ⅟A * B).det ≠ 0 := by
    intro h0
    apply hX
    rw [hX', det_fromBlocks₁₁, h0, mul_zero]
  obtain ⟨Wl, hWl, hdl⟩ := exists_lower (hsum (C * ⅟A))
  obtain ⟨Wu, hWu, hdu⟩ := exists_upper (hsum (⅟A * B))
  refine ⟨Wl ++ [.inBlock A (D - C * ⅟A * B) hA hS] ++ Wu, ?_, ?_⟩
  · rw [eval_append, eval_append, hWl, hWu, hX', fromBlocks_eq_of_invertible₁₁ A B C D]
    simp [eval, Gate.toMatrix]
  · rw [depth_append, depth_append]
    simp only [depth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.depth]
    simp only [depth] at hdl hdu
    omega

/-- **Arbitrary `CNOT` circuits between two phantom codeblocks** (arXiv:2601.20927,
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`, first part): up to a
permutation `σ` of the `2k` logical qubits, every invertible `X` is in-block layers and at most four
transversal `CNOT`s.

**Scope restriction (cited matrix facts):** `hsum` is [Malcolm et al., Lemma IX.7] and `hP` the
row-permutation step of the footnote to eq. `PLDU`; see
`docs/paper-gaps/koh26_phantom_codes_scope.tex`. -/
theorem exists_submatrix_eq_eval {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2} (hX : X.det ≠ 0)
    (hP : ∃ σ : Equiv.Perm (lam ⊕ lam), (X.submatrix σ id).toBlocks₁₁.det ≠ 0)
    (hsum : ∀ U : Matrix lam lam F2, U.det ≠ 0 ∨ SumTwoUnits U) :
    ∃ σ : Equiv.Perm (lam ⊕ lam), ∃ L : List (Gate lam),
      eval L = X.submatrix σ id ∧ depth L ≤ 4 := by
  obtain ⟨σ, hσ⟩ := hP
  have hdet : (X.submatrix σ id).det ≠ 0 := by
    rw [det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hX]
  obtain ⟨L, hL, hd⟩ := exists_of_det_toBlocks₁₁_ne_zero hdet hσ hsum
  exact ⟨σ, L, hL, hd⟩

end Interblock

/-- **In-block layers are qubit permutations** (arXiv:2601.20927,
App. `app:basics/addressable_cnots`): in a phantom logical basis, the two invertible matrices of
an in-block layer are the logical actions of permutation automorphisms of the two blocks. -/
theorem LogicalBasis.PhantomIn.exists_inBlock {ι : Type*} [Fintype ι] {C : CSSCode ι}
    {lam : Type*} [Fintype lam] [DecidableEq lam] {B : LogicalBasis C lam} (h : B.PhantomIn)
    {C₁ C₂ : Matrix lam lam F2} (h₁ : C₁.det ≠ 0) (h₂ : C₂.det ≠ 0) :
    ∃ σ₁ σ₂ : Equiv.Perm ι, C.IsPermAut σ₁ ∧ C.IsPermAut σ₂ ∧
      permXMatrix B.lx B.lz σ₁ = C₁ ∧ permXMatrix B.lx B.lz σ₂ = C₂ := by
  obtain ⟨σ₁, hσ₁, e₁⟩ := B.phantomIn_iff.1 h C₁ h₁
  obtain ⟨σ₂, hσ₂, e₂⟩ := B.phantomIn_iff.1 h C₂ h₂
  exact ⟨σ₁, σ₂, hσ₁, hσ₂, e₁, e₂⟩

end CSSCode
