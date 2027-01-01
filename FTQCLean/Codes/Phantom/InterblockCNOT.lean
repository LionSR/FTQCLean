/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Phantom.Codes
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
  permutations (`CSSCode.IsLogicalBasis.phantomIn_iff`) and which therefore cost no depth;
* the transversal `CNOT` from block 1 to block 2, `[[1, 1], [0, 1]]`, and the reverse one,
  `[[1, 0], [1, 1]]`, each of physical depth one.

`CSSCode.Interblock.Achievable d X` says that `X` is a product of in-block circuits and at most `d`
transversal `CNOT`s.

## Main results

* `CSSCode.Interblock.upper_eq`: eq. `cb_from_ib`, `[[1, U], [0, 1]] =
  diag(U, 1) · T · diag(U⁻¹, 1)` for invertible `U`.
* `CSSCode.Interblock.achievable_upper`, `achievable_lower`: unidirectional circuits need depth at
  most two (eq. `cb_additive`).
* `CSSCode.Interblock.achievable_of_det_toBlocks₁₁_ne_zero`: a circuit whose top-left block is
  invertible needs depth at most four (block LDU decomposition, eq. `PLDU` with `P = 1`).
* `CSSCode.IsLogicalBasis.PhantomIn.exists_inBlock`: the in-block layers are qubit permutations
  of the two blocks.

The statements here take the source's cited matrix fact as a hypothesis: `SumTwoUnits` is
[Malcolm et al., Lemma IX.7] as cited in the proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks` (every binary `k × k` matrix is
invertible or a sum of two invertible matrices). It is proved in `Codes/Phantom/MatrixSum.lean`,
together with the existence of a row permutation making the top-left block invertible (the
footnote to eq. `PLDU`), and the depth bounds without hypotheses are stated there.
-/

open Matrix

namespace CSSCode

namespace Interblock

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

/-- An **in-block circuit** `diag(C₁, C₂)` with `C₁, C₂` invertible (arXiv:2601.20927, proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`), a qubit permutation in a
phantom code. -/
def IsInBlock (X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2) : Prop :=
  ∃ C₁ C₂ : Matrix lam lam F2, C₁.det ≠ 0 ∧ C₂.det ≠ 0 ∧ X = fromBlocks C₁ 0 0 C₂

/-- A **transversal `CNOT`** from block 1 to block 2, `[[1, 1], [0, 1]]`, or back,
`[[1, 0], [1, 1]]`. Its physical depth is one. -/
def IsTransversal (X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2) : Prop :=
  X = fromBlocks 1 1 0 1 ∨ X = fromBlocks 1 0 1 1

/-- `X` is a product of in-block circuits and at most `d` transversal `CNOT`s: the physical depth
of the `CNOT` circuit `X` is at most `d`, since the in-block circuits of a phantom code are qubit
permutations (arXiv:2601.20927, proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`). -/
def Achievable : ℕ → Matrix (lam ⊕ lam) (lam ⊕ lam) F2 → Prop
  | 0, X => IsInBlock X
  | d + 1, X => Achievable d X ∨
      ∃ C T Y, IsInBlock C ∧ IsTransversal T ∧ Achievable d Y ∧ X = C * T * Y

/-- In-block circuits are closed under products. -/
theorem IsInBlock.mul {X Y : Matrix (lam ⊕ lam) (lam ⊕ lam) F2} (hX : IsInBlock X)
    (hY : IsInBlock Y) : IsInBlock (X * Y) := by
  obtain ⟨C₁, C₂, h₁, h₂, rfl⟩ := hX
  obtain ⟨D₁, D₂, k₁, k₂, rfl⟩ := hY
  exact ⟨C₁ * D₁, C₂ * D₂, by rw [det_mul]; exact mul_ne_zero h₁ k₁,
    by rw [det_mul]; exact mul_ne_zero h₂ k₂, by simp [fromBlocks_multiply]⟩

/-- An in-block circuit before a circuit does not change the depth. -/
theorem IsInBlock.mul_achievable {X Y : Matrix (lam ⊕ lam) (lam ⊕ lam) F2} (hX : IsInBlock X) :
    ∀ {d : ℕ}, Achievable d Y → Achievable d (X * Y)
  | 0, hY => IsInBlock.mul hX hY
  | d + 1, hY => by
    rcases hY with hY | ⟨C, T, Z, hC, hT, hZ, rfl⟩
    · exact Or.inl (hX.mul_achievable hY)
    · exact Or.inr ⟨X * C, T, Z, hX.mul hC, hT, hZ, by simp only [Matrix.mul_assoc]⟩

/-- Depth can be padded. -/
theorem Achievable.add_right {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2} {d : ℕ}
    (h : Achievable d X) : ∀ k, Achievable (d + k) X
  | 0 => h
  | k + 1 => Or.inl (h.add_right k)

/-- A larger depth bound is weaker. -/
theorem Achievable.mono {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2} {d d' : ℕ}
    (h : Achievable d X) (hd : d ≤ d') : Achievable d' X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact h.add_right k

/-- **Sequential composition**: depths add. -/
theorem Achievable.mul {X Y : Matrix (lam ⊕ lam) (lam ⊕ lam) F2} {d' : ℕ}
    (hY : Achievable d' Y) : ∀ {d : ℕ}, Achievable d X → Achievable (d' + d) (X * Y)
  | 0, hX => IsInBlock.mul_achievable hX hY
  | d + 1, hX => by
    rcases hX with hX | ⟨C, T, Z, hC, hT, hZ, rfl⟩
    · exact Or.inl (hY.mul hX)
    · exact Or.inr ⟨C, T, Z * Y, hC, hT, hY.mul hZ, by simp only [Matrix.mul_assoc]⟩

theorem det_one_ne_zero : (1 : Matrix lam lam F2).det ≠ 0 := by
  rw [det_one]
  exact one_ne_zero

theorem det_inv_ne_zero {U : Matrix lam lam F2} (hU : U.det ≠ 0) : U⁻¹.det ≠ 0 :=
  (isUnit_nonsing_inv_det U (isUnit_iff_ne_zero.2 hU)).ne_zero

/-- `diag(U, 1)` is an in-block circuit. -/
theorem isInBlock_left {U : Matrix lam lam F2} (hU : U.det ≠ 0) :
    IsInBlock (fromBlocks U 0 0 1) :=
  ⟨U, 1, hU, det_one_ne_zero, rfl⟩

/-- `diag(1, U)` is an in-block circuit. -/
theorem isInBlock_right {U : Matrix lam lam F2} (hU : U.det ≠ 0) :
    IsInBlock (fromBlocks 1 0 0 U) :=
  ⟨1, U, det_one_ne_zero, hU, rfl⟩

/-- **One transversal `CNOT` between in-block circuits** (arXiv:2601.20927, eq. `cb_from_ib`):
`[[1, U], [0, 1]] = diag(U, 1) · [[1, 1], [0, 1]] · diag(U⁻¹, 1)` for invertible `U`. -/
theorem upper_eq {U : Matrix lam lam F2} (hU : U.det ≠ 0) :
    fromBlocks 1 U 0 1 =
      fromBlocks U 0 0 1 * fromBlocks 1 1 0 1 * fromBlocks U⁻¹ 0 0 (1 : Matrix lam lam F2) := by
  have hUU : U * U⁻¹ = 1 := mul_nonsing_inv U (isUnit_iff_ne_zero.2 hU)
  simp [fromBlocks_multiply, hUU]

/-- The lower-triangular analogue: `[[1, 0], [L, 1]] = diag(1, L) · [[1, 0], [1, 1]] ·
diag(1, L⁻¹)`. -/
theorem lower_eq {L : Matrix lam lam F2} (hL : L.det ≠ 0) :
    fromBlocks 1 0 L 1 =
      fromBlocks 1 0 0 L * fromBlocks 1 0 1 1 * fromBlocks (1 : Matrix lam lam F2) 0 0 L⁻¹ := by
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL)
  simp [fromBlocks_multiply, hLL]

theorem achievable_one_upper {U : Matrix lam lam F2} (hU : U.det ≠ 0) :
    Achievable 1 (fromBlocks 1 U 0 1) :=
  Or.inr ⟨_, _, _, isInBlock_left hU, Or.inl rfl, isInBlock_left (det_inv_ne_zero hU),
    upper_eq hU⟩

theorem achievable_one_lower {L : Matrix lam lam F2} (hL : L.det ≠ 0) :
    Achievable 1 (fromBlocks 1 0 L 1) :=
  Or.inr ⟨_, _, _, isInBlock_right hL, Or.inr rfl, isInBlock_right (det_inv_ne_zero hL),
    lower_eq hL⟩

/-- A binary matrix is a **sum of two invertible matrices** ([Malcolm et al., Lemma IX.7], as
cited in arXiv:2601.20927, proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`). -/
def SumTwoUnits (U : Matrix lam lam F2) : Prop :=
  ∃ U₁ U₂ : Matrix lam lam F2, U₁.det ≠ 0 ∧ U₂.det ≠ 0 ∧ U = U₁ + U₂

/-- **Unidirectional circuits need depth at most two** (arXiv:2601.20927,
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`, second part, and eqs.
`cb_from_ib`, `cb_additive`): `[[1, U], [0, 1]]` is in-block layers and at most two transversal
`CNOT`s, when `U` is invertible or a sum of two invertible matrices. -/
theorem achievable_upper {U : Matrix lam lam F2} (hU : U.det ≠ 0 ∨ SumTwoUnits U) :
    Achievable 2 (fromBlocks 1 U 0 1) := by
  rcases hU with hU | ⟨U₁, U₂, h₁, h₂, rfl⟩
  · exact (achievable_one_upper hU).add_right 1
  · have h := (achievable_one_upper h₂).mul (achievable_one_upper h₁)
    simpa [fromBlocks_multiply, add_comm] using h

/-- The lower-triangular analogue of `achievable_upper`. -/
theorem achievable_lower {L : Matrix lam lam F2} (hL : L.det ≠ 0 ∨ SumTwoUnits L) :
    Achievable 2 (fromBlocks 1 0 L 1) := by
  rcases hL with hL | ⟨L₁, L₂, h₁, h₂, rfl⟩
  · exact (achievable_one_lower hL).add_right 1
  · have h := (achievable_one_lower h₂).mul (achievable_one_lower h₁)
    simpa [fromBlocks_multiply] using h

/-- **Depth four when the top-left block is invertible** (arXiv:2601.20927, eq. `PLDU` with
`P = 1`, block LDU decomposition): `X = [[1, 0], [C A⁻¹, 1]] · diag(A, D - C A⁻¹ B) ·
[[1, A⁻¹ B], [0, 1]]`, the Schur complement being invertible since `det X = det A · det S`. -/
theorem achievable_of_det_toBlocks₁₁_ne_zero {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2}
    (hX : X.det ≠ 0) (hA : X.toBlocks₁₁.det ≠ 0)
    (hsum : ∀ U : Matrix lam lam F2, U.det ≠ 0 ∨ SumTwoUnits U) : Achievable 4 X := by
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
  have h := ((achievable_upper (hsum (⅟A * B))).mul
    (d := 0) (X := fromBlocks A 0 0 (D - C * ⅟A * B)) ⟨A, _, hA, hS, rfl⟩).mul
    (achievable_lower (hsum (C * ⅟A)))
  rwa [← Matrix.mul_assoc, ← fromBlocks_eq_of_invertible₁₁ A B C D, ← hX'] at h

end Interblock

/-- **In-block layers are qubit permutations** (arXiv:2601.20927,
App. `app:basics/addressable_cnots`): in a phantom logical basis, the two invertible matrices of
an in-block layer are the logical actions of permutation automorphisms of the two blocks. -/
theorem IsLogicalBasis.PhantomIn.exists_inBlock {ι : Type*} [Fintype ι] {C : CSSCode ι}
    {lam : Type*} [Fintype lam] [DecidableEq lam] {lx lz : lam → ι → F2}
    {B : C.IsLogicalBasis lx lz} (h : B.PhantomIn)
    {C₁ C₂ : Matrix lam lam F2} (h₁ : C₁.det ≠ 0) (h₂ : C₂.det ≠ 0) :
    ∃ σ₁ σ₂ : Equiv.Perm ι, C.IsPermAut σ₁ ∧ C.IsPermAut σ₂ ∧
      permXMatrix lx lz σ₁ = C₁ ∧ permXMatrix lx lz σ₂ = C₂ := by
  obtain ⟨σ₁, hσ₁, e₁⟩ := B.phantomIn_iff.1 h C₁ h₁
  obtain ⟨σ₂, hσ₂, e₂⟩ := B.phantomIn_iff.1 h C₂ h₂
  exact ⟨σ₁, σ₂, hσ₁, hσ₂, e₁, e₂⟩

end CSSCode
