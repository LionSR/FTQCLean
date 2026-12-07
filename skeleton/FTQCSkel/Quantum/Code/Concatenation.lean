/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Encoder
import FTQCSkel.Quantum.Code.Distance
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Concatenation of quantum codes

Let a first code encode into `ι₁` sites of basis type `α₁`, and let a second code encode one
system of basis type `α₁` into `ι₂` sites of basis type `α₂`. The concatenated code replaces
each site of the first code by a block of the second: it lives on the sites `ι₁ × ι₂`, the
site `(i, j)` being site `j` of block `i`, and its encoder is the encoder of the first code
followed by the encoder of the second code applied to every site. Distances multiply.

The two codes are named here by their role, the *top* code (whose sites are replaced) and the
*block* code (which replaces a site), because the words "inner" and "outer" are used in
opposite ways in the literature and in the book.

Source: Gottesman, Section 9.1: Definition 9.1 (p. 141), Proposition 9.1 (p. 143),
Definition 9.2 (p. 143).

## Main definitions

* `Matrix.blockPower V`: the encoder `V` applied to every site, `V^{⊗ ι₁}`, with the output
  blocks laid out on the sites `ι₁ × ι₂`.
* `Matrix.concatEncoder U V`: the encoder of the concatenated code, `V^{⊗ ι₁} U`.
* `QCode.concat Q V`: the concatenated code, the image of the top code `Q` under `V^{⊗ ι₁}`.
* `Matrix.concatPower V l`: the encoder of the `l`-fold concatenation of a code with itself,
  on the sites `Fin l → ι`.

## Main statements

* `Matrix.blockPower_isometry`, `Matrix.concatEncoder_isometry`: the concatenated encoder is
  an isometry.
* `QCode.finrank_concat`: concatenation preserves the dimension of the top code.
* `QCode.DistGE.concat`: Proposition 9.1: the distance of the concatenated code is at least
  the product of the distances.
* `QCode.distGE_range_concatPower`: Definition 9.2: `l` levels of an `((n, q, d))_q` code give
  an `((n^l, q, ≥ d^l))_q` code.
-/

open Matrix

variable {ι₁ ι₂ α₁ α₂ κ : Type*}

namespace Matrix

/-- The matrix `V` applied to every site of the register of sites `ι₁` with basis type `α₁`:
the tensor power `V^{⊗ ι₁}`. Each site is expanded into a block of sites `ι₂` with basis type
`α₂`, and the result lives on the sites `ι₁ × ι₂`, where `(i, j)` is site `j` of block
`i`. -/
def blockPower [Fintype ι₁] (V : Matrix (ι₂ → α₂) α₁ ℂ) :
    Matrix (ι₁ × ι₂ → α₂) (ι₁ → α₁) ℂ :=
  (piKron fun _ : ι₁ ↦ V).submatrix (Register.blocks fun _ : ι₁ × ι₂ ↦ α₂) id

theorem blockPower_apply [Fintype ι₁] (V : Matrix (ι₂ → α₂) α₁ ℂ) (x : ι₁ × ι₂ → α₂)
    (y : ι₁ → α₁) : blockPower V x y = ∏ i, V (fun j ↦ x (i, j)) (y i) :=
  rfl

/-- The tensor power of an isometry is an isometry. -/
theorem blockPower_isometry [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype α₂] [DecidableEq α₁] {V : Matrix (ι₂ → α₂) α₁ ℂ} (hV : Vᴴ * V = 1) :
    (blockPower (ι₁ := ι₁) V)ᴴ * blockPower (ι₁ := ι₁) V = 1 := by
  rw [blockPower, conjTranspose_submatrix, submatrix_mul_equiv, piKron_conjTranspose,
    piKron_mul]
  simp only [hV, piKron_one, submatrix_id_id]

/-- The encoder of the concatenated code: the encoder `U` of the top code followed by the
encoder `V` of the block code applied to every site (Gottesman, Definition 9.1, p. 141). The
logical basis type `α₁` of the block code must be the local basis type of the top code. -/
def concatEncoder [Fintype ι₁] [DecidableEq ι₁] [Fintype α₁] (U : Matrix (ι₁ → α₁) κ ℂ)
    (V : Matrix (ι₂ → α₂) α₁ ℂ) : Matrix (ι₁ × ι₂ → α₂) κ ℂ :=
  blockPower V * U

/-- The encoder of the concatenated code is an isometry. -/
theorem concatEncoder_isometry [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq κ] {U : Matrix (ι₁ → α₁) κ ℂ}
    {V : Matrix (ι₂ → α₂) α₁ ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (concatEncoder U V)ᴴ * concatEncoder U V = 1 := by
  rw [concatEncoder, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ U,
    blockPower_isometry hV, Matrix.one_mul, hU]

end Matrix

namespace QCode

section Concat

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype α₁]
  [DecidableEq α₁] [Fintype α₂]

/-- The concatenation of the top code `Q`, on the sites `ι₁` of basis type `α₁`, with the
block code given by its encoder `V` from one system of basis type `α₁` into the sites `ι₂` of
basis type `α₂` (Gottesman, Definition 9.1, p. 141): the image of `Q` under `V^{⊗ ι₁}`, a code
on the sites `ι₁ × ι₂`.

**Book ambiguity:** Definition 9.1 calls the code whose sites are replaced the "inner" code
and the code that replaces them the "outer" code, the reverse of the common usage. The
arguments here are named by their role instead. -/
def concat (Q : QCode (ι₁ → α₁)) (V : Matrix (ι₂ → α₂) α₁ ℂ) : QCode (ι₁ × ι₂ → α₂) :=
  Q.map (blockPower V).mulVecLin

omit [Fintype ι₂] [DecidableEq ι₂] [DecidableEq α₁] [Fintype α₂] in
/-- The concatenated code is the range of the concatenated encoder. -/
theorem concat_range [Fintype κ] (U : Matrix (ι₁ → α₁) κ ℂ) (V : Matrix (ι₂ → α₂) α₁ ℂ) :
    concat (LinearMap.range U.mulVecLin) V = LinearMap.range (concatEncoder U V).mulVecLin := by
  rw [concat, concatEncoder, Matrix.mulVecLin_mul, LinearMap.range_comp]

/-- The concatenated encoder as an encoder of the concatenated code. -/
def _root_.Encoder.concat [Fintype κ] [DecidableEq κ] {Q : QCode (ι₁ → α₁)} (U : Encoder Q κ)
    {V : Matrix (ι₂ → α₂) α₁ ℂ} (hV : Vᴴ * V = 1) : Encoder (concat Q V) κ where
  toMatrix := concatEncoder U.toMatrix V
  isometry := concatEncoder_isometry U.isometry hV
  range_eq := by rw [← concat_range, U.range_eq]

-- SKEL unit=quantum.concatenation size=S route=`blockPower V` is injective by
--   `blockPower_isometry` and `Matrix.mulVec_injective_of_isometry`; `LinearEquiv.finrank_eq`
--   for `Submodule.equivMapOfInjective`
/-- Concatenation with an isometric block encoder preserves the dimension of the top code. -/
theorem finrank_concat (Q : QCode (ι₁ → α₁)) {V : Matrix (ι₂ → α₂) α₁ ℂ} (hV : Vᴴ * V = 1) :
    Module.finrank ℂ (concat Q V) = Module.finrank ℂ Q := by
  sorry

-- SKEL unit=quantum.concatenation size=L route=by linearity reduce to product operators
--   `piKron A` over the blocks with `A i` supported on `S_i`, the part of `S` in block `i`;
--   then `(blockPower V)ᴴ * A * blockPower V = piKron fun i ↦ Vᴴ * A i * V` (`piKron_mul`), and
--   `Vᴴ * A i * V` is a scalar when `|S_i| < d₂` (`mem_detectable_range_iff`); fewer than `d₁`
--   blocks have `|S_i| ≥ d₂` since `|S| < d₁ * d₂`, so the compression has weight `< d₁` and
--   is detectable by `Q`
/-- **Distance of a concatenated code** (Gottesman, Proposition 9.1, p. 143): if the top code
has distance at least `d₁` and the block code, the range of the isometry `V`, has distance at
least `d₂`, then the concatenated code has distance at least `d₁ * d₂`. -/
theorem DistGE.concat [DecidableEq α₂] {Q : QCode (ι₁ → α₁)} {V : Matrix (ι₂ → α₂) α₁ ℂ}
    {d₁ d₂ : ℕ} (h₁ : DistGE Q d₁) (hV : Vᴴ * V = 1)
    (h₂ : DistGE (LinearMap.range V.mulVecLin) d₂) :
    DistGE (QCode.concat Q V) (d₁ * d₂) := by
  sorry

end Concat

end QCode

namespace Matrix

section Power

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The encoder of the `l`-fold concatenation of a code with itself
(Gottesman, Definition 9.2, p. 143). The code encodes one system of basis type `α` into the
sites `ι` of basis type `α`, with encoder `V`; its `l`-fold concatenation encodes one system
into the sites `Fin l → ι`, a site being addressed by its position at each level, the last
coordinate being the finest level. Level `0` is the trivial code on one site. -/
def concatPower (V : Matrix (ι → α) α ℂ) : (l : ℕ) → Matrix ((Fin l → ι) → α) α ℂ
  | 0 => Matrix.of fun x a ↦ if x Fin.elim0 = a then 1 else 0
  | l + 1 =>
    (concatEncoder (concatPower V l) V).submatrix
      (fun x p ↦ x (Fin.snoc p.1 p.2)) id

-- SKEL unit=quantum.concatenation size=M route=induction on `l` with `concatEncoder_isometry`;
--   the reindexing of rows is along the bijection `Fin.snocEquiv` and preserves isometries
/-- The encoder of the `l`-fold concatenation is an isometry. -/
theorem concatPower_isometry {V : Matrix (ι → α) α ℂ} (hV : Vᴴ * V = 1) (l : ℕ) :
    (concatPower V l)ᴴ * concatPower V l = 1 := by
  sorry

end Power

end Matrix

namespace QCode

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

-- SKEL unit=quantum.concatenation size=M route=induction on `l`: level `0` is `distGE_one`;
--   the step is `DistGE.concat` transported along the relabelling of sites
--   `(Fin l → ι) × ι ≃ (Fin (l + 1) → ι)` (support and detectability are invariant under
--   relabelling of sites)
/-- **Levels of concatenation** (Gottesman, Definition 9.2, p. 143): if the code with encoder
`V`, one system of basis type `α` into the sites `ι`, has distance at least `d`, then its
`l`-fold concatenation has distance at least `d ^ l`; it is an `((n^l, q, ≥ d^l))_q` code. -/
theorem distGE_range_concatPower {V : Matrix (ι → α) α ℂ} (hV : Vᴴ * V = 1) {d : ℕ}
    (h : DistGE (LinearMap.range V.mulVecLin) d) (l : ℕ) :
    DistGE (LinearMap.range (concatPower V l).mulVecLin) (d ^ l) := by
  sorry

end QCode
