/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotGates
import FTQCLean.FT.SingleShotCSS

/-!
# Transversal CNOT circuits on blocks: block relabellings and the transposed gates

A transversal CNOT from block `c` to block `t` copies `X` errors from the control to the target
and `Z` errors from the target to the control. On the blocks, `X` errors propagate by the
block-linear map of a matrix `M` and `Z` errors by that of its transpose `Mᵀ`
(`cnotMat_transpose`: the transpose of `cnotMat c t` is `cnotMat t c`). A relabelling of the
checks and the qubits acts inside each block (`bdiag_submatrix`). The threshold theorems for both
Pauli sectors of blocks are in `FTQCLean.FT.CSSGates` and its companions.

## Main statements

* `SingleShotCSS.bdiag_submatrix`: the block-diagonal matrix of relabelled checks is the
  block-diagonal matrix relabelled inside each block.
* `SingleShotCSS.cnotMat_transpose`: the transpose of `cnotMat c t` is `cnotMat t c`.
* `SingleShotCSS.BQ`, `SingleShotCSS.BX`, `SingleShotCSS.BZ`: the qubits and the two kinds of
  checks of blocks of the hypergraph product of a Gallager code.
-/

open Finset Matrix Relation SingleShot SingleShotPerc SingleShotBlocks

namespace SingleShotCSS

/-! ### Relabelling blocks -/

section Blocks

variable {β κ Q κ' Q' : Type*}

/-- The block-diagonal matrix of the relabelled checks is the block-diagonal matrix relabelled
inside each block. -/
theorem bdiag_submatrix [DecidableEq β] (HX : Matrix κ Q F2) (eC : κ' ≃ κ) (eQ : Q' ≃ Q) :
    (bdiag (HX.submatrix eC eQ) : Matrix (β × κ') (β × Q') F2) =
      (bdiag HX).submatrix (Equiv.prodCongr (Equiv.refl β) eC)
        (Equiv.prodCongr (Equiv.refl β) eQ) := by
  funext a b
  simp [bdiag]

/-- The transpose of the CNOT matrix from block `c` to block `t` is the CNOT matrix from block `t`
to block `c`: a transversal CNOT propagates `Z` errors from the target to the control. -/
theorem cnotMat_transpose [DecidableEq β] (c t : β) : (cnotMat c t)ᵀ = cnotMat t c := by
  funext i j
  simp only [transpose_apply, cnotMat]
  by_cases h : j = i
  · subst h
    simp
  · simp only [h, Ne.symm h, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; tauto)

end Blocks

open HGPSSF

/-- The qubits of the blocks. -/
abbrev BQ (β : Type) (c b r : ℕ) : Type := β × Qb (Fin c × Fin b) (Fin b × Fin r)

/-- The `X`-checks of the blocks. -/
abbrev BX (β : Type) (c b r : ℕ) : Type := β × ((Fin c × Fin b) × (Fin b × Fin r))

/-- The `Z`-checks of the blocks. -/
abbrev BZ (β : Type) (c b r : ℕ) : Type := β × ((Fin b × Fin r) × (Fin c × Fin b))

end SingleShotCSS
