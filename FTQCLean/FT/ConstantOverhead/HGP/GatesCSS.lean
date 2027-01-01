/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Gates
import FTQCLean.FT.ConstantOverhead.SingleShot.CSS

/-!
# Transversal CNOT circuits on blocks of hypergraph-product codes: both Pauli sectors

A transversal CNOT from block `c` to block `t` copies `X` errors from the control to the target
and `Z` errors from the target to the control. On the blocks, `X` errors propagate by the
block-linear map of a matrix `M` and `Z` errors by that of its transpose `Mᵀ`
(`SingleShotBlocks.cnotMat_transpose`: the transpose of `cnotMat c t` is `cnotMat t c`).

The `Z`-check sector of `hgp H H` is the `X`-check sector relabelled (`SingleShotCSS`). The
relabelling acts inside each block and commutes with block-linear gates
(`SingleShotCSS.blin_comp_prodCongr`), and the rounds with gates commute with relabellings
(`SingleShotCSS.physG_reindex`, `SingleShotCSS.logicalErrorG_reindex`). The threshold theorem for
both sectors, where the blocks may also be measured, is
`SingleShotCSS.exists_hgp_css_blocks_gates_noisy_meas_threshold`.
-/

open Finset Matrix Relation SingleShot SingleShotPerc SingleShotBlocks

namespace SingleShotCSS

/-! ### Relabelling the rounds with gates -/

section Reindex

variable {κ Q κ' Q' : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
  [Fintype κ'] [Fintype Q'] [DecidableEq κ'] [DecidableEq Q'] {T : ℕ}
  (HX : Matrix κ Q F2) (eC : κ' ≃ κ) (eQ : Q' ≃ Q)
  (L : ℕ → (Q → F2) → Q → F2) (L' : ℕ → (Q' → F2) → Q' → F2)

/-- **The rounds with gates commute with relabellings**, for gates `L'` that are the gates `L`
relabelled. -/
theorem physG_reindex (hL : ∀ t u, L' t (u ∘ eQ) = L t u ∘ eQ)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (Φ : Finset (Fin T × (Q' ⊕ κ'))) :
    ∀ t, physG (HX.submatrix eC eQ) (decR eC eQ decS) L' t Φ =
      physG HX decS L t ((eF eC eQ).finsetCongr Φ) ∘ eQ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    change L' t (physG (HX.submatrix eC eQ) (decR eC eQ decS) L' t Φ) + errQ (slice t Φ) +
      (decR eC eQ decS (HX.submatrix eC eQ *ᵥ
        (L' t (physG (HX.submatrix eC eQ) (decR eC eQ decS) L' t Φ) + errQ (slice t Φ)) +
          errC (slice t Φ))).2 =
      (L t (physG HX decS L t ((eF eC eQ).finsetCongr Φ)) +
        errQ (slice t ((eF eC eQ).finsetCongr Φ)) +
        (decS (HX *ᵥ (L t (physG HX decS L t ((eF eC eQ).finsetCongr Φ)) +
          errQ (slice t ((eF eC eQ).finsetCongr Φ))) +
            errC (slice t ((eF eC eQ).finsetCongr Φ)))).2) ∘ eQ
    rw [ih, hL, ← errQ_slice_map eC eQ t Φ, ← errC_slice_map eC eQ t Φ, ← Pi.add_comp,
      submatrix_mulVec_comp, ← Pi.add_comp]
    funext q
    simp [decR, Function.comp_def]
    rfl

theorem physFinalG_reindex (hL : ∀ t u, L' t (u ∘ eQ) = L t u ∘ eQ)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (Φ : Finset (Fin T × (Q' ⊕ κ'))) :
    physFinalG (HX.submatrix eC eQ) (decR eC eQ decS) L' Φ =
      physFinalG HX decS L ((eF eC eQ).finsetCongr Φ) ∘ eQ := by
  unfold physFinalG
  rw [physG_reindex HX eC eQ L L' hL, submatrix_mulVec_comp]
  funext q
  simp [decR, Function.comp_def]

theorem logicalErrorG_reindex (hL : ∀ t u, L' t (u ∘ eQ) = L t u ∘ eQ)
    (S : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (Φ : Finset (Fin T × (Q' ⊕ κ'))) :
    LogicalErrorG (HX.submatrix eC eQ) (stabR eQ S) (decR eC eQ decS) L' Φ ↔
      LogicalErrorG HX S decS L ((eF eC eQ).finsetCongr Φ) := by
  unfold LogicalErrorG
  rw [mem_stabR, physFinalG_reindex HX eC eQ L L' hL]
  have : physFinalG HX decS L ((eF eC eQ).finsetCongr Φ) ∘ eQ ∘ eQ.symm =
      physFinalG HX decS L ((eF eC eQ).finsetCongr Φ) := by
    funext q
    simp
  rw [← Function.comp_assoc] at this
  rw [this]

end Reindex

/-! ### Relabelling blocks -/

section Blocks

variable {β κ Q κ' Q' : Type*}

theorem bdiag_submatrix [DecidableEq β] (HX : Matrix κ Q F2) (eC : κ' ≃ κ) (eQ : Q' ≃ Q) :
    (bdiag (HX.submatrix eC eQ) : Matrix (β × κ') (β × Q') F2) =
      (bdiag HX).submatrix (Equiv.prodCongr (Equiv.refl β) eC)
        (Equiv.prodCongr (Equiv.refl β) eQ) := by
  funext a b
  simp [bdiag]

theorem bstab_stabR (S : Submodule F2 (Q → F2)) (eQ : Q' ≃ Q) :
    (bstab (stabR eQ S) : Submodule F2 (β × Q' → F2)) =
      stabR (Equiv.prodCongr (Equiv.refl β) eQ) (bstab S) := by
  ext v
  exact Iff.rfl

theorem blin_comp_prodCongr [Fintype β] (M : Matrix β β F2) (eQ : Q' ≃ Q) (u : β × Q → F2) :
    blin M (u ∘ Equiv.prodCongr (Equiv.refl β) eQ) =
      blin M u ∘ Equiv.prodCongr (Equiv.refl β) eQ := rfl

theorem blk_comp_prodCongr (u : β × Q → F2) (eQ : Q' ≃ Q) (i : β) :
    blk (u ∘ Equiv.prodCongr (Equiv.refl β) eQ) i = blk u i ∘ eQ := rfl

/-- **The logical error of the relabelled blocks** is that of the blocks under the relabelled
noise. -/
theorem logicalErrorG_blocks_reindex [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q]
    [DecidableEq κ] [DecidableEq Q] [Fintype κ'] [Fintype Q'] [DecidableEq κ'] [DecidableEq Q']
    {T : ℕ} (HX : Matrix κ Q F2) (eC : κ' ≃ κ) (eQ : Q' ≃ Q)
    (L : ℕ → (β × Q → F2) → β × Q → F2) (L' : ℕ → (β × Q' → F2) → β × Q' → F2)
    (hL : ∀ t u, L' t (u ∘ Equiv.prodCongr (Equiv.refl β) eQ) =
      L t u ∘ Equiv.prodCongr (Equiv.refl β) eQ)
    (S : Submodule F2 (Q → F2)) (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (Φ : Finset (Fin T × ((β × Q') ⊕ (β × κ')))) :
    LogicalErrorG (bdiag (HX.submatrix eC eQ)) (bstab (stabR eQ S))
        (decR (Equiv.prodCongr (Equiv.refl β) eC) (Equiv.prodCongr (Equiv.refl β) eQ) decS) L'
        Φ ↔
      LogicalErrorG (bdiag HX) (bstab S) decS L
        ((eF (Equiv.prodCongr (Equiv.refl β) eC) (Equiv.prodCongr (Equiv.refl β) eQ)).finsetCongr
          Φ) := by
  rw [bdiag_submatrix, bstab_stabR]
  exact logicalErrorG_reindex _ _ _ L L' hL _ decS Φ

end Blocks

open HGPSSF

/-- The qubits of the blocks. -/
abbrev BQ (β : Type) (c b r : ℕ) : Type := β × Qb (Fin c × Fin b) (Fin b × Fin r)

/-- The `X`-checks of the blocks. -/
abbrev BX (β : Type) (c b r : ℕ) : Type := β × ((Fin c × Fin b) × (Fin b × Fin r))

/-- The `Z`-checks of the blocks. -/
abbrev BZ (β : Type) (c b r : ℕ) : Type := β × ((Fin b × Fin r) × (Fin c × Fin b))

end SingleShotCSS
