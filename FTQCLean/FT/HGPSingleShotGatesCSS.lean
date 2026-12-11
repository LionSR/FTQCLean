/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotGates
import FTQCLean.FT.SingleShotCSS

/-!
# Transversal CNOT circuits on blocks of hypergraph-product codes: both Pauli sectors

A transversal CNOT from block `c` to block `t` copies `X` errors from the control to the target
and `Z` errors from the target to the control. On the blocks, `X` errors propagate by the
block-linear map of a matrix `M` and `Z` errors by that of its transpose `Mᵀ`
(`cnotMat_transpose`: the transpose of `cnotMat c t` is `cnotMat t c`).

The `Z`-check sector of `hgp H H` is the `X`-check sector relabelled (`SingleShotCSS`). The
relabelling acts inside each block and commutes with block-linear gates
(`SingleShotCSS.blin_comp_prodCongr`). The rounds with gates commute with relabellings
(`SingleShotCSS.physG_reindex`), so the bound of `HGPSSF.hgp_blocks_gates_threshold`
applies to the `Z` sector with the transposed gates. The two sectors may have correlated
faults; a union bound gives a factor `2`.

## Main statements

* `SingleShotCSS.sum_logicalErrorG_reindex`: the rounds with gates commute with relabellings.
* `SingleShotCSS.sum_logicalErrorG_blocksZ_eq`: the `Z` sector of the blocks is the `X` sector
  relabelled.
* `SingleShotCSS.hgp_css_blocks_gates_threshold`: the same for one code `H` with the expansion
  key at width `W`; the existential below instantiates it on Gallager codes.
* `SingleShotCSS.exists_hgp_css_blocks_gates_threshold`: both sectors of blocks of `hgp H H` with
  block-linear gates, below `min(p_th(r, a, d), p_th(r, d, a))`.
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

/-- **The logical error of the relabelled memory with gates** is the logical error of the memory
with gates under the relabelled noise. -/
theorem sum_logicalErrorG_reindex (hL : ∀ t u, L' t (u ∘ eQ) = L t u ∘ eQ)
    (S : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (w : Finset (Fin T × (Q' ⊕ κ')) → ℝ) :
    ∑ Φ with LogicalErrorG (HX.submatrix eC eQ) (stabR eQ S) (decR eC eQ decS) L' Φ, w Φ =
      ∑ Φ with LogicalErrorG HX S decS L Φ, w ((eF eC eQ).symm.finsetCongr Φ) := by
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (eF eC eQ).finsetCongr _ _ fun Φ => ?_
  rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]
  exact if_congr (logicalErrorG_reindex HX eC eQ L L' hL S decS Φ) rfl rfl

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

theorem cnotMat_transpose [DecidableEq β] (c t : β) : (cnotMat c t)ᵀ = cnotMat t c := by
  funext i j
  simp only [transpose_apply, cnotMat]
  by_cases h : j = i
  · subst h
    simp
  · simp only [h, Ne.symm h, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; tauto)

end Blocks

/-! ### Both sectors of blocks of `hgp H H` -/

section HGP

open HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  (H : Matrix κ ι F2)

/-- **The `Z` sector of the blocks is the `X` sector relabelled**, with the same block-linear
gates. -/
theorem sum_logicalErrorG_blocksZ_eq {T : ℕ} (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (w : Finset (Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ)))) → ℝ) :
    ∑ Φ with LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
        (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
          (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS)
        (fun s => blin (Ms s)) Φ, w Φ =
      ∑ Φ with LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
          (fun s => blin (Ms s)) Φ,
        w ((eF (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
          (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι))).symm.finsetCongr Φ) := by
  have h := sum_logicalErrorG_reindex (bdiag (hgpHX H H) : Matrix (β × (κ × ι)) (β × Qb κ ι) F2)
    (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
    (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) (fun s => blin (Ms s))
    (fun s => blin (Ms s)) (fun s u => blin_comp_prodCongr (Ms s) _ u) (bstab (stab H)) decS w
  rw [← bdiag_submatrix, ← hgpHZ_eq, ← bstab_stabR, ← stabZ_eq_comap] at h
  exact h

end HGP

open HGPSSF

/-- The qubits of the blocks. -/
abbrev BQ (β : Type) (c b r : ℕ) : Type := β × Qb (Fin c × Fin b) (Fin b × Fin r)

/-- The `X`-checks of the blocks. -/
abbrev BX (β : Type) (c b r : ℕ) : Type := β × ((Fin c × Fin b) × (Fin b × Fin r))

/-- The `Z`-checks of the blocks. -/
abbrev BZ (β : Type) (c b r : ℕ) : Type := β × ((Fin b × Fin r) × (Fin c × Fin b))

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits on blocks of the hypergraph product of one code, both Pauli
sectors** (Fawzi–Grospellier–Leverrier, Theorem 1 and Section 1, per code). Let `H` have column
and row weights at most `r`, let the small-set-flip decoder of `hgp H H` satisfy the expansion key
at width `W`, and let `hgp H H` have `Z`-distance at least `W`. The `X` errors propagate by
`blin (Ms s)` and the `Z` errors by `blin (Ms s)ᵀ`, where `Ms s` has at most `a ≥ 1` nonzero
entries per row and `d ≥ 1` per column. The faults of both sectors may be correlated and are
local stochastic with rates at most `p_th(r, a, d)` and `p_th(r, d, a)`. Then for every `t ≥ 1`
with `(11 + 10 r) t ≤ W`, a logical error in either sector after `T` rounds with gates and a final
perfect round has probability at most `2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem hgp_css_blocks_gates_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    {w : Finset ((Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕
      (Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ))))) → ℝ}
    {p : (Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕
      (Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ)))) → ℝ}
    (h : IsLocalStochastic w p) (hp1 : ∀ l, p l ≤ pthGate r a d)
    (hp2 : ∀ l, p l ≤ pthGate r d a) :
    ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
          (fun s => blin (Ms s)) Φ.toLeft ∨
        LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (fun s => blin (Ms s)ᵀ) Φ.toRight), w Φ ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  refine (sum_filter_or_le h.nonneg _ _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ ?_
  · rw [← sum_push_filter w Finset.toLeft
      (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS fun s => blin (Ms s))]
    exact hgp_blocks_gates_threshold hr hkey hdist hcn hrn ht1 ht β Ms ha1 hd1 ha hd decS hdecS
      (isLocalStochastic_toLeft h) fun _ => hp1 _
  · rw [← sum_push_filter w Finset.toRight, sum_logicalErrorG_blocksZ_eq]
    exact hgp_blocks_gates_threshold hr hkey hdist hcn hrn ht1 ht β (fun s => (Ms s)ᵀ) hd1 ha1
      (fun s i => hd s i) (fun s j => ha s j) decS hdecS
      (isLocalStochastic_equiv (isLocalStochastic_toRight h) _) fun _ => hp2 _

-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits on blocks of hypergraph-product codes, both Pauli sectors**
(Fawzi–Grospellier–Leverrier, Theorem 1 and Section 1). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.
Take blocks `β` and block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries
per row and `d ≥ 1` per column (a layer of transversal CNOTs: `a = d = 2`). The `X` errors
propagate by `blin (Ms s)` and the `Z` errors by `blin (Ms s)ᵀ`. The faults of both sectors may be
correlated and are local stochastic with rates at most `p_th(r, a, d)` and `p_th(r, d, a)`. Decode
the `X`-check sector with stopped states `decS` and the `Z`-check sector with the same decoder
relabelled. Then for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, a logical error in either sector
after `T` rounds with gates and a final perfect round has probability at most
`2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_css_blocks_gates_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (decS : (BX β c b r → F2) → (BX β c b r → F2) × (BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (w : Finset ((Fin T × (BQ β c b r ⊕ BX β c b r)) ⊕
          (Fin T × (BQ β c b r ⊕ BZ β c b r))) → ℝ)
        (p : (Fin T × (BQ β c b r ⊕ BX β c b r)) ⊕ (Fin T × (BQ β c b r ⊕ BZ β c b r)) → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pthGate r a d) → (∀ l, p l ≤ pthGate r d a) →
        ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
              (fun s => blin (Ms s)) Φ.toLeft ∨
            LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
              (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
              (fun s => blin (Ms s)ᵀ) Φ.toRight), w Φ ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (BQ β c b r ⊕ BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht β _ _ Ms a d ha1 hd1 ha hd decS hdecS
    w p h hp1 hp2 => hgp_css_blocks_gates_threshold (by omega) (key40 hUA40 hUB40) hdist
      (fun j => (hcn j).trans_le hc) (fun i => (hrn i).le) ht1 ht β Ms ha1 hd1 ha hd decS hdecS
      h hp1 hp2⟩

end SingleShotCSS
