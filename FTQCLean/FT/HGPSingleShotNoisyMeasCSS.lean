/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotNoisyMeasure
import FTQCLean.FT.HGPSingleShotMeasCSS

/-!
# Transversal measurements with noisy read-out: both Pauli sectors

The `Z`-check sector of the blocks of `hgp H H` is the `X`-check sector relabelled inside each
block. The relabelling acts on the faults of the rounds and on the read-out flips
(`SingleShotCSS.eR`). It carries a wrong measured outcome with noisy read-out to a wrong measured
outcome with noisy read-out (`SingleShotCSS.noisyMeasError_reindex`). So the bound of
`HGPSSF.exists_hgp_blocks_gates_noisy_meas_threshold` holds in both sectors, and a union bound
gives a factor `2`.

## Main statements

* `SingleShotCSS.noisyMeasError_reindex`, `SingleShotCSS.sum_noisy_meas_blocks_reindex`: the
  relabelling of noisy measurements.
* `SingleShotCSS.hgp_css_blocks_gates_noisy_meas_threshold`: both sectors of blocks of
  `hgp H H` with block-linear gates and transversal measurements with noisy read-out, for any
  `H : Matrix κ ι F2` with the single-shot key.
* `SingleShotCSS.exists_hgp_css_blocks_gates_noisy_meas_threshold`: its Gallager instance.
-/

open Finset Matrix Relation SingleShot SingleShotPerc SingleShotBlocks

namespace SingleShotCSS

theorem toLeft_finsetCongr_sumCongr {α α' γ γ' : Type*} (f : α ≃ α') (g : γ ≃ γ')
    (Φ : Finset (α ⊕ γ)) :
    ((Equiv.sumCongr f g).finsetCongr Φ).toLeft = f.finsetCongr Φ.toLeft := by
  ext a
  simp only [mem_toLeft, Equiv.finsetCongr_apply, mem_map_equiv, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl]

theorem toRight_finsetCongr_sumCongr {α α' γ γ' : Type*} (f : α ≃ α') (g : γ ≃ γ')
    (Φ : Finset (α ⊕ γ)) :
    ((Equiv.sumCongr f g).finsetCongr Φ).toRight = g.finsetCongr Φ.toRight := by
  ext a
  simp only [mem_toRight, Equiv.finsetCongr_apply, mem_map_equiv, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inr]

section Reindex

variable {β κ Q κ' Q' : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q]
  [DecidableEq κ] [DecidableEq Q] [Fintype κ'] [Fintype Q'] [DecidableEq κ'] [DecidableEq Q']
  {T : ℕ} (HX : Matrix κ Q F2) (eC : κ' ≃ κ) (eQ : Q' ≃ Q)
  (L : ℕ → (β × Q → F2) → β × Q → F2) (L' : ℕ → (β × Q' → F2) → β × Q' → F2)

/-- The relabelling of the faults of the rounds and of the read-out flips. -/
def eR : (Fin T × ((β × Q') ⊕ (β × κ'))) ⊕ (Fin (T + 1) × (β × Q')) ≃
    (Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q)) :=
  Equiv.sumCongr (eF (Equiv.prodCongr (Equiv.refl β) eC) (Equiv.prodCongr (Equiv.refl β) eQ))
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl β) eQ))

omit [Fintype β] [Fintype κ] [Fintype Q] [Fintype κ'] [Fintype Q'] [DecidableEq β]
  [DecidableEq κ] [DecidableEq Q] [DecidableEq κ'] [DecidableEq Q'] in
theorem toLeft_eR (Φ : Finset ((Fin T × ((β × Q') ⊕ (β × κ'))) ⊕ (Fin (T + 1) × (β × Q')))) :
    ((eR eC eQ).finsetCongr Φ).toLeft =
      (eF (Equiv.prodCongr (Equiv.refl β) eC) (Equiv.prodCongr (Equiv.refl β) eQ)).finsetCongr
        Φ.toLeft :=
  toLeft_finsetCongr_sumCongr _ _ Φ

omit [Fintype β] [Fintype κ] [Fintype Q] [Fintype κ'] [Fintype Q'] in
theorem readout_eR (m : Fin (T + 1) × β)
    (Φ : Finset ((Fin T × ((β × Q') ⊕ (β × κ'))) ⊕ (Fin (T + 1) × (β × Q')))) :
    readout m Φ = readout m ((eR eC eQ).finsetCongr Φ) ∘ eQ := by
  funext x
  simp [readout, readF, eR, Equiv.finsetCongr_apply, mem_map_equiv]

/-- **A wrong measured outcome with noisy read-out of the relabelled blocks** is one of the
blocks under the relabelled noise. -/
theorem noisyMeasError_reindex
    (hL : ∀ t u, L' t (u ∘ Equiv.prodCongr (Equiv.refl β) eQ) =
      L t u ∘ Equiv.prodCongr (Equiv.refl β) eQ)
    (S : Submodule F2 (Q → F2)) (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (Φ : Finset ((Fin T × ((β × Q') ⊕ (β × κ'))) ⊕ (Fin (T + 1) × (β × Q')))) :
    NoisyMeasError (HX.submatrix eC eQ) (stabR eQ S)
        (decR (Equiv.prodCongr (Equiv.refl β) eC) (Equiv.prodCongr (Equiv.refl β) eQ) decS) L'
        (decR eC eQ decS₁) m Φ ↔
      NoisyMeasError HX S decS L decS₁ m ((eR eC eQ).finsetCongr Φ) := by
  unfold NoisyMeasError
  rw [toLeft_eR, bdiag_submatrix, physG_reindex (bdiag HX) _ _ L L' hL, blk_comp_prodCongr,
    readout_eR eC eQ m Φ, ← Pi.add_comp, submatrix_mulVec_comp, mem_stabR]
  apply not_congr
  apply Iff.of_eq
  congr 1
  funext q
  simp [decR, Function.comp_def]

/-- **The logical error or a wrong measured outcome with noisy read-out of the relabelled
blocks**, summed over the faults, is that of the blocks summed under the relabelled noise. -/
theorem sum_noisy_meas_blocks_reindex
    (hL : ∀ t u, L' t (u ∘ Equiv.prodCongr (Equiv.refl β) eQ) =
      L t u ∘ Equiv.prodCongr (Equiv.refl β) eQ)
    (S : Submodule F2 (Q → F2)) (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (Meas : Finset (Fin (T + 1) × β))
    (w : Finset ((Fin T × ((β × Q') ⊕ (β × κ'))) ⊕ (Fin (T + 1) × (β × Q'))) → ℝ) :
    ∑ Φ with (LogicalErrorG (bdiag (HX.submatrix eC eQ)) (bstab (stabR eQ S))
          (decR (Equiv.prodCongr (Equiv.refl β) eC) (Equiv.prodCongr (Equiv.refl β) eQ) decS)
          L' Φ.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError (HX.submatrix eC eQ) (stabR eQ S)
          (decR (Equiv.prodCongr (Equiv.refl β) eC) (Equiv.prodCongr (Equiv.refl β) eQ) decS)
          L' (decR eC eQ decS₁) m Φ), w Φ =
      ∑ Φ with (LogicalErrorG (bdiag HX) (bstab S) decS L Φ.toLeft ∨
          ∃ m ∈ Meas, NoisyMeasError HX S decS L decS₁ m Φ),
        w ((eR eC eQ).symm.finsetCongr Φ) := by
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (eR eC eQ).finsetCongr _ _ fun Φ => ?_
  rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]
  refine if_congr ?_ rfl rfl
  rw [logicalErrorG_blocks_reindex HX eC eQ L L' hL S decS Φ.toLeft, ← toLeft_eR]
  refine or_congr Iff.rfl (exists_congr fun m => and_congr Iff.rfl ?_)
  exact noisyMeasError_reindex HX eC eQ L L' hL S decS decS₁ m Φ

end Reindex

section HGP

open HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  (H : Matrix κ ι F2)

/-- **The `Z` sector of the blocks with noisy measurements is the `X` sector relabelled**, with
the same block-linear gates. -/
theorem sum_noisy_meas_blocksZ_eq {T : ℕ} (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) (Meas : Finset (Fin (T + 1) × β))
    (w : Finset ((Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ)))) ⊕ (Fin (T + 1) × (β × Qb κ ι))) →
      ℝ) :
    ∑ Φ with (LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS)
          (fun s => blin (Ms s)) Φ.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError (hgpHZ H H) (stabZ H)
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS)
          (fun s => blin (Ms s)) (decR (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) decS₁) m Φ),
        w Φ =
      ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
            (fun s => blin (Ms s)) Φ.toLeft ∨
          ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m Φ),
        w ((eR (β := β) (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι)).symm.finsetCongr Φ) := by
  have h := sum_noisy_meas_blocks_reindex (hgpHX H H) (Equiv.prodComm ι κ)
    (hgpSwapEquiv κ ι κ ι) (fun s => blin (Ms s)) (fun s => blin (Ms s))
    (fun s u => blin_comp_prodCongr (Ms s) _ u) (stab H) decS decS₁ Meas w
  rw [← hgpHZ_eq, ← stabZ_eq_comap] at h
  exact h

end HGP

open HGPSSF

/-- The faults of the rounds and the read-out flips of the `X`-check sector. -/
abbrev NX (β : Type) (c b r T : ℕ) : Type :=
  (Fin T × (BQ β c b r ⊕ BX β c b r)) ⊕ (Fin (T + 1) × BQ β c b r)

/-- The faults of the rounds and the read-out flips of the `Z`-check sector. -/
abbrev NZ (β : Type) (c b r T : ℕ) : Type :=
  (Fin T × (BQ β c b r ⊕ BZ β c b r)) ⊕ (Fin (T + 1) × BQ β c b r)

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 8192 in
/-- **Transversal CNOT circuits and transversal measurements with noisy read-out on blocks of
`hgp H H`, both Pauli sectors, for any code with the single-shot key.** Let `H : Matrix κ ι F2`
have bit and check degrees at most `r ≥ 1`, and let `hgp H H` satisfy `SingleShot.Key` with
`K = 5` below the width `W` and have `Z`-distance at least `W`. Take blocks `β`, block-linear
gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column,
and transversal measurements of block `m.2` after `m.1` rounds for `m ∈ Meas`. If the faults of
the rounds and of the read-out, in both sectors, are local stochastic with rates at most
`p_th(r, a, d)` and `p_th(r, d, a)`, then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a wrong
measured outcome or a final logical error in either sector has probability at most
`2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). -/
theorem hgp_css_blocks_gates_noisy_meas_threshold {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (β : Type) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) (Meas : Finset (Fin (T + 1) × β))
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    {w : Finset (((Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕ (Fin (T + 1) × (β × Qb κ ι))) ⊕
      ((Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ)))) ⊕ (Fin (T + 1) × (β × Qb κ ι)))) → ℝ}
    {p : ((Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕ (Fin (T + 1) × (β × Qb κ ι))) ⊕
      ((Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ)))) ⊕ (Fin (T + 1) × (β × Qb κ ι))) → ℝ}
    (h : IsLocalStochastic w p) (hp1 : ∀ l, p l ≤ pthGate r a d)
    (hp2 : ∀ l, p l ≤ pthGate r d a) :
    ∑ Φ with ((LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
          (fun s => blin (Ms s)) Φ.toLeft.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m
          Φ.toLeft) ∨
      (LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (fun s => blin (Ms s)ᵀ) Φ.toRight.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError (hgpHZ H H) (stabZ H)
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (fun s => blin (Ms s)ᵀ) (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁)
          m Φ.toRight)), w Φ ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
        #Meas * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  classical
  refine (sum_filter_or_le h.nonneg _ _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ ?_
  · rw [← sum_push_filter w Finset.toLeft (fun Φ =>
      LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS (fun s => blin (Ms s)) Φ.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m Φ)]
    exact hgp_blocks_gates_noisy_meas_threshold hr hkey hdist hcn hrn ht1 ht β Ms ha1 hd1 ha hd Meas
      decS hdecS decS₁ hdecS₁
      (isLocalStochastic_toLeft h) fun _ => hp1 _
  · rw [← sum_push_filter w Finset.toRight (fun Φ =>
      LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (fun s => blin (Ms s)ᵀ) Φ.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError (hgpHZ H H) (stabZ H)
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (fun s => blin (Ms s)ᵀ) (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m Φ),
      sum_noisy_meas_blocksZ_eq]
    exact hgp_blocks_gates_noisy_meas_threshold hr hkey hdist hcn hrn ht1 ht β (fun s => (Ms s)ᵀ)
      hd1 ha1 (fun s i => hd s i) (fun s j => ha s j) Meas decS hdecS decS₁ hdecS₁
      (isLocalStochastic_equiv (isLocalStochastic_toRight h) _) fun _ => hp2 _


-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 8192 in
/-- **Transversal CNOT circuits and transversal measurements with noisy read-out on blocks of
hypergraph-product codes, both Pauli sectors.** For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.
Take blocks `β`, block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries per
row and `d ≥ 1` per column (`X` errors propagate by `Ms s`, `Z` errors by `(Ms s)ᵀ`), and
transversal measurements of block `m.2` after `m.1` rounds for `m ∈ Meas`. Decode the `X`-check
sector with stopped states `decS` of the blocks and `decS₁` of one block, and the `Z`-check
sector with the same decoders relabelled. If the faults of the rounds and of the read-out, in
both sectors, are local stochastic with rates at most `p_th(r, a, d)` and `p_th(r, d, a)`, then
for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, a wrong measured outcome or a final logical error
in either sector has probability at most
`2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`. -/
theorem exists_hgp_css_blocks_gates_noisy_meas_threshold {b r c A : ℕ} (hc121 : 121 ≤ c)
    (hc : c ≤ r) (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (Meas : Finset (Fin (T + 1) × β)),
      ∀ (decS : (BX β c b r → F2) → (BX β c b r → F2) × (BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (decS₁ : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
      ∀ (w : Finset (NX β c b r T ⊕ NZ β c b r T) → ℝ) (p : NX β c b r T ⊕ NZ β c b r T → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pthGate r a d) → (∀ l, p l ≤ pthGate r d a) →
        ∑ Φ with ((LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
              (fun s => blin (Ms s)) Φ.toLeft.toLeft ∨
            ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m
              Φ.toLeft) ∨
          (LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
              (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
              (fun s => blin (Ms s)ᵀ) Φ.toRight.toLeft ∨
            ∃ m ∈ Meas, NoisyMeasError (hgpHZ H H) (stabZ H)
              (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
              (fun s => blin (Ms s)ᵀ) (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁)
              m Φ.toRight)), w Φ ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (BQ β c b r ⊕ BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
            #Meas * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht β _ _ Ms a d ha1 hd1 ha hd Meas
    decS hdecS decS₁ hdecS₁ w p h hp1 hp2 => hgp_css_blocks_gates_noisy_meas_threshold (by omega)
      (key40 hUA40 hUB40) hdist (fun j => (hcn j).trans_le hc) (fun i => (hrn i).le) ht1 ht β Ms
      ha1 hd1 ha hd Meas decS hdecS decS₁ hdecS₁ h hp1 hp2⟩

end SingleShotCSS
