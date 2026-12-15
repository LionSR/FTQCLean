/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotThreshold

/-!
# Both Pauli sectors: local stochastic noise, relabellings and the other sector of `hgp H H`

The single-shot memory of `FTQCLean.FT.SingleShotMemory` decodes one Pauli sector: errors
detected by the checks `HX`, up to the stabilizers `S`. A CSS memory must also correct the
other sector. This file collects what the two-sector statements share: restricting local
stochastic noise of both sectors to one sector, the relabelled decoder and stabilizers, and the
description of the other sector of `hgp H H` as the first one after relabelling:
`hgpHZ H H = (hgpHX H H).submatrix Prod.swap (hgpSwapEquiv …)` (`hgpHZ_eq_submatrix_hgpHX`).
The threshold theorems for both sectors are in `FTQCLean.FT.CSSMemory` and its companions.

## Results

* `isLocalStochastic_equiv`, `isLocalStochastic_toLeft`, `isLocalStochastic_toRight`: relabelling
  the locations, or restricting to one summand, keeps local stochastic noise local stochastic.
* `decR`, `stabR`: the decoder and the stabilizers relabelled by `eC : κ' ≃ κ` of the checks and
  `eQ : Q' ≃ Q` of the qubits.
* `hgpHZ_eq`, `stabZ_eq_comap`: the checks and the stabilizers of the other sector of `hgp H H`
  (the span of the rows of `hgpHX H H`) are the relabelled checks and stabilizers `stab H`.
* `sum_filter_or_le`: the union bound for a sum over the faults.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace SingleShotCSS

/-! ### Local stochastic noise under relabelling and restriction -/

section LS

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Relabelling the locations by an equivalence keeps local stochastic noise local stochastic. -/
theorem isLocalStochastic_equiv {w : Finset α → ℝ} {p : α → ℝ} (h : IsLocalStochastic w p)
    (e : α ≃ β) :
    IsLocalStochastic (fun Φ => w (e.symm.finsetCongr Φ)) (fun l => p (e.symm l)) where
  nonneg _ := h.nonneg _
  sum_eq_one := by
    rw [← h.sum_eq_one]
    exact Fintype.sum_equiv e.symm.finsetCongr _ _ fun _ => rfl
  sum_superset_le A := by
    have hA := h.sum_superset_le (e.symm.finsetCongr A)
    rw [Equiv.finsetCongr_apply, prod_map] at hA
    refine le_trans (le_of_eq ?_) hA
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv e.symm.finsetCongr _ _ fun Φ => ?_
    rw [Equiv.finsetCongr_apply]
    exact if_congr map_subset_map.symm rfl rfl

/-- The faults of the first summand of local stochastic noise are local stochastic. -/
theorem isLocalStochastic_toLeft {w : Finset (α ⊕ β) → ℝ} {p : α ⊕ β → ℝ}
    (h : IsLocalStochastic w p) :
    IsLocalStochastic (push w Finset.toLeft) (fun a => p (.inl a)) :=
  isLocalStochastic_push h _ fun A => by
    have hA := h.sum_superset_le (A.disjSum ∅)
    rw [prod_disjSum, prod_empty, mul_one] at hA
    refine le_trans (le_of_eq ?_) hA
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hs l hl
      rcases l with a | b
      · exact mem_toLeft.mp (hs (by simpa using hl))
      · simp at hl
    · intro hs a ha
      exact mem_toLeft.mpr (hs (by simpa using ha))

/-- The faults of the second summand of local stochastic noise are local stochastic. -/
theorem isLocalStochastic_toRight {w : Finset (α ⊕ β) → ℝ} {p : α ⊕ β → ℝ}
    (h : IsLocalStochastic w p) :
    IsLocalStochastic (push w Finset.toRight) (fun b => p (.inr b)) :=
  isLocalStochastic_push h _ fun B => by
    have hB := h.sum_superset_le ((∅ : Finset α).disjSum B)
    rw [prod_disjSum, prod_empty, one_mul] at hB
    refine le_trans (le_of_eq ?_) hB
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hs l hl
      rcases l with a | b
      · simp at hl
      · exact mem_toRight.mp (hs (by simpa using hl))
    · intro hs b hb
      exact mem_toRight.mpr (hs (by simpa using hb))

end LS

/-! ### Relabelling the checks and the qubits -/

section Reindex

variable {κ Q κ' Q' : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
  [Fintype κ'] [Fintype Q'] [DecidableEq κ'] [DecidableEq Q']
  (HX : Matrix κ Q F2) (eC : κ' ≃ κ) (eQ : Q' ≃ Q)

/-- The relabelled decoder. -/
def decR (decS : (κ → F2) → (κ → F2) × (Q → F2)) : (κ' → F2) → (κ' → F2) × (Q' → F2) :=
  fun σ => ((decS (σ ∘ eC.symm)).1 ∘ eC, (decS (σ ∘ eC.symm)).2 ∘ eQ)

omit [Fintype κ] [DecidableEq κ] [DecidableEq Q] [Fintype κ'] [DecidableEq Q'] [DecidableEq κ'] in
/-- The syndrome of a relabelled vector under the relabelled checks is the relabelled syndrome. -/
theorem submatrix_mulVec_comp (v : Q → F2) :
    HX.submatrix eC eQ *ᵥ (v ∘ eQ) = (HX *ᵥ v) ∘ eC := by
  rw [submatrix_mulVec_equiv]
  funext k
  simp [Function.comp_def]

/-- The relabelled stabilizers. -/
def stabR (S : Submodule F2 (Q → F2)) : Submodule F2 (Q' → F2) :=
  S.comap (LinearMap.funLeft F2 F2 eQ.symm)

omit [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q'] in
/-- A vector is a relabelled stabilizer exactly when the vector relabelled back is a stabilizer. -/
theorem mem_stabR {S : Submodule F2 (Q → F2)} {v : Q' → F2} :
    v ∈ stabR eQ S ↔ v ∘ eQ.symm ∈ S := Iff.rfl

end Reindex

/-! ### Both sectors of `hgp H H` -/

section HGP

open HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  (H : Matrix κ ι F2)

/-- The stabilizers of the other sector: the span of the rows of `hgpHX H H`. -/
abbrev stabZ : Submodule F2 (Qb κ ι → F2) := LinearCode.ofGenerator (hgpHX H H)

omit [Fintype κ] [Fintype ι] in
/-- The checks of the other sector of `hgp H H` are the checks `hgpHX H H` relabelled by the swap
of the two factors. -/
theorem hgpHZ_eq :
    hgpHZ H H = (hgpHX H H).submatrix (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) := by
  rw [hgpHZ_eq_submatrix_hgpHX]
  rfl

omit [Fintype κ] [Fintype ι] in
/-- The stabilizers of the other sector are the relabelled stabilizers. -/
theorem stabZ_eq_comap : stabZ H = stabR (hgpSwapEquiv κ ι κ ι) (stab H) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, mem_stabR]
    have : (hgpHX H H).row g ∘ (hgpSwapEquiv κ ι κ ι).symm = (hgpHZ H H).row g.swap := by
      funext q
      simp only [Function.comp, Matrix.row]
      rw [hgpHX_eq_submatrix_hgpHZ]
      simp
    rw [this]
    exact LinearCode.row_mem_ofGenerator _ _
  · intro v hv
    rw [mem_stabR] at hv
    have hle : stab H ≤ (stabZ H).comap (LinearMap.funLeft F2 F2 (hgpSwapEquiv κ ι κ ι)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change (hgpHZ H H).row g ∘ hgpSwapEquiv κ ι κ ι ∈ stabZ H
      have : (hgpHZ H H).row g ∘ hgpSwapEquiv κ ι κ ι = (hgpHX H H).row g.swap := by
        funext q
        simp only [Function.comp, Matrix.row]
        rw [hgpHX_eq_submatrix_hgpHZ]
        simp
      rw [this]
      exact LinearCode.row_mem_ofGenerator _ _
    have h2 := hle hv
    rw [Submodule.mem_comap] at h2
    change (v ∘ (hgpSwapEquiv κ ι κ ι).symm) ∘ hgpSwapEquiv κ ι κ ι ∈ stabZ H at h2
    have h3 : (v ∘ (hgpSwapEquiv κ ι κ ι).symm) ∘ hgpSwapEquiv κ ι κ ι = v := by
      funext q
      simp
    rwa [h3] at h2

end HGP

/-- **The union bound** for a sum of nonnegative weights: the weight of `P ∨ Q` is at most the
weight of `P` plus the weight of `Q`. -/
theorem sum_filter_or_le {γ : Type*} [Fintype γ] {w : γ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (P Q : γ → Prop) [DecidablePred P] [DecidablePred Q] :
    ∑ x with (P x ∨ Q x), w x ≤ ∑ x with P x, w x + ∑ x with Q x, w x := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := hw x
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ, this]

end SingleShotCSS
