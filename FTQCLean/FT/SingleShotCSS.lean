/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotThreshold

/-!
# Both Pauli sectors of the single-shot memory

The single-shot memory of `FTQCLean.FT.SingleShotMemory` decodes one Pauli sector: errors
detected by the checks `HX`, up to the stabilizers `S`. A CSS memory must also correct the
other sector. On `hgp H H` the other sector is the first one after relabelling:
`hgpHZ H H = (hgpHX H H).submatrix Prod.swap (hgpSwapEquiv …)` (`hgpHZ_eq_submatrix_hgpHX`).

## Results

* `isLocalStochastic_equiv`, `isLocalStochastic_toLeft`, `isLocalStochastic_toRight`: relabelling
  the locations, or restricting to one summand, keeps local stochastic noise local stochastic.
* `phys_reindex`, `physFinal_reindex`, `logicalError_reindex`, `sum_logicalError_reindex`: the
  single-shot rounds commute with relabellings `eC : κ' ≃ κ` of the checks and `eQ : Q' ≃ Q` of
  the qubits. The decoder of the relabelled code is the relabelled decoder `decR`.
* `stabZ_eq_comap`: the stabilizers of the other sector of `hgp H H` (the span of the rows of
  `hgpHX H H`) are the relabelled stabilizers `stab H`.
* `hgp_css_memory_threshold`: the CSS memory on `hgp H H` for one code `H` with the expansion
  key; `exists_hgp_css_memory_threshold` instantiates it on Gallager codes.
* `exists_hgp_css_memory_threshold`: **a CSS quantum memory.** Let the faults of both sectors
  (qubit and syndrome errors of each type, possibly correlated with each other) be local
  stochastic with rate at most `p_th(r)`. Decode each sector single-shot with the small-set-flip
  decoder. Then a logical error in either sector after `T` noisy rounds and a final perfect round
  has probability at most `2 (T + 1) · 2 |V| / (e Δ_G) · 2^{-t}`.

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
  [Fintype κ'] [Fintype Q'] [DecidableEq κ'] [DecidableEq Q'] {T : ℕ}
  (HX : Matrix κ Q F2) (eC : κ' ≃ κ) (eQ : Q' ≃ Q)

/-- The relabelling of the faults. -/
def eF : Fin T × (Q' ⊕ κ') ≃ Fin T × (Q ⊕ κ) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr eQ eC)

/-- The relabelled decoder. -/
def decR (decS : (κ → F2) → (κ → F2) × (Q → F2)) : (κ' → F2) → (κ' → F2) × (Q' → F2) :=
  fun σ => ((decS (σ ∘ eC.symm)).1 ∘ eC, (decS (σ ∘ eC.symm)).2 ∘ eQ)

theorem errQ_slice_map (t : ℕ) (Φ : Finset (Fin T × (Q' ⊕ κ'))) :
    errQ (slice t ((eF eC eQ).finsetCongr Φ)) ∘ eQ = errQ (slice t Φ) := by
  funext q
  simp [errQ, mem_slice, Equiv.finsetCongr_apply, mem_map_equiv, eF]

theorem errC_slice_map (t : ℕ) (Φ : Finset (Fin T × (Q' ⊕ κ'))) :
    errC (slice t ((eF eC eQ).finsetCongr Φ)) ∘ eC = errC (slice t Φ) := by
  funext k
  simp [errC, mem_slice, Equiv.finsetCongr_apply, mem_map_equiv, eF]

omit [Fintype κ] [DecidableEq κ] [DecidableEq Q] [Fintype κ'] [DecidableEq Q'] [DecidableEq κ'] in
theorem submatrix_mulVec_comp (v : Q → F2) :
    HX.submatrix eC eQ *ᵥ (v ∘ eQ) = (HX *ᵥ v) ∘ eC := by
  rw [submatrix_mulVec_equiv]
  funext k
  simp [Function.comp_def]

/-- **The single-shot rounds commute with relabellings.** -/
theorem phys_reindex (decS : (κ → F2) → (κ → F2) × (Q → F2)) (Φ : Finset (Fin T × (Q' ⊕ κ'))) :
    ∀ t, phys (HX.submatrix eC eQ) (decR eC eQ decS) t Φ =
      phys HX decS t ((eF eC eQ).finsetCongr Φ) ∘ eQ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    change phys (HX.submatrix eC eQ) (decR eC eQ decS) t Φ + errQ (slice t Φ) +
      (decR eC eQ decS (HX.submatrix eC eQ *ᵥ (phys (HX.submatrix eC eQ) (decR eC eQ decS) t Φ +
        errQ (slice t Φ)) + errC (slice t Φ))).2 =
      (phys HX decS t ((eF eC eQ).finsetCongr Φ) + errQ (slice t ((eF eC eQ).finsetCongr Φ)) +
        (decS (HX *ᵥ (phys HX decS t ((eF eC eQ).finsetCongr Φ) +
          errQ (slice t ((eF eC eQ).finsetCongr Φ))) +
            errC (slice t ((eF eC eQ).finsetCongr Φ)))).2) ∘ eQ
    rw [ih, ← errQ_slice_map eC eQ t Φ, ← errC_slice_map eC eQ t Φ, ← Pi.add_comp,
      submatrix_mulVec_comp, ← Pi.add_comp]
    funext q
    simp [decR, Function.comp_def]
    rfl

theorem physFinal_reindex (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (Φ : Finset (Fin T × (Q' ⊕ κ'))) :
    physFinal (HX.submatrix eC eQ) (decR eC eQ decS) Φ =
      physFinal HX decS ((eF eC eQ).finsetCongr Φ) ∘ eQ := by
  unfold physFinal
  rw [phys_reindex, submatrix_mulVec_comp]
  funext q
  simp [decR, Function.comp_def]

/-- The relabelled stabilizers. -/
def stabR (S : Submodule F2 (Q → F2)) : Submodule F2 (Q' → F2) :=
  S.comap (LinearMap.funLeft F2 F2 eQ.symm)

omit [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q'] in
theorem mem_stabR {S : Submodule F2 (Q → F2)} {v : Q' → F2} :
    v ∈ stabR eQ S ↔ v ∘ eQ.symm ∈ S := Iff.rfl

theorem logicalError_reindex (S : Submodule F2 (Q → F2))
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (Φ : Finset (Fin T × (Q' ⊕ κ'))) :
    LogicalError (HX.submatrix eC eQ) (stabR eQ S) (decR eC eQ decS) Φ ↔
      LogicalError HX S decS ((eF eC eQ).finsetCongr Φ) := by
  unfold LogicalError
  rw [mem_stabR, physFinal_reindex]
  have : physFinal HX decS ((eF eC eQ).finsetCongr Φ) ∘ eQ ∘ eQ.symm =
      physFinal HX decS ((eF eC eQ).finsetCongr Φ) := by
    funext q
    simp
  rw [← Function.comp_assoc] at this
  rw [this]

/-- **The logical error of the relabelled memory** is the logical error of the memory under the
relabelled noise. -/
theorem sum_logicalError_reindex (S : Submodule F2 (Q → F2))
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (w : Finset (Fin T × (Q' ⊕ κ')) → ℝ) :
    ∑ Φ with LogicalError (HX.submatrix eC eQ) (stabR eQ S) (decR eC eQ decS) Φ, w Φ =
      ∑ Φ with LogicalError HX S decS Φ, w ((eF eC eQ).symm.finsetCongr Φ) := by
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (eF eC eQ).finsetCongr _ _ fun Φ => ?_
  rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]
  exact if_congr (logicalError_reindex HX eC eQ S decS Φ) rfl rfl

end Reindex

/-! ### Both sectors of `hgp H H` -/

section HGP

open HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  (H : Matrix κ ι F2)

/-- The stabilizers of the other sector: the span of the rows of `hgpHX H H`. -/
abbrev stabZ : Submodule F2 (Qb κ ι → F2) := LinearCode.ofGenerator (hgpHX H H)

omit [Fintype κ] [Fintype ι] in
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

/-- **The other sector of `hgp H H` is the first one, relabelled**: its logical error is the
logical error of the first sector under the relabelled noise, when it is decoded by the
relabelled decoder. -/
theorem sum_logicalErrorZ_eq {T : ℕ} (decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (w : Finset (Fin T × (Qb κ ι ⊕ (ι × κ))) → ℝ) :
    ∑ Φ with LogicalError (hgpHZ H H) (stabZ H)
        (decR (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) decS) Φ, w Φ =
      ∑ Φ with LogicalError (hgpHX H H) (stab H) decS Φ,
        w ((eF (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι)).symm.finsetCongr Φ) := by
  have h := sum_logicalError_reindex (hgpHX H H) (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι)
    (stab H) decS w
  simp only [← hgpHZ_eq, ← stabZ_eq_comap] at h
  exact h

end HGP

open HGPSSF

theorem sum_filter_or_le {γ : Type*} [Fintype γ] {w : γ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (P Q : γ → Prop) [DecidablePred P] [DecidablePred Q] :
    ∑ x with (P x ∨ Q x), w x ≤ ∑ x with P x, w x + ∑ x with Q x, w x := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := hw x
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ, this]

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **A CSS quantum memory on the hypergraph product of one code** (Fawzi–Grospellier–Leverrier,
Theorem 1, per code). Let `H` have column and row weights at most `r`, let the small-set-flip
decoder of `hgp H H` satisfy the expansion key at width `W`, and let `hgp H H` have `Z`-distance at
least `W`. Let the faults of both sectors (`Φ.toLeft` for the `X`-checks `hgpHX H H`, `Φ.toRight`
for the `Z`-checks `hgpHZ H H`, possibly correlated) be local stochastic with rates at most
`p_th(r)`, the first sector decoded by `decS` and the second by the relabelled decoder `decR`.
Then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a logical error in either sector after `T` noisy
rounds and a final perfect round has probability at most
`2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem hgp_css_memory_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ))
    {w : Finset ((Fin T × (Qb κ ι ⊕ (κ × ι))) ⊕ (Fin T × (Qb κ ι ⊕ (ι × κ)))) → ℝ}
    {p : (Fin T × (Qb κ ι ⊕ (κ × ι))) ⊕ (Fin T × (Qb κ ι ⊕ (ι × κ))) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pth r) :
    ∑ Φ with (LogicalError (hgpHX H H) (stab H) decS Φ.toLeft ∨
        LogicalError (hgpHZ H H) (stabZ H)
          (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS) Φ.toRight), w Φ ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  refine (sum_filter_or_le h.nonneg _ _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ ?_
  · rw [← sum_push_filter w Finset.toLeft (LogicalError (hgpHX H H) (stab H) decS)]
    exact hgp_memory_threshold hr hkey hdist hcn hrn ht1 ht decS hdecS
      (isLocalStochastic_toLeft h) fun _ => hp _
  · rw [← sum_push_filter w Finset.toRight, sum_logicalErrorZ_eq]
    exact hgp_memory_threshold hr hkey hdist hcn hrn ht1 ht decS hdecS
      (isLocalStochastic_equiv (isLocalStochastic_toRight h) _) fun _ => hp _

-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **A CSS quantum memory on hypergraph products of Gallager codes** (Fawzi–Grospellier–
Leverrier, Theorem 1). For `121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, some Gallager code
`H` (bit degree `c`, check degree `r`) has a hypergraph product with at least `(n - c b)²`
logical qubits and both distances greater than `A`, such that the following holds. The faults
`Φ` of both sectors are labelled by `Φ.toLeft` (qubit errors detected by the `X`-checks
`hgpHX H H`, and their syndrome errors) and `Φ.toRight` (qubit errors detected by the `Z`-checks
`hgpHZ H H`, and their syndrome errors). They may be correlated, and are local stochastic with
rates at most `p_th(r)`. The first sector is decoded by stopped small-set-flip states `decS`,
the second by the same decoder relabelled (`decR`). Then for every `t ≥ 1` with
`(11 + 10 r) t ≤ A + 1`, a logical error in either sector after `T` noisy rounds and a final
perfect round has probability at most `2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_css_memory_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (decS : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
      ∀ (w : Finset ((Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
            ((Fin c × Fin b) × (Fin b × Fin r)))) ⊕
          (Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
            ((Fin b × Fin r) × (Fin c × Fin b))))) → ℝ)
        (p : (Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
            ((Fin c × Fin b) × (Fin b × Fin r)))) ⊕
          (Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
            ((Fin b × Fin r) × (Fin c × Fin b)))) → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pth r) →
        ∑ Φ with (LogicalError (hgpHX H H) (stab H) decS Φ.toLeft ∨
            LogicalError (hgpHZ H H) (stabZ H)
              (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS) Φ.toRight), w Φ ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht decS hdecS w p h hp =>
    hgp_css_memory_threshold (by omega) (key40 hUA40 hUB40) hdist (fun j => (hcn j).trans_le hc)
      (fun i => (hrn i).le) ht1 ht decS hdecS h hp⟩

end SingleShotCSS
