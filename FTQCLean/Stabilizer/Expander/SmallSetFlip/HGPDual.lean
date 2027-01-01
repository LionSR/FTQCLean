/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.SmallSetFlip.HGP

/-!
# The small-set-flip decoder for `X`-errors of quantum expander codes

`CSSCode.add_ssfDecoder_hgp` corrects the `Z`-errors of the hypergraph product
`CSSCode.hgp H₁ H₂`. The `X`-errors are corrected by exchanging the two factors: the `Z`-check
matrix of `hgp H₁ H₂` is the `X`-check matrix of `hgp H₂ H₁` after relabelling the checks by
`Prod.swap` and the qubits by `hgpSwapEquiv` (`hgpHZ_eq_submatrix_hgpHX`), and conversely
(`hgpHX_eq_submatrix_hgpHZ`). The two ingredients of the generic analysis of the decoder,
robustness and distance, are invariant under such relabellings
(`SmallSetFlip.robust_submatrix`, proved once for any check matrix), so the `X`-error statement
follows from the `Z`-error statement for `hgp H₂ H₁`.

The decoder itself is not claimed to commute with the relabelling (it chooses among flips of
maximal ratio arbitrarily); the theorem is stated for the decoder run directly on the `X`-error
syndrome `H_Z e` with the flips inside one `X`-generator, as in LTZ, §3, and its correctness is
derived from the generic theorem `SmallSetFlip.add_decoder_mem_of_robust_of_colWeight`.

**Hypotheses.** For the `X`-errors of `hgp H₁ H₂` the roles of the factors are exchanged:
`IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁` (expansion of the columns of `H₂` and of the rows of
`H₁`). For `H₁ = H₂ = H` both versions are LTZ's hypotheses on the Tanner graph of `H`.

Source: A. Leverrier, J.-P. Tillich and G. Zémor, *Quantum expander codes*, arXiv:1504.00822,
Theorem 1 ("the same holds for `X`-errors by symmetry", §2); N. P. Breuckmann and
J. N. Eberhardt, *Quantum low-density parity-check codes*, arXiv:2103.06309v2, §4.1 (L504) and
§6.3 (L776).

## Main definitions

* `CSSCode.hgpFlipsX`: the vectors supported inside one `X`-generator of `hgp H₁ H₂`.

## Main statements

* `SmallSetFlip.robust_submatrix`: robustness is invariant under relabelling checks and qubits.
* `CSSCode.hgpHZ_mulVec_eq`: the `X`-error syndrome of `hgp H₁ H₂` is the `Z`-error syndrome
  of `hgp H₂ H₁` after relabelling.
* `CSSCode.zDistGE_hgp_of_isLTZExpanding`, `CSSCode.xDistGE_hgp_of_isLTZExpanding`: distance
  from expansion.
* `CSSCode.add_ssfDecoderX_hgp`: the small-set-flip decoder corrects every `X`-error of weight
  at most `min(m₁, m₂) / (1 + 3 max(Δ₁, Δ₂))`.
* `CSSCode.add_ssfDecoder_hgp_both`: both error types under both sets of hypotheses.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ ι' ρ' : Type*} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ']

/-- **Robustness is invariant under relabelling** (LTZ, arXiv:1504.00822, Lemma 5 is stated
up to the symmetry exchanging the factors; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1,
L504). If every error `ε` of weight at most `W` with `H ε ≠ 0` has a nonzero flip `F ∈ 𝓕`
with `|F| + c |H (ε + F)| ≤ c |H ε|`, then the same holds for `H.submatrix τ σ` and any family
`𝓕'` containing `F ∘ σ` for every `F ∈ 𝓕`. -/
theorem robust_submatrix (H : Matrix ρ ι F2) (τ : ρ' ≃ ρ) (σ : ι' ≃ ι)
    (𝓕 : Finset (ι → F2)) (𝓕' : Finset (ι' → F2)) (h𝓕 : ∀ F ∈ 𝓕, F ∘ σ ∈ 𝓕') {c W : ℕ}
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε)) :
    ∀ ε : ι' → F2, hammingNorm ε ≤ W → H.submatrix τ σ *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕', F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H.submatrix τ σ *ᵥ (ε + F)) ≤
        c * hammingNorm (H.submatrix τ σ *ᵥ ε) := by
  intro ε hε hs
  rw [submatrix_mulVec_equiv] at hs
  have hs' : H *ᵥ (ε ∘ σ.symm) ≠ 0 := by
    intro h0
    exact hs (by rw [h0]; rfl)
  obtain ⟨F, hF, hF0, hFc⟩ := hrob (ε ∘ σ.symm) (by rwa [hammingNorm_comp_equiv]) hs'
  refine ⟨F ∘ σ, h𝓕 F hF, fun h ↦ hF0 ?_, ?_⟩
  · funext q
    simpa using congrFun h (σ.symm q)
  · rw [submatrix_mulVec_equiv, submatrix_mulVec_equiv, hammingNorm_comp_equiv,
      hammingNorm_comp_equiv, hammingNorm_comp_equiv]
    have hcomp : (ε + F ∘ σ) ∘ σ.symm = ε ∘ σ.symm + F := by
      funext q; simp
    rwa [hcomp]

end SmallSetFlip

namespace CSSCode

open SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

open Classical in
/-- **The candidate flips for `X`-errors** of `CSSCode.hgp H₁ H₂`: the vectors supported inside
the support of one `X`-generator (LTZ, arXiv:1504.00822, §3, with the roles of `X` and `Z`
exchanged; Breuckmann–Eberhardt, arXiv:2103.06309v2, §6.3, L776). -/
noncomputable def hgpFlipsX (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    Finset ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) :=
  univ.filter fun F ↦ ∃ g, ∀ q, F q ≠ 0 → hgpHX H₁ H₂ g q ≠ 0

/-- A `Z`-flip of `hgp H₂ H₁`, relabelled, is an `X`-flip of `hgp H₁ H₂` (Tillich–Zémor's
symmetry of the hypergraph product; Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1). -/
theorem comp_mem_hgpFlipsX {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {F : (n₂ × n₁) ⊕ (r₂ × r₁) → F2} (hF : F ∈ hgpFlips H₂ H₁) :
    F ∘ hgpSwapEquiv r₁ n₁ r₂ n₂ ∈ hgpFlipsX H₁ H₂ := by
  classical
  simp only [hgpFlips, hgpFlipsX, mem_filter, mem_univ, true_and] at hF ⊢
  obtain ⟨g, hg⟩ := hF
  refine ⟨g.swap, fun q hq ↦ ?_⟩
  rw [hgpHX_eq_submatrix_hgpHZ, submatrix_apply, Prod.swap_swap]
  exact hg _ hq

omit [DecidableEq r₁] [DecidableEq n₂] in
/-- **The `X`-error syndrome of `hgp H₁ H₂` is a `Z`-error syndrome of `hgp H₂ H₁`**
(Tillich–Zémor's symmetry of the hypergraph product; Breuckmann–Eberhardt, arXiv:2103.06309v2,
§3.1): `H_Z e = (H_X' (e ∘ σ⁻¹)) ∘ swap`, with `H_X'` the `X`-check matrix of `hgp H₂ H₁` and
`σ = hgpSwapEquiv`. -/
theorem hgpHZ_mulVec_eq (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    hgpHZ H₁ H₂ *ᵥ e =
      (hgpHX H₂ H₁ *ᵥ (e ∘ (hgpSwapEquiv r₁ n₁ r₂ n₂).symm)) ∘ Equiv.prodComm n₁ r₂ := by
  rw [hgpHZ_eq_submatrix_hgpHX]
  exact submatrix_mulVec_equiv _ _ (Equiv.prodComm n₁ r₂) _

/-- **The `Z`-distance of `hgp H₁ H₂` from expansion** (LTZ, arXiv:1504.00822, Proposition 3
and Corollary 1; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L504): under
`IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, every `Z`-logical candidate of weight at most
`min(m₁, m₂)` is a stabilizer. -/
theorem zDistGE_hgp_of_isLTZExpanding {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) :
    (CSSCode.hgp H₁ H₂).ZDistGE (min m₁ m₂ + 1) := by
  have hdeg₂ : ∀ i, hammingNorm (H₂ᵀ.col i) = Δ₂ := hL.row_weight₂
  have hδ₁ : δ₁ < 1 / 2 := by linarith [hL.δ₁_lt]
  have hδ₂ : δ₂ < 1 / 2 := by linarith [hL.δ₂_lt]
  rw [← CSSCode.le_zDistance_iff]
  refine le_trans ?_ (CSSCode.min_minDist_le_zDistance_hgp H₁ H₂)
  refine le_min ?_ ?_
  · rw [LinearCode.natCast_le_minDist_iff]
    intro x hx hx0
    by_contra hlt
    exact hx0 (eq_zero_of_mulVec_eq_zero hL.col_weight₁ hL.pos₁ hL.expand₁ hδ₁
      (LinearCode.mem_ofCheck.1 hx) (by omega))
  · rw [LinearCode.natCast_le_minDist_iff]
    intro x hx hx0
    by_contra hlt
    exact hx0 (eq_zero_of_mulVec_eq_zero hdeg₂ hL.pos₂ hL.expand₂ hδ₂
      (LinearCode.mem_ofCheck.1 hx) (by omega))

/-- **The `X`-distance of `hgp H₁ H₂` from expansion of the exchanged factors** (LTZ,
arXiv:1504.00822, Proposition 3 and Corollary 1; Breuckmann–Eberhardt, arXiv:2103.06309v2,
§4.1, L504): under `IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁`, every `X`-logical candidate of
weight at most `min(m₂, m₁)` is a stabilizer. -/
theorem xDistGE_hgp_of_isLTZExpanding {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁) :
    (CSSCode.hgp H₁ H₂).XDistGE (min m₂ m₁ + 1) :=
  (CSSCode.zDistGE_hgp_iff H₂ H₁ _).1 (zDistGE_hgp_of_isLTZExpanding hL)

/-- **Robustness for `X`-errors** (LTZ, arXiv:1504.00822, Lemma 5 for the exchanged factors;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L504): under
`IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁`, every `X`-error of weight at most `min(m₂, m₁)` with
nonzero syndrome admits a nonzero flip inside one `X`-generator decreasing the syndrome weight
by a third of its size. -/
theorem exists_flipX_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ}
    {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁)
    (ε : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (hε : hammingNorm ε ≤ min m₂ m₁)
    (hs : hgpHZ H₁ H₂ *ᵥ ε ≠ 0) :
    ∃ F ∈ hgpFlipsX H₁ H₂, F ≠ 0 ∧ hammingNorm F + 3 * hammingNorm (hgpHZ H₁ H₂ *ᵥ (ε + F)) ≤
      3 * hammingNorm (hgpHZ H₁ H₂ *ᵥ ε) := by
  have h := robust_submatrix (hgpHX H₂ H₁) (Equiv.prodComm n₁ r₂) (hgpSwapEquiv r₁ n₁ r₂ n₂)
    (hgpFlips H₂ H₁) (hgpFlipsX H₁ H₂) (fun F hF ↦ comp_mem_hgpFlipsX hF)
    (exists_flip_hgp hL)
  have hHZ : (hgpHX H₂ H₁).submatrix (Equiv.prodComm n₁ r₂) (hgpSwapEquiv r₁ n₁ r₂ n₂) =
      hgpHZ H₁ H₂ := (hgpHZ_eq_submatrix_hgpHX H₁ H₂).symm
  rw [hHZ] at h
  exact h ε hε hs

/-- **The small-set-flip decoder corrects adversarial `X`-errors on quantum expander codes**
(Leverrier–Tillich–Zémor, arXiv:1504.00822, Theorem 1, for the `X`-errors of the hypergraph
product of two check matrices; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L504 and §6.3,
L776). Under the expansion hypotheses for the exchanged factors,
`IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁`, every `X`-error `e` of `hgp H₁ H₂` with
`(1 + 3 max(Δ₂, Δ₁)) |e| ≤ min(m₂, m₁)` is corrected by the small-set-flip decoder run on the
syndrome `H_Z e` with the flips inside one `X`-generator: the residual has zero syndrome and is
an `X`-stabilizer. -/
theorem add_ssfDecoderX_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ}
    {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁)
    (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (he : (1 + 3 * max Δ₂ Δ₁) * hammingNorm e ≤ min m₂ m₁) :
    hgpHZ H₁ H₂ *ᵥ (e + decoder (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (hgpHZ H₁ H₂ *ᵥ e)) = 0 ∧
      e + decoder (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (hgpHZ H₁ H₂ *ᵥ e) ∈
        (CSSCode.hgp H₁ H₂).C_X := by
  have hX := xDistGE_hgp_of_isLTZExpanding hL
  rw [CSSCode.hgp, CSSCode.xDistGE_ofCheck_iff] at hX
  refine add_decoder_mem_of_robust_of_colWeight (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂)
    (LinearCode.ofGenerator (hgpHX H₁ H₂) : Set _) (exists_flipX_hgp hL)
    (fun ε hε h0 ↦ hX ε h0 (by omega)) ?_ e he
  intro q
  have hcol : hammingNorm (fun i ↦ hgpHZ H₁ H₂ i q) =
      hammingNorm ((hgpHX H₂ H₁).col (hgpSwapEquiv r₁ n₁ r₂ n₂ q)) := by
    rw [← hammingNorm_comp_equiv (Equiv.prodComm n₁ r₂)]
    congr 1
    funext i
    rw [hgpHZ_eq_submatrix_hgpHX]
    rfl
  rw [hcol]
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · have h := hammingNorm_col_hgpHX_inl H₂ H₁ j₂ j₁
    rw [hL.col_weight₁] at h
    exact (le_of_eq h).trans (le_max_left _ _)
  · have h := hammingNorm_col_hgpHX_inr H₂ H₁ i₂ i₁
    rw [hL.row_weight₂] at h
    exact (le_of_eq h).trans (le_max_right _ _)

/-- **The small-set-flip decoder corrects both error types** (Leverrier–Tillich–Zémor,
arXiv:1504.00822, Theorem 1; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L504 and §6.3,
L776). Under the expansion hypotheses for both orderings of the factors, an `X`-error `eX` and a
`Z`-error `eZ` with `(1 + 3 max(Δ₁, Δ₂)) |e| ≤ min(m₁, m₂)` are both corrected, modulo
`X`- and `Z`-stabilizers respectively. For `H₁ = H₂ = H` the two hypotheses are LTZ's. -/
theorem add_ssfDecoder_hgp_both {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂)
    (hX : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ₂' δ₁')
    (eX eZ : (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (heX : (1 + 3 * max Δ₂' Δ₁') * hammingNorm eX ≤ min m₂' m₁')
    (heZ : (1 + 3 * max Δ₁ Δ₂) * hammingNorm eZ ≤ min m₁ m₂) :
    eX + decoder (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (hgpHZ H₁ H₂ *ᵥ eX) ∈
        (CSSCode.hgp H₁ H₂).C_X ∧
      eZ + decoder (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (hgpHX H₁ H₂ *ᵥ eZ) ∈
        (CSSCode.hgp H₁ H₂).C_Z :=
  ⟨(add_ssfDecoderX_hgp hX eX heX).2, (add_ssfDecoder_hgp hZ eZ heZ).2⟩

end CSSCode
