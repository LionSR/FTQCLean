/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SmallSetFlip.WitnessDeterministic

/-!
# The deterministic witness property for the `X`-errors of quantum expander codes

`CSSCode.hasWitnessedRounds_hgp` proves FGL's Lemma 19 (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821v1, `lem:technical lemma noisy synd`, lines 906–926) for the `Z`-errors of
`CSSCode.hgp H₁ H₂`. FGL treat the `X`-errors "in the same way" (§3.2, proof of Theorem 6): the
`Z`-check matrix of `hgp H₁ H₂` is the `X`-check matrix of `hgp H₂ H₁` after relabelling the
checks by `Prod.swap` and the qubits by `hgpSwapEquiv` (`hgpHZ_eq_submatrix_hgpHX`), and the
flips inside one `Z`-generator of `hgp H₂ H₁` become flips inside one `X`-generator of
`hgp H₁ H₂` (`comp_mem_hgpFlipsX`).

The stopped-syndrome bound `SmallSetFlip.IsSSFStop` (FGL, Corollary 3, lines 606–618) is
invariant under such relabellings (`SmallSetFlip.IsSSFStop.submatrix`, proved once for any
check matrix), as robustness is (`SmallSetFlip.robust_submatrix`). With the `X`-error sector
`CSSCode.isSSFSector_hgpX` the generic `SmallSetFlip.hasWitnessedRounds_of_stop` then gives the
witness property for the `X`-errors.

**Hypotheses.** For the `X`-errors the roles of the factors are exchanged:
`IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ δ`, as in `isSSFSector_hgpX`.

## Main statements

* `SmallSetFlip.wNorm_comp_equiv`: the weighted weight is invariant under relabelling.
* `SmallSetFlip.IsSSFStop.submatrix`: the stopped-syndrome bound is invariant under relabelling.
* `CSSCode.isSSFStopX_hgp`: the `X`-errors of `CSSCode.hgp H₁ H₂` satisfy `IsSSFStop`.
* `CSSCode.hasWitnessedRoundsX_hgp`: FGL's Lemma 19 for the `X`-errors.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ ι' ρ' : Type*} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ']

omit [Fintype ρ] [Fintype ρ'] in
/-- **The weighted weight is invariant under relabelling** (FGL, arXiv:1808.03821v1, the
normalized weight of §3.2, lines 570–580, is defined qubit by qubit): for a bijection
`σ : ι' ≃ ι`, `wNorm (wt ∘ σ) (v ∘ σ) = wNorm wt v`. -/
theorem wNorm_comp_equiv (wt : ι → ℕ) (σ : ι' ≃ ι) (v : ι → F2) :
    wNorm (wt ∘ σ) (v ∘ σ) = wNorm wt v := by
  simp only [wNorm, Function.comp]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- **The stopped-syndrome bound is invariant under relabelling** (FGL, arXiv:1808.03821v1,
Corollary 3 (`coro:error_qubits_syn`), lines 606–618, "the same holds for `X`-errors", §3.2). If
`IsSSFStop H 𝓕 wt W a b c₀` holds and `𝓕'` contains `F ∘ σ` for every `F ∈ 𝓕`, then the
relabelled check matrix `H.submatrix τ σ`, the family `𝓕'` and the weights `wt ∘ σ` satisfy
`IsSSFStop` with the same constants. -/
theorem IsSSFStop.submatrix {H : Matrix ρ ι F2} {𝓕 : Finset (ι → F2)} {wt : ι → ℕ}
    {W a b c₀ : ℕ} (hst : IsSSFStop H 𝓕 wt W a b c₀) (τ : ρ' ≃ ρ) (σ : ι' ≃ ι)
    (𝓕' : Finset (ι' → F2)) (h𝓕 : ∀ F ∈ 𝓕, F ∘ σ ∈ 𝓕') :
    IsSSFStop (H.submatrix τ σ) 𝓕' (wt ∘ σ) W a b c₀ where
  pos := hst.pos
  lo q := hst.lo (σ q)
  hi q := hst.hi (σ q)
  stop e' D' hem hred hstop := by
    have he : e' = (e' ∘ σ.symm) ∘ σ := by funext q; simp
    have hD : D' = (D' ∘ τ.symm) ∘ τ := by funext q; simp
    have hsyn : ∀ v : ι → F2, H.submatrix τ σ *ᵥ (v ∘ σ) = (H *ᵥ v) ∘ τ := fun v ↦ by
      rw [submatrix_mulVec_equiv]
      congr 2
      funext q; simp
    have key := hst.stop (e' ∘ σ.symm) (D' ∘ τ.symm)
      (by rwa [← hammingNorm_comp_equiv σ, ← he])
      (fun x hx ↦ by
        have h := hred (x ∘ σ) (by rw [hsyn, hx]; rfl)
        rw [he, ← Pi.add_comp, wNorm_comp_equiv, wNorm_comp_equiv] at h
        exact h)
      (fun F hF ↦ by
        have h := hstop (F ∘ σ) (h𝓕 F hF)
        rw [hsyn, he, hsyn, hD, ← Pi.add_comp, ← Pi.add_comp, hammingNorm_comp_equiv,
          hammingNorm_comp_equiv] at h
        simpa only [Function.comp_def, Equiv.symm_apply_apply] using h)
    rw [he, wNorm_comp_equiv, hD, hammingNorm_comp_equiv]
    exact key

end SmallSetFlip

namespace CSSCode

open CircuitMemory SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **The stopped-syndrome bound for the `X`-errors of quantum expander codes** (FGL,
arXiv:1808.03821v1, Corollary 3 (`coro:error_qubits_syn`), lines 606–618, for the `X`-errors, with
`δ < 1/16`). Under `IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ δ` with `0 ≤ δ`, the `Z`-checks of
`hgp H₁ H₂`, the flips inside one `X`-generator and FGL's normalized weight of `hgp H₂ H₁`,
relabelled, satisfy `IsSSFStop` with `W = min(m₂, m₁)`, weights between `min(Δ₂, Δ₁)` and
`max(Δ₂, Δ₁)`, and any `c₀` with `4 ≤ (1 - 16 δ) c₀`. -/
theorem isSSFStopX_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ}
    {δ : ℝ} (hL : IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ δ) (hδ0 : 0 ≤ δ) {c₀ : ℕ}
    (hc : 4 ≤ (1 - 16 * δ) * c₀) :
    IsSSFStop (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂)
      (hgpWeight Δ₂ Δ₁ ∘ hgpSwapEquiv r₁ n₁ r₂ n₂) (min m₂ m₁)
      (min Δ₂ Δ₁) (max Δ₂ Δ₁) c₀ := by
  have hHZ : hgpHZ H₁ H₂ =
      (hgpHX H₂ H₁).submatrix (Equiv.prodComm n₁ r₂) (hgpSwapEquiv r₁ n₁ r₂ n₂) :=
    hgpHZ_eq_submatrix_hgpHX H₁ H₂
  rw [hHZ]
  exact (isSSFStop_hgp hL hδ0 hc).submatrix _ _ _ fun _ hF ↦ comp_mem_hgpFlipsX hF

open Classical in
/-- **The deterministic witness property for the `X`-errors of quantum expander codes** (FGL,
arXiv:1808.03821v1, Lemma 19 (`lem:technical lemma noisy synd`), lines 906–926, for the
`X`-errors, with `δ < 1/16` as in their Corollary 3). Under `IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ δ`
with `0 ≤ δ`, columns of `H₁` of weight at most `u₁` and rows of `H₂` of weight at most `u₂ ≥ 1`,
one round of small-set-flip on the `Z`-syndrome of `CSSCode.hgp H₁ H₂` has witnessed residuals
for every `c` with `4 ≤ (1 - 16 δ) c` and every radius `d ≤ min(m₂, m₁) + 1`, with the density
constant `k = (1 + max(Δ₂, Δ₁)) (1 + (Δ₂ + Δ₁) max(Δ₂, Δ₁))`. -/
theorem hasWitnessedRoundsX_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ : ℝ} (hL : IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ δ) (hδ0 : 0 ≤ δ)
    {u₁ u₂ : ℕ} (hu₁ : H₁.ColWeightLe u₁) (hu₂ : H₂.RowWeightLe u₂) (hu₂0 : 1 ≤ u₂)
    {c d : ℕ} (hc : 4 ≤ (1 - 16 * δ) * c) (hdm : d ≤ min m₂ m₁ + 1) :
    HasWitnessedRounds (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (CSSCode.hgp H₁ H₂).C_X
      (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂))
      ((1 + max Δ₂ Δ₁) * (1 + (Δ₂ + Δ₁) * max Δ₂ Δ₁)) d c := by
  have hpos : 0 < min Δ₂ Δ₁ := lt_min hL.pos₁ hL.pos₂
  refine hasWitnessedRounds_of_stop (isSSFSector_hgpX hL hu₁ hu₂ hu₂0)
    (isSSFStopX_hgp hL hδ0 hc) ?_ hdm (Nat.le_mul_of_pos_left c hpos)
  have h1 : min Δ₂ Δ₁ + max Δ₂ Δ₁ ≤ min Δ₂ Δ₁ * (1 + max Δ₂ Δ₁) := by
    have := Nat.le_mul_of_pos_left (max Δ₂ Δ₁) hpos
    rw [mul_add, mul_one]
    omega
  calc (min Δ₂ Δ₁ + max Δ₂ Δ₁) * (1 + (Δ₂ + Δ₁) * max Δ₂ Δ₁)
      ≤ min Δ₂ Δ₁ * (1 + max Δ₂ Δ₁) * (1 + (Δ₂ + Δ₁) * max Δ₂ Δ₁) :=
        Nat.mul_le_mul_right _ h1
    _ = min Δ₂ Δ₁ * ((1 + max Δ₂ Δ₁) * (1 + (Δ₂ + Δ₁) * max Δ₂ Δ₁)) := by ring

end CSSCode
