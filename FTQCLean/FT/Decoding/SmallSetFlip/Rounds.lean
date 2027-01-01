/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.MultiRound
import FTQCLean.Stabilizer.Expander.SmallSetFlip.Noisy

/-!
# Repeated noisy rounds of small-set-flip decoding on hypergraph products of expanders

The single-shot argument of Xu et al. (arXiv:2308.08648, SI §II) for hypergraph-product codes
rests on the small-set-flip decoder of quantum expander codes tolerating syndrome errors
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, §3.2). This file instantiates the adversarial
multi-round model `FTQC.MultiRound.residual` with that decoder, for the `Z`-errors of
`CSSCode.hgp H₁ H₂`, with no hypothesis beyond the expansion of `H₁` and `H₂`.

* `FTQC.MultiRound.isRoundContracting_ssf_hgp`: one round contracts, to reduced weight at most
  `C |u|` for a syndrome error `u`, whenever `4 ≤ (1 - 16 δ) min(Δ₁, Δ₂) C`, for every input of
  reduced weight at most `A` with
  `max(Δ₁, Δ₂) (A + (Δ₁ + Δ₂) (max(Δ₁, Δ₂) A + q)) ≤ min(Δ₁, Δ₂) min(m₁, m₂)`
  (`CSSCode.exists_residual_hgp_of_le`).
* `FTQC.MultiRound.reducedWeight_residual_le_ssf_hgp`: with data errors of weight at most `p`
  and syndrome errors of weight at most `q` in every round, `C q ≤ W` and `W + p ≤ A`, the
  residual keeps reduced weight at most `W` in every round.

**Scope restriction (adversarial noise, Z-errors):** the source statements are thresholds for
local stochastic noise; here every data and syndrome error is bounded in weight, and only
`Z`-errors are treated. Recorded in `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.

Source: Q. Xu et al., arXiv:2308.08648, SI §II (Theorem `thm:single-shot-thresh`);
O. Fawzi, A. Grospellier and A. Leverrier, arXiv:1808.03821, §3.2.
-/

open Finset Matrix SmallSetFlip

namespace FTQC.MultiRound

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **One round of small-set-flip decoding with a noisy syndrome contracts**
(arXiv:2308.08648, SI §II; FGL, arXiv:1808.03821, §3.2, Corollary `coro:error_qubits_syn`, in
adversarial form). Under the expansion hypotheses, an error of reduced weight at most `A` read
with a syndrome error of weight at most `q` leaves a residual of reduced weight at most `C |u|`,
when `max(Δ₁, Δ₂) (A + (Δ₁ + Δ₂) (max(Δ₁, Δ₂) A + q)) ≤ min(Δ₁, Δ₂) min(m₁, m₂)` and
`4 ≤ (1 - 16 δ) min(Δ₁, Δ₂) C`.

**Scope restriction (adversarial noise, Z-errors):** see the module docstring and
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem isRoundContracting_ssf_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hδ0 : 0 ≤ δ)
    {A q C : ℕ}
    (hA : max Δ₁ Δ₂ * (A + (Δ₁ + Δ₂) * (max Δ₁ Δ₂ * A + q)) ≤ min Δ₁ Δ₂ * min m₁ m₂)
    (hC : 4 ≤ (1 - 16 * δ) * (min Δ₁ Δ₂ : ℕ) * C) :
    IsRoundContracting
      (Greedy.reducedWeight (CSSCode.hgp H₁ H₂).C_Z.toAddSubgroup hammingNorm)
      (hgpHX H₁ H₂).mulVecLin.toAddMonoidHom hammingNorm
      (decoder (hgpHX H₁ H₂) (CSSCode.hgpFlips H₁ H₂)) A q (fun _ b ↦ C * b) := by
  intro X u hX hu
  set S := (CSSCode.hgp H₁ H₂).C_Z.toAddSubgroup
  obtain ⟨s, hs, hsw⟩ := Greedy.exists_reducedWeight_eq S hammingNorm X
  have hs' : s ∈ LinearCode.ofGenerator (hgpHZ H₁ H₂) := hs
  have hHs := CSSCode.hgpHX_mulVec_eq_zero_of_mem H₁ H₂ hs'
  have hσ : (hgpHX H₁ H₂).mulVecLin.toAddMonoidHom X = hgpHX H₁ H₂ *ᵥ (X + s) := by
    rw [mulVec_add, hHs, add_zero]
    rfl
  have hY : hammingNorm (X + s) ≤ A := hsw ▸ hX
  have hsize : max Δ₁ Δ₂ * (hammingNorm (X + s) + (Δ₁ + Δ₂) *
      (max Δ₁ Δ₂ * hammingNorm (X + s) + hammingNorm u)) ≤ min Δ₁ Δ₂ * min m₁ m₂ := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add hY (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ hY) hu)))) hA
  obtain ⟨x, hx, hbound⟩ := CSSCode.exists_residual_hgp_of_le hL hδ0 (X + s) u hsize
  rw [hσ]
  set R := X + s + decoder (hgpHX H₁ H₂) (CSSCode.hgpFlips H₁ H₂) (hgpHX H₁ H₂ *ᵥ (X + s) + u)
    + x with hR
  have hle : Greedy.reducedWeight S hammingNorm
      (X + decoder (hgpHX H₁ H₂) (CSSCode.hgpFlips H₁ H₂) (hgpHX H₁ H₂ *ᵥ (X + s) + u)) ≤
      hammingNorm R := by
    have := Greedy.reducedWeight_le S hammingNorm
      (X + decoder (hgpHX H₁ H₂) (CSSCode.hgpFlips H₁ H₂) (hgpHX H₁ H₂ *ᵥ (X + s) + u))
      (S.add_mem hs hx)
    rw [hR]
    convert this using 2
    abel
  refine hle.trans ?_
  -- divide `(1 - 16 δ) min(Δ₁, Δ₂) |R| ≤ 4 |u| ≤ (1 - 16 δ) min(Δ₁, Δ₂) C |u|`
  set k : ℝ := (1 - 16 * δ) * (min Δ₁ Δ₂ : ℕ)
  have hk : 0 < k := by
    by_contra hk
    have : k * (C : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (by positivity)
    linarith
  have hu' : (4 : ℝ) * hammingNorm u ≤ k * C * hammingNorm u :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  have : (hammingNorm R : ℝ) ≤ C * hammingNorm u := by
    have h1 : k * hammingNorm R ≤ k * (C * hammingNorm u) := by
      exact hbound.trans (hu'.trans_eq (by ring))
    exact le_of_mul_le_mul_left h1 hk
  exact_mod_cast this

/-- **Repeated noisy rounds of small-set-flip decoding on hypergraph products of expanders**
(arXiv:2308.08648, SI §II, Theorem `thm:single-shot-thresh`, adversarial form, with the
one-round analysis of FGL, arXiv:1808.03821, §3.2). Under the expansion hypotheses with
`0 ≤ δ`, let `4 ≤ (1 - 16 δ) min(Δ₁, Δ₂) C`, `C q ≤ W`, `W + p ≤ A` and
`max(Δ₁, Δ₂) (A + (Δ₁ + Δ₂) (max(Δ₁, Δ₂) A + q)) ≤ min(Δ₁, Δ₂) min(m₁, m₂)`. If every data
error has weight at most `p`, every syndrome error weight at most `q`, and the initial residual
reduced weight at most `W`, then after every round of small-set-flip decoding the residual
`Z`-error has reduced weight at most `W`.

**Scope restriction (adversarial noise, Z-errors):** the source's single-shot threshold is
for local stochastic noise; see the module docstring and
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem reducedWeight_residual_le_ssf_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hδ0 : 0 ≤ δ)
    {A p q C W : ℕ}
    (hA : max Δ₁ Δ₂ * (A + (Δ₁ + Δ₂) * (max Δ₁ Δ₂ * A + q)) ≤ min Δ₁ Δ₂ * min m₁ m₂)
    (hC : 4 ≤ (1 - 16 * δ) * (min Δ₁ Δ₂ : ℕ) * C) (hW : C * q ≤ W) (hWA : W + p ≤ A)
    {E : ℕ → (n₁ × n₂) ⊕ (r₁ × r₂) → F2} {u : ℕ → r₁ × n₂ → F2}
    {R₀ : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hE : ∀ r, hammingNorm (E r) ≤ p)
    (hu : ∀ r, hammingNorm (u r) ≤ q)
    (h0 : Greedy.reducedWeight (CSSCode.hgp H₁ H₂).C_Z.toAddSubgroup hammingNorm R₀ ≤ W)
    (r : ℕ) :
    Greedy.reducedWeight (CSSCode.hgp H₁ H₂).C_Z.toAddSubgroup hammingNorm
      (residual (hgpHX H₁ H₂).mulVecLin.toAddMonoidHom
        (decoder (hgpHX H₁ H₂) (CSSCode.hgpFlips H₁ H₂)) E u R₀ r) ≤ W :=
  residual_le (reducedWeight_add_le _ hammingNorm_add_le) (isRoundContracting_ssf_hgp hL hδ0 hA hC)
    (fun _ _ _ _ _ hb ↦ Nat.mul_le_mul_left C hb) hE hu h0 hWA hW r

end FTQC.MultiRound
