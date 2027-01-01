/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.SmallSetFlip.Noisy

/-!
# The residual of small-set-flip at termination with a noisy syndrome

Fawzi, Grospellier and Leverrier bound the residual error left by the small-set-flip decoder
when it stops on a syndrome read with errors: if the remaining error `E ⊕ Ê` is reduced and
small, then `|E ⊕ Ê| ≤ c₀ |D ∩ σ_X(E ⊕ Ê)|`, where `D` is the syndrome error (FGL,
arXiv:1808.03821v1, Corollary 3 (`coro:error_qubits_syn`), lines 606–618, from Proposition 4
(`prop:error_qubits_syn`), lines 583–592, and Lemma 5 (`lem:robust`), lines 596–603).

The only property of the decoder used is the stopping condition: no flip of `𝓕` decreases the
weight of the final syndrome `σ_X(E ⊕ Ê) ⊕ D`. This file isolates that statement as a property
of a check matrix, a family of flips and a weight on the qubits:

* `SmallSetFlip.IsSSFStop H 𝓕 wt W a b c₀`: every error `e` of weight at most `W` that is reduced
  for the weighted weight `wt` (no vector of zero syndrome lowers it) and whose syndrome `H e + D`
  is stopped (no flip of `𝓕` lowers its weight) has weighted weight at most `c₀ |D|`; the weights
  lie between `a > 0` and `b`.

and proves it for the `Z`-errors of the hypergraph product of two expanding check matrices with
`δ < 1/16`, FGL's condition, the weight of FGL's normalized weight, `W = min(m₁, m₂)` and any
`c₀` with `4 ≤ (1 - 16 δ) c₀`.

The source states the bound with `|D ∩ σ_X(E ⊕ Ê)|`; here it is stated with `|D|`. The two are
equivalent for the use made of it (FGL, proof of Lemma 18, lines 896–902), where `D` is first
cut down to the checks acting on the error.

## Main definitions

* `SmallSetFlip.IsSSFStop`: the stopped-syndrome bound.

## Main statements

* `CSSCode.wNorm_le_of_stopped_hgp`: `(1 - 16 δ) N(e) ≤ 4 |D|` for a reduced error `e` of a
  quantum expander code with a stopped syndrome `H e + D`.
* `CSSCode.isSSFStop_hgp`: the `Z`-errors of `CSSCode.hgp H₁ H₂` satisfy `IsSSFStop`.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- **The stopped-syndrome bound** (FGL, arXiv:1808.03821v1, Corollary 3
(`coro:error_qubits_syn`), lines 606–618). The weights `wt` of the qubits lie between `a > 0` and
`b`, and every error `e` of weight at most `W` that is reduced for the weighted weight `wt`
(adding a vector of zero syndrome does not lower it, FGL's "reduced") and whose observed syndrome
`H e + D` is stopped (no flip of `𝓕` lowers its weight: the termination condition of FGL's
Algorithm 2) has weighted weight at most `c₀ |D|`. -/
structure IsSSFStop (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (wt : ι → ℕ) (W a b c₀ : ℕ) :
    Prop where
  /-- The least weight of a qubit is positive. -/
  pos : 0 < a
  /-- Every qubit has weight at least `a`. -/
  lo : ∀ q, a ≤ wt q
  /-- Every qubit has weight at most `b`. -/
  hi : ∀ q, wt q ≤ b
  /-- A reduced small error with a stopped syndrome has weighted weight at most `c₀ |D|`. -/
  stop : ∀ (e : ι → F2) (D : ρ → F2), hammingNorm e ≤ W →
    (∀ x, H *ᵥ x = 0 → wNorm wt e ≤ wNorm wt (e + x)) →
    (∀ F ∈ 𝓕, hammingNorm (H *ᵥ e + D) ≤ hammingNorm (H *ᵥ e + D + H *ᵥ F)) →
    wNorm wt e ≤ c₀ * hammingNorm D

end SmallSetFlip

namespace CSSCode

open SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **The residual of a quantum expander code at termination** (FGL, arXiv:1808.03821v1,
Proposition 4 (`prop:error_qubits_syn`), lines 583–592, at `β = 0`, with Lemma 5 (`lem:robust`),
lines 596–603: Corollary 3 (`coro:error_qubits_syn`), lines 606–618, in the normalized weight).
Let `e` be an error of weight at most `min(m₁, m₂)`, reduced for the weighted weight `N` against
every `Z`-generator, and let `D` be a syndrome error such that no flip of `hgpFlips H₁ H₂` lowers
the weight of `H e + D`. Then `(1 - 16 δ) N(e) ≤ 4 |D|`. -/
theorem wNorm_le_of_stopped_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hδ0 : 0 ≤ δ)
    (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (D : r₁ × n₂ → F2) (hem : hammingNorm e ≤ min m₁ m₂)
    (hred : ∀ g, wNorm (hgpWeight Δ₁ Δ₂) e ≤
      wNorm (hgpWeight Δ₁ Δ₂) (e + (hgpHZ H₁ H₂).row g))
    (hstop : ∀ F ∈ hgpFlips H₁ H₂, hammingNorm (hgpHX H₁ H₂ *ᵥ e + D) ≤
      hammingNorm (hgpHX H₁ H₂ *ᵥ e + D + hgpHX H₁ H₂ *ᵥ F)) :
    (1 - 16 * δ) * (wNorm (hgpWeight Δ₁ Δ₂) e : ℝ) ≤ 4 * hammingNorm D := by
  obtain ⟨T, U, h1, h2, h3, -⟩ := peel_hgp hL hδ0 _ hstop e hem hred
  have hrob := robust_hgp hL hδ0 e hem hred
  have hD := SingleShot.hammingNorm_le_ov_add (hgpHX H₁ H₂ *ᵥ e) D
  have hU : (hammingNorm (hgpHX H₁ H₂ *ᵥ e) : ℝ) ≤ U + hammingNorm D := by
    exact_mod_cast hD.trans (by omega)
  have h2' : (2 * U : ℝ) ≤ T := by exact_mod_cast h2
  nlinarith

/-- **The stopped-syndrome bound for quantum expander codes** (FGL, arXiv:1808.03821v1,
Corollary 3 (`coro:error_qubits_syn`), lines 606–618, with `δ < 1/16`). Under the expansion
hypotheses `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ` with `0 ≤ δ`, the `X`-checks, the flips of
`hgpFlips H₁ H₂` and the weights of FGL's normalized weight satisfy `IsSSFStop` with
`W = min(m₁, m₂)`, weights between `min(Δ₁, Δ₂)` and `max(Δ₁, Δ₂)`, and any `c₀` with
`4 ≤ (1 - 16 δ) c₀`. -/
theorem isSSFStop_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ : ℝ}
    (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hδ0 : 0 ≤ δ) {c₀ : ℕ}
    (hc : 4 ≤ (1 - 16 * δ) * c₀) :
    IsSSFStop (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (hgpWeight Δ₁ Δ₂) (min m₁ m₂)
      (min Δ₁ Δ₂) (max Δ₁ Δ₂) c₀ where
  pos := lt_min hL.pos₁ hL.pos₂
  lo := min_le_hgpWeight Δ₁ Δ₂
  hi := hgpWeight_le_max Δ₁ Δ₂
  stop e D hem hred hstop := by
    have hred' : ∀ g, wNorm (hgpWeight Δ₁ Δ₂) e ≤
        wNorm (hgpWeight Δ₁ Δ₂) (e + (hgpHZ H₁ H₂).row g) := fun g ↦
      hred _ (hgpHX_mulVec_eq_zero_of_mem H₁ H₂ (LinearCode.row_mem_ofGenerator _ g))
    have key := wNorm_le_of_stopped_hgp hL hδ0 e D hem hred' hstop
    have hN : (0 : ℝ) ≤ wNorm (hgpWeight Δ₁ Δ₂) e := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    have h : (wNorm (hgpWeight Δ₁ Δ₂) e : ℝ) ≤ c₀ * hammingNorm D := by
      nlinarith [mul_le_mul_of_nonneg_right hc hN, mul_le_mul_of_nonneg_left key hc0]
    exact_mod_cast h

end CSSCode
