/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.GoodExpanderCodes
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# Quantum LDPC codes from good classical LDPC codes

The hypergraph product of a parity-check matrix `H` with itself, when `H` has linearly
independent rows, is a `[[n² + (n - k)², k², ≥ d]]` CSS code, where `[n, k, d]` are the
parameters of the code checked by `H`: the transposed code `ker Hᵀ` is zero, so it contributes
no logical qubits and no low-weight logical operators. Applied to the parity-check matrix of
the good LDPC code of an expander, this is the quantum code of the notes: constant rate,
distance proportional to the square root of the length, and checks of bounded weight.

Source: R. Trivedi, NAT3045 (2026), Part 2, Section 6.4 ("The final quantum code"), with
Theorem 6.7 for the parameters of a hypergraph product.

## Main statements

* `CSSCode.hgp_self_of_linearIndependent`: the parameters `[[n² + (n - k)², k², ≥ d]]` of the
  hypergraph product of a parity-check matrix with independent rows with itself.
* `CSSCode.exists_hgp_tannerCode`: the final quantum code of Section 6.4, from the Tanner code
  of a regular spectral expander.
-/

open Finset Matrix Module

namespace CSSCode

/-- The code checked by `Hᵀ` is zero when the rows of `H` are linearly independent. -/
theorem ofCheck_transpose_eq_bot {r : ℕ} {ι : Type*} {H : Matrix (Fin r) ι F2}
    (hli : LinearIndependent F2 H.row) : LinearCode.ofCheck Hᵀ = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [LinearCode.mem_ofCheck, Matrix.mulVec_transpose] at hy
  rw [Submodule.mem_bot]
  have := Fintype.linearIndependent_iff.1 hli y
  funext i
  refine this ?_ i
  rw [← hy, Matrix.vecMul_eq_sum]
  rfl

/-- **The hypergraph product of a code with itself** (Trivedi, NAT3045 (2026), Part 2,
Section 6.4, with Theorem 6.7). If the rows of the parity-check matrix `H` are linearly
independent and `H` checks an `[n, k, d]` code, then `CSSCode.hgp H H` has `n² + (n - k)²`
qubits, encodes `k²` logical qubits and has distance at least `d`.

**Local fix (number of qubits):** the notes give `n_Q = 2 n (n - k)`. With the qubit count
`n = n_A n_Bᵀ + n_B n_Aᵀ` of their Theorem 6.7 and `C_B = Cᵀ`, the count is
`n · n + (n - k)(n - k)`; `2 n (n - k)` is what the same formula gives for `C_B = C`.
Recorded in `docs/paper-gaps/trivedi_hgp_transpose_choice.tex`. -/
theorem hgp_self_of_linearIndependent {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix (Fin r) ι F2} (hli : LinearIndependent F2 H.row) :
    Fintype.card ((ι × ι) ⊕ (Fin r × Fin r)) =
        Fintype.card ι ^ 2 + (Fintype.card ι - finrank F2 (LinearCode.ofCheck H)) ^ 2 ∧
      (CSSCode.hgp H H).toStabCode.numLogical = finrank F2 (LinearCode.ofCheck H) ^ 2 ∧
      ClassicalCode.minDist (LinearCode.ofCheck H : Set (ι → F2)) ≤
        (CSSCode.hgp H H).toStabCode.distance := by
  have hbot := ofCheck_transpose_eq_bot hli
  have hr := LinearCode.card_add_finrank_of_ofCheck_eq hli rfl
  rw [Fintype.card_fin] at hr
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [show Fintype.card ι - finrank F2 (LinearCode.ofCheck H) = r by omega]
    ring
  · rw [CSSCode.numLogical_hgp, hbot, finrank_bot]
    ring
  · refine le_trans ?_ (CSSCode.min_minDist_le_distance_hgp H H)
    rw [hbot, LinearCode.minDist_bot, min_self, min_self, min_eq_left le_top]

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **The final quantum code** (Trivedi, NAT3045 (2026), Part 2, Section 6.4). Let `G` be a
`Δ`-regular `λ`-spectral expander and let every local code be a binary `[Δ, k_B, ≥ d_B]` code.
The Tanner code `C` is an `[n, k, d]` code with `n = |E|`, `k ≥ (2 r_B - 1) n` and
`d ≥ ε_B (ε_B - λ / Δ) n`. Then there is a parity-check matrix `H` of `C` (with the redundant
checks removed) such that the hypergraph product of `H` with itself has `n² + (n - k)²`
qubits, `k²` logical qubits and distance at least every integer below `ε_B (ε_B - λ / Δ) n`,
and every check of weight at most `Δ + 2 (Δ - k_B)` and every qubit in at most
`max (2 (Δ - k_B)) Δ` checks of each type.

**Local fix (number of qubits):** the notes give `n_Q = 2 n (n - k)`; the count is
`n² + (n - k)²`, see `CSSCode.hgp_self_of_linearIndependent`. -/
theorem exists_hgp_tannerCode {Δ kB dB : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode F2 (G.incidenceSet v)} (hBdim : ∀ v, finrank F2 (B v) = kB)
    (hBdist : ∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y) :
    ∃ (r : ℕ) (H : Matrix (Fin r) G.edgeSet F2),
      LinearCode.ofCheck H = LinearCode.tannerCode G B ∧
      (2 * ((kB : ℝ) / Δ) - 1) * #G.edgeFinset ≤ finrank F2 (LinearCode.tannerCode G B) ∧
      Fintype.card ((G.edgeSet × G.edgeSet) ⊕ (Fin r × Fin r)) =
        #G.edgeFinset ^ 2 + (#G.edgeFinset - finrank F2 (LinearCode.tannerCode G B)) ^ 2 ∧
      (CSSCode.hgp H H).toStabCode.numLogical = finrank F2 (LinearCode.tannerCode G B) ^ 2 ∧
      (∀ d : ℕ, (d : ℝ) ≤ (dB : ℝ) / Δ * ((dB : ℝ) / Δ - lam / Δ) * #G.edgeFinset →
        (d : ℕ∞) ≤ (CSSCode.hgp H H).toStabCode.distance) ∧
      (hgpHX H H).RowWeightLe (Δ + 2 * (Δ - kB)) ∧ (hgpHZ H H).RowWeightLe (Δ + 2 * (Δ - kB)) ∧
      (hgpHX H H).ColWeightLe (max (2 * (Δ - kB)) Δ) ∧
      (hgpHZ H H).ColWeightLe (max (2 * (Δ - kB)) Δ) := by
  obtain ⟨r, H, hH, hli, hrow, hcol, hrate, hdist⟩ :=
    LinearCode.exists_check_tannerCode hG hexp hlam hBdim hBdist
  obtain ⟨hcard, hnum, hd⟩ := hgp_self_of_linearIndependent hli
  have hE : Fintype.card G.edgeSet = #G.edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  have hrow' : H.RowWeightLe Δ := hrow
  have hcol' : H.ColWeightLe (2 * (Δ - kB)) := hcol
  refine ⟨r, H, hH, hrate, ?_, ?_, fun d hdd ↦ ?_, rowWeightLe_hgpHX hrow' hcol',
    ?_, colWeightLe_hgpHX hcol' hrow', colWeightLe_hgpHZ hrow' hcol'⟩
  · rw [hcard, hH, hE]
  · rw [hnum, hH]
  · refine le_trans ?_ hd
    rw [hH, LinearCode.natCast_le_minDist_iff]
    intro x hx hx0
    exact_mod_cast hdd.trans (hdist x hx hx0)
  · exact rowWeightLe_hgpHZ hcol' hrow'

end CSSCode
