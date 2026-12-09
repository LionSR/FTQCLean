/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SSFWitnessDual
import FTQCLean.FT.ConstantOverheadSectorSum

/-!
# Witnessed rounds for the direct sum of the two sectors of a quantum expander code

The chain of teleported gates on full Pauli errors decodes both sectors of a quantum expander
code `hgp H₁ H₂` with one small-set-flip decoder on the direct sum of the two sectors
(`CircuitMemory.IsSSFSector.sum`). Its memory stages are handed off along the witnessed regions
of Fawzi–Grospellier–Leverrier (arXiv:1808.03821v1, Lemma 19 (`lem:technical lemma noisy
synd`), lines 906–926), whose rate does not depend on the cluster radius. This file proves the
witness property for that direct sum.

The greedy decoder of the direct sum is not the product of the decoders of the two sectors, so
the witness property is not inherited directly. What is inherited is the stopped-syndrome bound
of FGL's Corollary 3 (`coro:error_qubits_syn`), lines 606–618 (`SmallSetFlip.IsSSFStop`): a
reduced error of the direct sum is reduced in each block, a syndrome stopped for the flips of the
direct sum is stopped in each block, and the weighted weights and the syndrome weights add over
the blocks (`SmallSetFlip.IsSSFStop.sum`). The generic `SmallSetFlip.hasWitnessedRounds_of_stop`
then gives the witness property.

## Main definitions

* `hgpSympDeg`, `hgpSympDensity`, `hgpSympWidth`: the degree, density and width parameters of
  the direct sum of the two sectors of `hgp H₁ H₂`.
* `hgpSympWitDensity`: the density constant of its witnessed rounds.

## Main statements

* `SmallSetFlip.wNorm_sumElim`: the weighted weight adds over the two blocks.
* `SmallSetFlip.IsSSFStop.sum`: the stopped-syndrome bound of the direct sum.
* `CircuitMemory.IsSSFSector.hasWitnessedRounds_sum`: witnessed rounds of the direct sum of two
  sectors with stopped-syndrome bounds.
* `CSSCode.hasWitnessedRounds_hgpSymp`: FGL's Lemma 19 for the direct sum of the two sectors of
  a quantum expander code, with the density constant `hgpSympWitDensity`.

**Scope restriction (FGL Lemma 19 for `δ < 1/16`; joint decoder):** as in
`CSSCode.hasWitnessedRounds_hgp`, each ordering of the factors carries one expansion constant
`δ` with `4 ≤ (1 - 16 δ) c`; the decoder is the greedy decoder of the direct sum, whose flips are
the flips of either sector, not two independent decoders.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι₁ ι₂ ρ₁ ρ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ρ₁] [Fintype ρ₂]

/-- **The weighted weight adds over two blocks** (FGL, arXiv:1808.03821v1, the normalized weight
of §3.2, lines 570–580, is a sum over the qubits). -/
theorem wNorm_sumElim (wt₁ : ι₁ → ℕ) (wt₂ : ι₂ → ℕ) (a : ι₁ → F2) (b : ι₂ → F2) :
    wNorm (Sum.elim wt₁ wt₂) (Sum.elim a b) = wNorm wt₁ a + wNorm wt₂ b := by
  unfold wNorm
  rw [Fintype.sum_sum_type]
  rfl

open CircuitMemory in
/-- **The stopped-syndrome bound of the direct sum of two sectors** (FGL, arXiv:1808.03821v1,
Corollary 3 (`coro:error_qubits_syn`), lines 606–618, for the `X`- and the `Z`-errors at once).
If `IsSSFStop H₁ 𝓕₁ wt₁ W₁ a₁ b₁ c₁` and `IsSSFStop H₂ 𝓕₂ wt₂ W₂ a₂ b₂ c₂`, the block-diagonal
checks `sumCheck H₁ H₂`, the flips `sumFlips 𝓕₁ 𝓕₂` of either block and the weights of both
blocks satisfy `IsSSFStop` with `W = min(W₁, W₂)`, weights between `min(a₁, a₂)` and
`max(b₁, b₂)`, and `c₀ = max(c₁, c₂)`: an error of the direct sum that is reduced and has a
stopped syndrome is reduced and has a stopped syndrome in each block. -/
theorem IsSSFStop.sum {H₁ : Matrix ρ₁ ι₁ F2} {H₂ : Matrix ρ₂ ι₂ F2} {𝓕₁ : Finset (ι₁ → F2)}
    {𝓕₂ : Finset (ι₂ → F2)} {wt₁ : ι₁ → ℕ} {wt₂ : ι₂ → ℕ} {W₁ a₁ b₁ c₁ W₂ a₂ b₂ c₂ : ℕ}
    (h₁ : IsSSFStop H₁ 𝓕₁ wt₁ W₁ a₁ b₁ c₁) (h₂ : IsSSFStop H₂ 𝓕₂ wt₂ W₂ a₂ b₂ c₂) :
    IsSSFStop (sumCheck H₁ H₂) (sumFlips 𝓕₁ 𝓕₂) (Sum.elim wt₁ wt₂) (min W₁ W₂) (min a₁ a₂)
      (max b₁ b₂) (max c₁ c₂) where
  pos := lt_min h₁.pos h₂.pos
  lo q := by
    rcases q with q | q
    · exact (min_le_left _ _).trans (h₁.lo q)
    · exact (min_le_right _ _).trans (h₂.lo q)
  hi q := by
    rcases q with q | q
    · exact (h₁.hi q).trans (le_max_left _ _)
    · exact (h₂.hi q).trans (le_max_right _ _)
  stop e D hem hred hstop := by
    obtain ⟨e₁, e₂, rfl⟩ : ∃ e₁ e₂, e = Sum.elim e₁ e₂ :=
      ⟨e ∘ Sum.inl, e ∘ Sum.inr, (Sum.elim_comp_inl_inr e).symm⟩
    obtain ⟨D₁, D₂, rfl⟩ : ∃ D₁ D₂, D = Sum.elim D₁ D₂ :=
      ⟨D ∘ Sum.inl, D ∘ Sum.inr, (Sum.elim_comp_inl_inr D).symm⟩
    rw [hammingNorm_sumElim] at hem
    have k₁ := h₁.stop e₁ D₁ (by omega)
      (fun x hx ↦ by
        have h := hred (Sum.elim x 0) (by
          rw [sumCheck_mulVec_sumElim, hx, mulVec_zero, Sum.elim_zero_zero])
        simp only [← Sum.elim_add_add, add_zero, wNorm_sumElim] at h
        omega)
      (fun F hF ↦ by
        have h := hstop (Sum.elim F 0) (mem_sumFlips.2 (Or.inl ⟨F, hF, rfl⟩))
        simp only [sumCheck_mulVec_sumElim, ← Sum.elim_add_add, mulVec_zero, add_zero,
          hammingNorm_sumElim] at h
        omega)
    have k₂ := h₂.stop e₂ D₂ (by omega)
      (fun x hx ↦ by
        have h := hred (Sum.elim 0 x) (by
          rw [sumCheck_mulVec_sumElim, hx, mulVec_zero, Sum.elim_zero_zero])
        simp only [← Sum.elim_add_add, add_zero, wNorm_sumElim] at h
        omega)
      (fun F hF ↦ by
        have h := hstop (Sum.elim 0 F) (mem_sumFlips.2 (Or.inr ⟨F, hF, rfl⟩))
        simp only [sumCheck_mulVec_sumElim, ← Sum.elim_add_add, mulVec_zero, add_zero,
          hammingNorm_sumElim] at h
        omega)
    rw [wNorm_sumElim, hammingNorm_sumElim, mul_add]
    exact add_le_add (k₁.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (k₂.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

end SmallSetFlip

namespace CircuitMemory

open SmallSetFlip

variable {Q₁ Q₂ C₁ C₂ : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype C₁] [Fintype C₂]
  [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq C₁] [DecidableEq C₂]

/-- **Witnessed rounds of the direct sum of two sectors** (FGL, arXiv:1808.03821v1, Lemma 19
(`lem:technical lemma noisy synd`), lines 906–926, with Corollary 3 for both blocks). Two
small-set-flip sectors with stopped-syndrome bounds `IsSSFStop H₁ 𝓕₁ wt₁ W₁ a₁ b₁ c₁'` and
`IsSSFStop H₂ 𝓕₂ wt₂ W₂ a₂ b₂ c₂'` give witnessed rounds of their direct sum whenever
`(a + b)(1 + M Δ) ≤ a k`, `d ≤ min(W₁, W₂) + 1` and `max(c₁', c₂') ≤ a c`, with
`a = min(a₁, a₂)`, `b = max(b₁, b₂)` and `M`, `Δ` the larger of the flip and column weights. -/
theorem IsSSFSector.hasWitnessedRounds_sum {H₁ : Matrix C₁ Q₁ F2} {H₂ : Matrix C₂ Q₂ F2}
    {𝓕₁ : Finset (Q₁ → F2)} {𝓕₂ : Finset (Q₂ → F2)} {S₁ : Submodule F2 (Q₁ → F2)}
    {S₂ : Submodule F2 (Q₂ → F2)} {G₁ : SimpleGraph Q₁} {G₂ : SimpleGraph Q₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {c₁ W₁ M₁ Δ₁ D₁ V₁ c₂ W₂ M₂ Δ₂ D₂ V₂ : ℕ}
    (h₁ : IsSSFSector H₁ 𝓕₁ S₁ G₁ c₁ W₁ M₁ Δ₁ D₁ V₁)
    (h₂ : IsSSFSector H₂ 𝓕₂ S₂ G₂ c₂ W₂ M₂ Δ₂ D₂ V₂) {wt₁ : Q₁ → ℕ} {wt₂ : Q₂ → ℕ}
    {a₁ b₁ c₁' a₂ b₂ c₂' : ℕ} (s₁ : IsSSFStop H₁ 𝓕₁ wt₁ W₁ a₁ b₁ c₁')
    (s₂ : IsSSFStop H₂ 𝓕₂ wt₂ W₂ a₂ b₂ c₂') {k d c : ℕ}
    (hk : (min a₁ a₂ + max b₁ b₂) * (1 + max M₁ M₂ * max Δ₁ Δ₂) ≤ min a₁ a₂ * k)
    (hd : d ≤ min W₁ W₂ + 1) (hc : max c₁' c₂' ≤ min a₁ a₂ * c) :
    HasWitnessedRounds (sumCheck H₁ H₂) (sumFlips 𝓕₁ 𝓕₂) (sumStab S₁ S₂) (G₁ ⊕g G₂) k d c :=
  hasWitnessedRounds_of_stop (h₁.sum h₂) (s₁.sum s₂) hk hd hc

end CircuitMemory

/-! ## The parameters of the direct sum of the two sectors of a quantum expander code -/

section Params

/-- The degree bound of the adjacency graph of both sectors of `hgp H₁ H₂`, for the expansion
parameters `(Δ₁, Δ₂)` of `(H₁, H₂)` and `(Δ₂', Δ₁')` of `(H₂, H₁)`: the larger of the degree
bounds of the two sectors (`CircuitMemory.IsSSFSector.sum`). -/
abbrev hgpSympDeg (Δ₁ Δ₂ Δ₁' Δ₂' : ℕ) : ℕ :=
  max (CSSCode.hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (CSSCode.hgpDeg Δ₁ Δ₂ Δ₁' Δ₂')

/-- The density parameter `1 + M Δ` of both sectors of `hgp H₁ H₂`. -/
abbrev hgpSympDensity (Δ₁ Δ₂ Δ₁' Δ₂' : ℕ) : ℕ :=
  1 + max (Δ₂' + Δ₁') (Δ₁ + Δ₂) * max (max Δ₂' Δ₁') (max Δ₁ Δ₂)

/-- The weight bound `V'` of both sectors of `hgp H₁ H₂`. -/
abbrev hgpSympWidth (Δ₁ Δ₂ Δ₁' Δ₂' : ℕ) : ℕ :=
  max (max (max Δ₂' Δ₁') (Δ₂ + Δ₁)) (max (max Δ₁ Δ₂) (Δ₁' + Δ₂'))

/-- The density constant `(1 + b) (1 + M Δ)` of the witnessed rounds of both sectors of
`hgp H₁ H₂`, with `b` the largest weight of a qubit (FGL, arXiv:1808.03821v1, Proposition 15
with Lemma 14, lines 822–845, for the direct sum). -/
abbrev hgpSympWitDensity (Δ₁ Δ₂ Δ₁' Δ₂' : ℕ) : ℕ :=
  (1 + max (max Δ₂' Δ₁') (max Δ₁ Δ₂)) * hgpSympDensity Δ₁ Δ₂ Δ₁' Δ₂'

/-- The degree bound of both sectors is at least one. -/
theorem one_le_hgpSympDeg {Δ₁ Δ₂ Δ₁' Δ₂' : ℕ} (hΔ : 1 ≤ Δ₁) (hΔ' : 1 ≤ Δ₁') :
    1 ≤ hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂' :=
  le_max_of_le_right (CSSCode.one_le_hgpDeg hΔ hΔ')

/-- The density of both sectors is at least one. -/
theorem one_le_hgpSympWitDensity (Δ₁ Δ₂ Δ₁' Δ₂' : ℕ) : 1 ≤ hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂' :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by unfold hgpSympDensity; omega))

/-- The density of the witnessed rounds is at least the density `1 + M Δ` of the readout. -/
theorem hgpSympDensity_le_hgpSympWitDensity (Δ₁ Δ₂ Δ₁' Δ₂' : ℕ) :
    hgpSympDensity Δ₁ Δ₂ Δ₁' Δ₂' ≤ hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂' :=
  Nat.le_mul_of_pos_left _ (by omega)

end Params

namespace CSSCode

open CircuitMemory SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

open Classical in
/-- **FGL's Lemma 19 for both sectors of a quantum expander code at once** (FGL,
arXiv:1808.03821v1, Lemma 19 (`lem:technical lemma noisy synd`), lines 906–926, for the `X`- and
the `Z`-errors, with `δ < 1/16` as in their Corollary 3). Under
`IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ` and `IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ' δ'` with
`0 ≤ δ, δ'`, a witness constant `c` with `4 ≤ (1 - 16 δ) c` and `4 ≤ (1 - 16 δ') c`, and a
radius `d ≤ min(m₁, m₂) + 1`, `d ≤ min(m₂', m₁') + 1`, one round of small-set-flip on the direct
sum of the two sectors (the `Z`-checks on the `X` part, the `X`-checks on the `Z` part) has
witnessed residuals with the density constant `hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂'`. -/
theorem hasWitnessedRounds_hgpSymp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ δ' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hX : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ' δ')
    (hδ0 : 0 ≤ δ) (hδ0' : 0 ≤ δ') {c d : ℕ} (hc : 4 ≤ (1 - 16 * δ) * c)
    (hc' : 4 ≤ (1 - 16 * δ') * c) (hdZ : d ≤ min m₁ m₂ + 1) (hdX : d ≤ min m₂' m₁' + 1) :
    HasWitnessedRounds (sumCheck (hgpHZ H₁ H₂) (hgpHX H₁ H₂))
      (sumFlips (hgpFlipsX H₁ H₂) (hgpFlips H₁ H₂))
      (sumStab (CSSCode.hgp H₁ H₂).C_X (CSSCode.hgp H₁ H₂).C_Z)
      (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂) ⊕g checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
      (hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂') d c := by
  have hc₁ : H₁.ColWeightLe Δ₁ := fun j ↦ (hZ.col_weight₁ j).le
  have hr₂ : H₂.RowWeightLe Δ₂ := fun i ↦ (hZ.row_weight₂ i).le
  have hr₁ : H₁.RowWeightLe Δ₁' := fun i ↦ (hX.row_weight₂ i).le
  have hc₂ : H₂.ColWeightLe Δ₂' := fun j ↦ (hX.col_weight₁ j).le
  have hpos : 0 < min (min Δ₂' Δ₁') (min Δ₁ Δ₂) :=
    lt_min (lt_min hX.pos₁ hX.pos₂) (lt_min hZ.pos₁ hZ.pos₂)
  refine (isSSFSector_hgpX hX hc₁ hr₂ hZ.pos₂).hasWitnessedRounds_sum
    (isSSFSector_hgpZ hZ hr₁ hc₂ hX.pos₂) (isSSFStopX_hgp hX hδ0' hc')
    (isSSFStop_hgp hZ hδ0 hc) ?_ (by omega)
    (by rw [max_self]; exact Nat.le_mul_of_pos_left c hpos)
  set a := min (min Δ₂' Δ₁') (min Δ₁ Δ₂)
  set b := max (max Δ₂' Δ₁') (max Δ₁ Δ₂)
  have h1 : a + b ≤ a * (1 + b) := by
    have := Nat.le_mul_of_pos_left b hpos
    rw [mul_add, mul_one]
    omega
  calc (a + b) * hgpSympDensity Δ₁ Δ₂ Δ₁' Δ₂' ≤ a * (1 + b) * hgpSympDensity Δ₁ Δ₂ Δ₁' Δ₂' :=
        Nat.mul_le_mul_right _ h1
    _ = a * hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂' := by
        simp only [hgpSympWitDensity]
        ring

end CSSCode
