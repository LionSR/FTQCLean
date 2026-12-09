/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCircuitBoth

/-!
# Memory of both sectors of a quantum expander code from one extraction circuit

`CSSCode.hgp_memory_stages_both` (`FT/ConstantOverheadMemoryHandoff.lean`) combines the two
sectors of a quantum expander code `hgp H₁ H₂` by a union bound, with the spacetime bits of the
two sectors as hypotheses; `CSSCode.hgp_memory_stages_circuit` derives the bits of the `Z`-error
sector alone from circuit noise on a bit-flip extraction circuit of the `X`-checks. This file
derives the bits of **both** sectors from one interleaved extraction circuit of the `X`- and the
`Z`-checks (`ConstantOverheadCircuitBoth`), with Pauli faults chosen by an adversary at the
locations of a fault path with one local stochastic law (Gottesman `arXiv:1310.2984v3`, Main
Theorem, `References/arXiv/1310.2984/src/main.tex` line 150; FGL `arXiv:1808.03821`,
`References/arXiv/1808.03821/src/main.tex` line 380 and the error correction cycle of
Section 2.5, lines 463–465).

## Main definitions

* `CSSCode.hgpBothSectorThreshold`: the circuit threshold of one sector, `ρ ^ m / K`, with `ρ`
  the bit rate `memBitRate` of the sector, `m = (r' + 1) (c + 1)` the spread and
  `K = bothK r c' L` the touch count of `ConstantOverheadCircuitBoth`.
* `CSSCode.hgpBothThreshold`: the smaller of the thresholds of the two sectors.

## Main statements

* `CSSCode.hgpBothThreshold_pos`: the threshold is positive.
* `CSSCode.hgp_memory_stages_circuit_both`: below `hgpBothThreshold`, after `N` stages of `T`
  interleaved rounds from a fresh block, the probability that the `Z`-residual or the
  `X`-residual fails to be supported (up to stabilizers) in its last region is at most the sum
  over the sectors of `N T n / (e D) · (1/2)^d / (1 - 1/2)`, and both last regions are local
  stochastic at the residual rates `memResRate`, all on the one sample space of the fault path
  and the adversary's Pauli faults.

**Scope restriction (FGL single-shot, constants and radius; locations and readout):** the
small-set-flip analysis is that of `CircuitMemory.IsSSFSector.memory_stages` (see
`FT/ConstantOverheadMemoryHandoff.lean`); the circuit model is that of
`FT/ConstantOverheadCircuitBoth.lean` (see its module docstring). The block starts perfect: no
initial residual and empty initial regions.
-/

open Finset Matrix

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ConstantOverheadCircuitBoth

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **The circuit threshold of the `Z`-error sector of the interleaved extraction** of
`hgp H₁ H₂` (expansion parameters `Δ₁ Δ₂` of `H₁ H₂` and `Δ₁' Δ₂'` of the exchanged factors,
cluster radius `d`, schedule depth `L`): `ρ ^ ((Δ₂ + Δ₁ + 1) (max(Δ₁, Δ₂) + 1)) / K` with `ρ` the
bit rate `memBitRate` of the sector and `K = bothK (Δ₁' + Δ₂') (max(Δ₂', Δ₁')) L`. The threshold of
the `X`-error sector is `hgpBothSectorThreshold Δ₂' Δ₁' Δ₂ Δ₁ d L`. -/
noncomputable def hgpBothSectorThreshold (Δ₁ Δ₂ Δ₁' Δ₂' d L : ℕ) : ℝ :=
  memBitRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂' : ℕ)) ^ d⌉₊
      (max (max Δ₁ Δ₂) (Δ₁' + Δ₂')) ^ ((Δ₂ + Δ₁ + 1) * (max Δ₁ Δ₂ + 1)) /
    bothK (Δ₁' + Δ₂') (max Δ₂' Δ₁') L

/-- **The circuit threshold of the interleaved extraction of both sectors**: the smaller of the
thresholds of the two sectors. -/
noncomputable def hgpBothThreshold (Δ₁ Δ₂ Δ₁' Δ₂' d L : ℕ) : ℝ :=
  min (hgpBothSectorThreshold Δ₁ Δ₂ Δ₁' Δ₂' d L) (hgpBothSectorThreshold Δ₂' Δ₁' Δ₂ Δ₁ d L)

theorem hgpBothSectorThreshold_pos {Δ₁ Δ₂ Δ₁' Δ₂' : ℕ} (hΔ : 1 ≤ Δ₁) (hΔ' : 1 ≤ Δ₁') (d L : ℕ) :
    0 < hgpBothSectorThreshold Δ₁ Δ₂ Δ₁' Δ₂' d L := by
  have h := memResRate_pos (one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := Δ₂') hΔ hΔ')
    (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
  unfold hgpBothSectorThreshold memBitRate memS' memS bothK
  positivity

/-- The threshold of the interleaved extraction is positive. -/
theorem hgpBothThreshold_pos {Δ₁ Δ₂ Δ₁' Δ₂' : ℕ} (hΔ₁ : 1 ≤ Δ₁) (hΔ₂ : 1 ≤ Δ₂) (hΔ₁' : 1 ≤ Δ₁')
    (hΔ₂' : 1 ≤ Δ₂') (d L : ℕ) : 0 < hgpBothThreshold Δ₁ Δ₂ Δ₁' Δ₂' d L :=
  lt_min (hgpBothSectorThreshold_pos hΔ₁ hΔ₁' d L) (hgpBothSectorThreshold_pos hΔ₂' hΔ₂ d L)

open Classical in
/-- **`N` memory stages of both sectors of a quantum expander code from one interleaved
extraction circuit** (Gottesman `1310.2984v3`, Main Theorem 1, line 150, with condition (iv) and
Section 7, and line 432 for the extraction with one ancilla per check; FGL `1808.03821`, §4,
Theorem 2 and the proof of Theorem 1, line 380 for Pauli errors as pairs `(E_X, E_Z)`; LTZ
`1504.00822`, Theorem 1 for both error types). Under the expansion hypotheses for both orderings
of the factors, `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂` and
`IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ₂' δ₁'`, and `1 ≤ d ≤ min(m₁, m₂) + 1`,
`d ≤ min(m₂', m₁') + 1`: run `N` stages of `T` rounds each of the interleaved extraction of the
`X`-checks (schedule `τX`) and the `Z`-checks (schedule `τZ`) of depth `L`, every round followed
by small-set-flip in both sectors, every stage starting from the residuals of the previous one
and the first from a fresh block. Let the fault path `ω` of all locations be local stochastic of
rate `0 ≤ p ≤ hgpBothThreshold`, and let an adversary choose the Pauli faults `x` with a kernel
`κ ω`. Then, on the one sample space of the pairs `(ω, x)`,

* the probability that the `Z`-residual or the `X`-residual fails to be equivalent modulo the
  stabilizers to a vector supported in its last region is at most
  `N T n / (e D_Z) · (1/2)^d / (1 - 1/2) + N T n / (e D_X) · (1/2)^d / (1 - 1/2)`, with
  `D_Z = hgpDeg Δ₁ Δ₂ Δ₁' Δ₂'` and `D_X = hgpDeg Δ₂' Δ₁' Δ₂ Δ₁`; and
* both last regions are local stochastic, of the rates `memResRate` of their sectors, which
  depend neither on `N`, `T` nor `p`.

The bits of the two sectors are derived from the one law, not hypothesised; no independence
between the sectors or the stages is assumed.

**Scope restriction (FGL single-shot, constants and radius; locations and readout):** see the
module docstring. -/
theorem hgp_memory_stages_circuit_both {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂)
    (hX : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ₂' δ₁') {d : ℕ} (hd1 : 1 ≤ d)
    (hdZ : d ≤ min m₁ m₂ + 1) (hdX : d ≤ min m₂' m₁' + 1) {L T N : ℕ}
    (τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {w : Finset (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) →
      ((Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) → F2 × F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ hgpBothThreshold Δ₁ Δ₂ Δ₁' Δ₂' d L) :
    ∑ a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N with
        (¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z
          (memStageResidual (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
            (fun k ↦ stageBitsAt (zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) 0 N)
          (memStageRegion ∅ (hgpHX H₁ H₂) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d
            (fun k ↦ stageBitsAt (zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) N) ∨
        ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_X
          (memStageResidual (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂)
            (fun k ↦ stageBitsAt (xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) 0 N)
          (memStageRegion ∅ (hgpHZ H₁ H₂) (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) d
            (fun k ↦ stageBitsAt (xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) N)),
        w a.1 * κ a.1 a.2 ≤
      N * (T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
          (Real.exp 1 * (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂' : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2))) +
        N * (T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
          (Real.exp 1 * (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2))) ∧
    IsLocalStochasticSet
      (fun a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N ↦ w a.1 * κ a.1 a.2)
      (fun a ↦ memStageRegion ∅ (hgpHX H₁ H₂) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d
        (fun k ↦ stageBitsAt (zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) N)
      (memResRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) ∧
    IsLocalStochasticSet
      (fun a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N ↦ w a.1 * κ a.1 a.2)
      (fun a ↦ memStageRegion ∅ (hgpHZ H₁ H₂) (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) d
        (fun k ↦ stageBitsAt (xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) N)
      (memResRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')) := by
  have hr₁ : H₁.RowWeightLe Δ₁' := fun i ↦ (hX.row_weight₂ i).le
  have hc₂ : H₂.ColWeightLe Δ₂' := fun j ↦ (hX.col_weight₁ j).le
  have hc₁ : H₁.ColWeightLe Δ₁ := fun j ↦ (hZ.col_weight₁ j).le
  have hr₂ : H₂.RowWeightLe Δ₂ := fun i ↦ (hZ.row_weight₂ i).le
  have hDZ := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := Δ₂') hZ.pos₁ hX.pos₂
  have hDX := one_le_hgpDeg (Δ₂ := Δ₁') (w₂ := Δ₁) hX.pos₁ hZ.pos₂
  obtain ⟨-, -, -, -, -, -, hρZ0, hρZ1, -⟩ := memRates_spec (k := 1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
    hDZ (one_le_clusterBound hDZ hd1) (V' := max (max Δ₁ Δ₂) (Δ₁' + Δ₂'))
    (le_max_of_le_right (by have := hX.pos₂; omega))
  obtain ⟨-, -, -, -, -, -, hρX0, hρX1, -⟩ := memRates_spec (k := 1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')
    hDX (one_le_clusterBound hDX hd1) (V' := max (max Δ₂' Δ₁') (Δ₂ + Δ₁))
    (le_max_of_le_right (by have := hZ.pos₂; omega))
  have hKZ := (le_div_iff₀ (by unfold bothK; positivity)).1 (hp.trans (min_le_left _ _))
  have hKX := (le_div_iff₀ (by unfold bothK; positivity)).1 (hp.trans (min_le_right _ _))
  rw [mul_comm] at hKZ hKX
  have hW0 : ∀ a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N,
      0 ≤ w a.1 * κ a.1 a.2 := fun a ↦ mul_nonneg (hw.nonneg _) (hκ0 _ _)
  have hW1 : ∑ a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N,
      w a.1 * κ a.1 a.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, hκ1, mul_one]
    exact hw.sum_eq_one
  have hboth := fun k ↦ isLocalStochasticSet_both (rowWeightLe_hgpHX hr₁ hc₂)
    (colWeightLe_hgpHX hc₁ hr₂) (rowWeightLe_hgpHZ hc₁ hr₂) (colWeightLe_hgpHZ hr₁ hc₂) τX τZ hw
    hκ0 hκ1 hp0 hρZ0 hρZ1 hρX0 hρX1 hKZ hKX k
  obtain ⟨hZ1, hZ2⟩ := (isSSFSector_hgpZ hZ hr₁ hc₂ hX.pos₂).memory_stages hd1 hdZ hW0 hW1
    (fun a k ↦ stageBitsAt (zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k)
    (fun k ↦ (hboth k).1) hρZ0 le_rfl (fun _ ↦ 0) (fun _ ↦ ∅)
    (isLocalStochasticSet_empty hW1 (memResRate_pos hDZ _).le) N
  obtain ⟨hX1, hX2⟩ := (isSSFSector_hgpX hX hc₁ hr₂ hZ.pos₂).memory_stages hd1 hdX hW0 hW1
    (fun a k ↦ stageBitsAt (xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k)
    (fun k ↦ (hboth k).2) hρX0 le_rfl (fun _ ↦ 0) (fun _ ↦ ∅)
    (isLocalStochasticSet_empty hW1 (memResRate_pos hDX _).le) N
  refine ⟨sum_filter_or_le hW0 (hZ1.trans (le_of_eq ?_)) (hX1.trans (le_of_eq ?_)), hZ2, hX2⟩
  · simp [isSupportedMod_zero_empty]
  · simp [isSupportedMod_zero_empty]

end CSSCode
