/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCircuitBoth
import FTQCLean.FT.ConstantOverheadMemoryFamily
import FTQCLean.FT.Decoding.SSFWitnessDual

/-!
# Memory of both sectors of a quantum expander code over many stages, with witnessed regions

This file keeps both sectors of a quantum expander code `hgp H₁ H₂` in memory for `N` stages of
`T` rounds of one interleaved extraction circuit (`FT/ConstantOverheadCircuitBoth.lean`), below a
threshold that does not depend on the cluster radius `d`. The cluster neighbourhoods of
`CircuitMemory.IsSSFSector.memory_stages`, whose size bound `⌈d² (e D)^d⌉` makes the admissible
rate depend on `d` (BE-17 in `docs/paper-gaps/breuckmann_eberhardt_errata.tex`), are replaced by
the witnessed regions of Fawzi–Grospellier–Leverrier
(arXiv:1808.03821v1, Lemma 19 (`lem:technical lemma noisy synd`), lines 906–926, and the proof
of Theorem 6 (`thm:correction`), lines 950–987), proved for both sectors
(`CSSCode.hasWitnessedRounds_hgp`, `CSSCode.hasWitnessedRoundsX_hgp`).

Stages are handed off as in the proof of FGL's Theorem 1: the region left by a stage has the rate
`memResRate D k` that `SmallSetFlip.residual_rounds_witnessed` requires of the initial region of
the next stage, so `N` stages of `T` rounds cost `N T` times the failure bound of one round
(`SmallSetFlip.residual_stages_witnessed`). The two sectors are combined by a union bound.

## Main definitions

* `SmallSetFlip.witStageRegion`: the witnessed region left by `N` stages.
* `CircuitMemory.memWitStageRegion`: the same for the spacetime bits of `N` memory stages.
* `CSSCode.hgpBothWitThreshold`: the circuit threshold of the interleaved extraction of both
  sectors with witnessed regions; it does not depend on `d`.
* `CSSCode.HgpBothFailsWit`: the failure event of `N` stages, in either sector.

## Main statements

* `SmallSetFlip.residual_stages_witnessed`: `N` stages of `T` rounds with witnessed rounds.
* `CircuitMemory.IsSSFSector.memory_stages_witnessed`: the same for a small-set-flip sector under
  a local stochastic bit law of rate at most `witBitRate`.
* `CSSCode.hgp_memory_stages_circuit_both_witnessed`: below `hgpBothWitThreshold`, `N` stages of
  `T` interleaved rounds from a fresh block fail in either sector with probability at most the
  sum over the sectors of `N T n / (e D) · (1/2)^d / (1 - 1/2)`, for every
  `1 ≤ d ≤ min(m₁, m₂, m₁', m₂') + 1`, and both last regions are local stochastic at the rates
  `memResRate`.
* `CSSCode.hgp_family_memory_stages_both_le`, `CSSCode.hgp_family_memory_stages_both_le_of_sqrt`:
  for a family of quantum expander codes, one threshold and, for every `ε > 0`, an index `k₀`
  beyond which every member fails with probability at most `ε`.

**Scope restriction (FGL Lemma 19 for `δ < 1/16`; locations and readout; family given):** the
expansion hypotheses carry one constant `δ` per ordering of the factors with
`4 ≤ (1 - 16 δ) c`, as in `CSSCode.hasWitnessedRounds_hgp`; the circuit model is that of
`FT/ConstantOverheadCircuitBoth.lean` (see its module docstring); the block starts perfect; the
family statements assume the expansion of the family rather than construct it.
-/

open Finset Matrix Filter

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- The witnessed region left by `N` stages of `T` rounds each (FGL, arXiv:1808.03821v1, proof of
Theorem 1: the residual of one stage is the initial error of the next): `P₀` before the first
stage, and after stage `j` the region `witRegion` left by its last round, started from the
residual and the region of stage `j - 1`. -/
noncomputable def witStageRegion (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) (c : ℕ) (E : ℕ → ℕ → ι → F2)
    (u : ℕ → ℕ → ρ → F2) (R₀ : ι → F2) (P₀ : Finset ι) (T : ℕ) : ℕ → Finset ι
  | 0 => P₀
  | j + 1 => witRegion H 𝓕 S G c (E j) (u j) (stageResidual H 𝓕 E u R₀ T j)
      (witStageRegion H 𝓕 S G c E u R₀ P₀ T j) T

open Classical in
/-- **`N` stages of single-shot rounds with witnessed residuals** (FGL, arXiv:1808.03821v1,
Theorem 6 (`thm:correction`), lines 562–565, iterated over the stages in the proof of Theorem 1;
Gottesman `1310.2984v3`, Main Theorem 1, condition (iv)). Under the hypotheses of
`residual_rounds_witnessed` for every stage `j` (data faults `F j r`, syndrome errors `u j r`),
and an initial residual supported modulo `S` (outside an event) in a region `P₀` of rate
`e 2^b σ`: after `N` stages of `T` rounds, the residual fails to be supported modulo `S` in the
last region with probability at most the initial failure probability plus `N T` times
`n / (e D) (2 e D q)^d / (1 - 2 e D q)`, and the last region is local stochastic of rate
`e 2^b σ`. The region rate is the same after every stage, which is the hand-off. -/
theorem residual_stages_witnessed (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj] {k d c b D : ℕ}
    (hwit : HasWitnessedRounds H 𝓕 S G k d c) (hS : ∀ x ∈ S, H *ᵥ x = 0)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ b) (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℕ → ℕ → ι → F2) (u : Ω → ℕ → ℕ → ρ → F2) (F : Ω → ℕ → ℕ → Finset ι)
    (hE : ∀ ω j r q, E ω j r q ≠ 0 → q ∈ F ω j r) (R₀ : Ω → ι → F2) (P₀ : Ω → Finset ι)
    {pd pq ps σ q : ℝ} (hpd : 0 ≤ pd) (hpq0 : 0 ≤ pq) (hps0 : 0 ≤ ps) (hσ0 : 0 ≤ σ)
    (hF : ∀ j r, IsLocalStochasticSet w (fun ω ↦ F ω j r) pd)
    (hQ : ∀ j r, IsLocalStochasticSet w (fun ω ↦ syndQubits H (u ω j r)) pq)
    (hY : ∀ j r, IsLocalStochasticSet w (fun ω ↦ errChecks (u ω j r)) ps) (hps : ps ≤ σ ^ c)
    (hσ : 2 * Real.exp 1 * D * (2 ^ b * σ) ≤ 1) (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt (Real.exp 1 * (2 ^ b * σ)) + Real.sqrt pd) + Real.sqrt pq ≤
      q ^ k)
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (hP₀ : IsLocalStochasticSet w P₀ (Real.exp 1 * (2 ^ b * σ))) (T N : ℕ) :
    ∑ ω with ¬ IsSupportedMod S (stageResidual H 𝓕 (E ω) (u ω) (R₀ ω) T N)
        (witStageRegion H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) T N), w ω ≤
      ∑ ω with ¬ IsSupportedMod S (R₀ ω) (P₀ ω), w ω +
        N * (T * ((Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) *
          (2 * Real.exp 1 * (D : ℝ) * q) ^ d / (1 - 2 * Real.exp 1 * (D : ℝ) * q))) ∧
    IsLocalStochasticSet w (fun ω ↦ witStageRegion H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) T N)
      (Real.exp 1 * (2 ^ b * σ)) := by
  induction N with
  | zero =>
    refine ⟨?_, hP₀⟩
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact le_rfl
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h := residual_rounds_witnessed H 𝓕 S G hwit hS hcol hk hd1 hD hD1 hw0 hw1
      (fun ω ↦ E ω N) (fun ω ↦ u ω N) (fun ω ↦ F ω N) (fun ω ↦ hE ω N)
      (fun ω ↦ stageResidual H 𝓕 (E ω) (u ω) (R₀ ω) T N)
      (fun ω ↦ witStageRegion H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) T N) hpd hpq0 hps0 hσ0
      (hF N) (hQ N) (hY N) hps hσ hq0 hpq hr ih2 T
    refine ⟨h.1.trans ((add_le_add ih1 le_rfl).trans (le_of_eq ?_)), h.2⟩
    push_cast
    ring

end SmallSetFlip

namespace CircuitMemory

open ConstantOverheadCircuit SmallSetFlip

section WitStages

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

/-- The witnessed region left by `N` memory stages with spacetime bit patterns `Φ k` of `T`
rounds each, started from the residual `R₀` and the region `P₀` (FGL, arXiv:1808.03821v1, proof
of Theorem 1). Unlike `memStageRegion`, it involves no cluster radius. -/
noncomputable def memWitStageRegion (P₀ : Finset Q) (H : Matrix C Q F2) (𝓕 : Finset (Q → F2))
    (S : Submodule F2 (Q → F2)) (G : SimpleGraph Q) (c : ℕ) (Φ : ℕ → Finset (Bit Q C T))
    (R₀ : Q → F2) (N : ℕ) : Finset Q :=
  witStageRegion H 𝓕 S G c (fun k ↦ memData (Φ k)) (fun k ↦ memSynd (Φ k)) R₀ P₀ T N

open Classical in
/-- **`N` memory stages of a sector with witnessed rounds** (FGL, arXiv:1808.03821v1, Theorem 6
(`thm:correction`), lines 562–565, and the proof of Theorem 1; Gottesman `1310.2984v3`, Main
Theorem 1, condition (iv) and Section 7). Let a sector satisfy `IsSSFSector` and have witnessed
rounds `HasWitnessedRounds H 𝓕 S G k d c` (FGL, Lemma 19) with `1 ≤ k`, `1 ≤ d`. If the spacetime
bits `Φ ω j` of every stage `j` have local stochastic laws of rate `0 ≤ r ≤ witBitRate` (no
independence between the stages assumed) and the initial residual is supported (up to `S`) in a
region `P₀` of rate `memResRate D k`, then after `N` stages the residual fails to be supported in
the last witnessed region with probability at most the initial failure probability plus
`N T n / (e D) · (1/2)^d / (1 - 1/2)`, and that region is local stochastic of rate
`memResRate D k`. Neither the admissible rate nor the region rate involves `d`. -/
theorem IsSSFSector.memory_stages_witnessed {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)}
    {S : Submodule F2 (Q → F2)} {G : SimpleGraph Q} [DecidableRel G.Adj] {c' W M Δ D V' : ℕ}
    (hH : IsSSFSector H 𝓕 S G c' W M Δ D V') {k d c : ℕ}
    (hwit : HasWitnessedRounds H 𝓕 S G k d c) (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Φ : Ω → ℕ → Finset (Bit Q C T)) {r : ℝ}
    (hΦ : ∀ j, IsLocalStochasticSet w (fun ω ↦ Φ ω j) r) (hr0 : 0 ≤ r)
    (hr : r ≤ witBitRate D k Δ c V') (R₀ : Ω → Q → F2) (P₀ : Ω → Finset Q)
    (hP₀ : IsLocalStochasticSet w P₀ (memResRate D k)) (N : ℕ) :
    ∑ ω with ¬ IsSupportedMod S (memStageResidual H 𝓕 (Φ ω) (R₀ ω) N)
        (memWitStageRegion (P₀ ω) H 𝓕 S G c (Φ ω) (R₀ ω) N), w ω ≤
      ∑ ω with ¬ IsSupportedMod S (R₀ ω) (P₀ ω), w ω +
        N * (T * ((Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2))) ∧
    IsLocalStochasticSet w (fun ω ↦ memWitStageRegion (P₀ ω) H 𝓕 S G c (Φ ω) (R₀ ω) N)
      (memResRate D k) := by
  obtain ⟨hrq, hq0, hσ0, hσe, hσ, -, -, hprσ, hs'0, hs'1, hprs', hpq⟩ :=
    witRates_spec (b := Δ) (c := c) (V' := V') hH.one_le_deg hk
  have hW := fun j ↦ (hΦ j).isLocalStochastic hw0 hw1
  have hF : ∀ j t, IsLocalStochasticSet w (fun ω ↦ dataSet (Φ ω j) t) r := fun j t ↦
    isLocalStochasticSet_comp (X := fun B ↦ dataSet B t) (fun ω ↦ Φ ω j)
      (isLocalStochasticSet_dataSet (hW j) hr0 t)
  have hQ : ∀ j t, IsLocalStochasticSet w (fun ω ↦ syndQubits H (memSynd (Φ ω j) t))
      (2 ^ V' * (memResRate D k / 2 ^ V')) := fun j t ↦
    isLocalStochasticSet_comp (X := fun B ↦ syndQubits H (memSynd B t)) (fun ω ↦ Φ ω j)
      (isLocalStochasticSet_syndQubits H hH.one_le_V' hH.colV' hH.rowV' (hW j) hr0 hs'0 hs'1
        (hr.trans hprs') t)
  have hY : ∀ j t, IsLocalStochasticSet w (fun ω ↦ errChecks (memSynd (Φ ω j) t)) r := by
    intro j t
    have h : (fun ω ↦ errChecks (memSynd (Φ ω j) t)) = fun ω ↦ syndSet (Φ ω j) t :=
      funext fun ω ↦ errChecks_memSynd (Φ ω j) t
    rw [h]
    exact isLocalStochasticSet_comp (X := fun B ↦ syndSet B t) (fun ω ↦ Φ ω j)
      (isLocalStochasticSet_syndSet (hW j) hr0 t)
  have hpq' : Real.sqrt (Real.sqrt (Real.exp 1 * (2 ^ Δ * witSigma D k Δ)) + Real.sqrt r) +
      Real.sqrt (2 ^ V' * (memResRate D k / 2 ^ V')) ≤ memQ D ^ k :=
    le_trans (by gcongr) hpq
  have h := residual_stages_witnessed H 𝓕 S G hwit hH.stab hH.col hk hd1 hH.deg hH.one_le_deg
    hw0 hw1 (fun ω j ↦ memData (Φ ω j)) (fun ω j ↦ memSynd (Φ ω j))
    (fun ω j ↦ dataSet (Φ ω j)) (fun _ _ _ _ h ↦ mem_dataSet_of_memData_ne_zero h) R₀ P₀ hr0
    (by positivity) hr0 hσ0 hF hQ hY (hr.trans hprσ) hσ hq0 hpq' hrq
    (by rw [hσe]; exact hP₀) T N
  rw [hσe, two_mul_memQ hH.one_le_deg] at h
  exact h

end WitStages

end CircuitMemory

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ConstantOverheadCircuitBoth

section Stages

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **The circuit threshold of the `Z`-error sector of the interleaved extraction with witnessed
regions** of `hgp H₁ H₂` (expansion parameters `Δ₁ Δ₂` of `H₁ H₂` and `Δ₁' Δ₂'` of the exchanged
factors, witness constant `c`, schedule depth `L`): `ρ ^ ((Δ₂ + Δ₁ + 1) (max(Δ₁, Δ₂) + 1)) / K`
with `ρ = witBitRate` of the sector and `K = bothK (Δ₁' + Δ₂') (max(Δ₂', Δ₁')) L`, the touch
count of `ConstantOverheadCircuitBoth`. The threshold of the `X`-error sector is
`hgpBothWitSectorThreshold Δ₂' Δ₁' Δ₂ Δ₁ c L`. -/
noncomputable def hgpBothWitSectorThreshold (Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ) : ℝ :=
  witBitRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (hgpWitDensity Δ₁ Δ₂) (max Δ₁ Δ₂) c
      (max (max Δ₁ Δ₂) (Δ₁' + Δ₂')) ^ ((Δ₂ + Δ₁ + 1) * (max Δ₁ Δ₂ + 1)) /
    bothK (Δ₁' + Δ₂') (max Δ₂' Δ₁') L

/-- **The circuit threshold of the interleaved extraction of both sectors with witnessed
regions**: the smaller of the thresholds of the two sectors. It depends on the degrees, the
witness constant `c` and the depth `L`, and on no cluster radius. -/
noncomputable def hgpBothWitThreshold (Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ) : ℝ :=
  min (hgpBothWitSectorThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L) (hgpBothWitSectorThreshold Δ₂' Δ₁' Δ₂ Δ₁ c L)

/-- The threshold of one sector is positive. -/
theorem hgpBothWitSectorThreshold_pos {Δ₁ Δ₂ Δ₁' Δ₂' : ℕ} (hΔ : 1 ≤ Δ₁) (hΔ' : 1 ≤ Δ₁')
    (c L : ℕ) : 0 < hgpBothWitSectorThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L := by
  have h := witBitRate_pos (one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := Δ₂') hΔ hΔ')
    (hgpWitDensity Δ₁ Δ₂) (max Δ₁ Δ₂) c (max (max Δ₁ Δ₂) (Δ₁' + Δ₂'))
  unfold hgpBothWitSectorThreshold bothK
  positivity

/-- The threshold of the interleaved extraction with witnessed regions is positive. -/
theorem hgpBothWitThreshold_pos {Δ₁ Δ₂ Δ₁' Δ₂' : ℕ} (hΔ₁ : 1 ≤ Δ₁) (hΔ₂ : 1 ≤ Δ₂)
    (hΔ₁' : 1 ≤ Δ₁') (hΔ₂' : 1 ≤ Δ₂') (c L : ℕ) : 0 < hgpBothWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L :=
  lt_min (hgpBothWitSectorThreshold_pos hΔ₁ hΔ₁' c L)
    (hgpBothWitSectorThreshold_pos hΔ₂' hΔ₂ c L)

/-- **The failure event of `N` stages of both sectors with witnessed regions**: on the sample
`a` (fault path and Pauli faults) of `N` stages of `T` interleaved rounds from a fresh block, the
`Z`-residual is not equivalent modulo the `Z`-stabilizers to a vector supported in the witnessed
region left by the last stage of the `Z`-error sector, or the same fails for the `X`-residual.
The event involves no cluster radius. -/
def HgpBothFailsWit (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) {L T N : ℕ}
    (τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L) (c : ℕ)
    (a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N) : Prop :=
  ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z
      (memStageResidual (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
        (fun k ↦ stageBitsAt (zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) 0 N)
      (memWitStageRegion ∅ (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) c
        (fun k ↦ stageBitsAt (zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) 0 N) ∨
    ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_X
      (memStageResidual (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂)
        (fun k ↦ stageBitsAt (xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) 0 N)
      (memWitStageRegion ∅ (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (CSSCode.hgp H₁ H₂).C_X
        (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) c
        (fun k ↦ stageBitsAt (xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) 0 N)

open Classical in
/-- **`N` memory stages of both sectors of a quantum expander code from one interleaved
extraction circuit, with a threshold independent of the radius** (Gottesman `1310.2984v3`, Main
Theorem 1, line 150, with condition (iv) and Section 7; FGL, arXiv:1808.03821v1, Theorem 6
(`thm:correction`), lines 562–565, with Lemma 19, lines 906–926, for both error types, and the
proof of Theorem 1; LTZ `1504.00822`, Theorem 1). Under the expansion hypotheses for both
orderings of the factors, `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ` and
`IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ' δ'` with `0 ≤ δ, δ'`, a witness constant `c` with
`4 ≤ (1 - 16 δ) c` and `4 ≤ (1 - 16 δ') c`, and `1 ≤ d ≤ min(m₁, m₂) + 1`,
`d ≤ min(m₂', m₁') + 1`: run `N` stages of `T` rounds each of the interleaved extraction of the
`X`-checks (schedule `τX`) and the `Z`-checks (schedule `τZ`) of depth `L`, every round followed
by small-set-flip in both sectors, every stage starting from the residuals of the previous one
and the first from a fresh block. Let the fault path `ω` be local stochastic of rate
`0 ≤ p ≤ hgpBothWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L` and let an adversary choose the Pauli faults `x`
with a kernel `κ ω`. Then, on the one sample space of the pairs `(ω, x)`,

* the probability that the `Z`-residual or the `X`-residual fails to be equivalent modulo the
  stabilizers to a vector supported in its last witnessed region is at most
  `N T n / (e D_Z) · (1/2)^d / (1 - 1/2) + N T n / (e D_X) · (1/2)^d / (1 - 1/2)`; and
* both last regions are local stochastic, of the rates `memResRate` of their sectors.

The threshold and the failure event depend on no radius; `d` enters only the bound.

**Scope restriction (FGL Lemma 19 for `δ < 1/16`; locations and readout):** see the module
docstring. -/
theorem hgp_memory_stages_circuit_both_witnessed {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ δ' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hX : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ' δ')
    (hδ0 : 0 ≤ δ) (hδ0' : 0 ≤ δ') {c : ℕ} (hc : 4 ≤ (1 - 16 * δ) * c)
    (hc' : 4 ≤ (1 - 16 * δ') * c) {d : ℕ} (hd1 : 1 ≤ d)
    (hdZ : d ≤ min m₁ m₂ + 1) (hdX : d ≤ min m₂' m₁' + 1) {L T N : ℕ}
    (τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {w : Finset (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) →
      ((Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) → F2 × F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ hgpBothWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L) :
    ∑ a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N with
        HgpBothFailsWit H₁ H₂ τX τZ c a, w a.1 * κ a.1 a.2 ≤
      N * (T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
          (Real.exp 1 * (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂' : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2))) +
        N * (T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
          (Real.exp 1 * (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2))) ∧
    IsLocalStochasticSet
      (fun a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N ↦ w a.1 * κ a.1 a.2)
      (fun a ↦ memWitStageRegion ∅ (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) c
        (fun k ↦ stageBitsAt (zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) 0 N)
      (memResRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (hgpWitDensity Δ₁ Δ₂)) ∧
    IsLocalStochasticSet
      (fun a : BothSample ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T N ↦ w a.1 * κ a.1 a.2)
      (fun a ↦ memWitStageRegion ∅ (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (CSSCode.hgp H₁ H₂).C_X
        (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) c
        (fun k ↦ stageBitsAt (xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k) 0 N)
      (memResRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (hgpWitDensity Δ₂' Δ₁')) := by
  have hr₁ : H₁.RowWeightLe Δ₁' := fun i ↦ (hX.row_weight₂ i).le
  have hc₂ : H₂.ColWeightLe Δ₂' := fun j ↦ (hX.col_weight₁ j).le
  have hc₁ : H₁.ColWeightLe Δ₁ := fun j ↦ (hZ.col_weight₁ j).le
  have hr₂ : H₂.RowWeightLe Δ₂ := fun i ↦ (hZ.row_weight₂ i).le
  have hDZ := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := Δ₂') hZ.pos₁ hX.pos₂
  have hDX := one_le_hgpDeg (Δ₂ := Δ₁') (w₂ := Δ₁) hX.pos₁ hZ.pos₂
  obtain ⟨-, -, -, -, -, hρZ0, hρZ1, -⟩ := witRates_spec (b := max Δ₁ Δ₂) (c := c)
    (V' := max (max Δ₁ Δ₂) (Δ₁' + Δ₂')) hDZ (one_le_hgpWitDensity Δ₁ Δ₂)
  obtain ⟨-, -, -, -, -, hρX0, hρX1, -⟩ := witRates_spec (b := max Δ₂' Δ₁') (c := c)
    (V' := max (max Δ₂' Δ₁') (Δ₂ + Δ₁)) hDX (one_le_hgpWitDensity Δ₂' Δ₁')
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
  obtain ⟨hZ1, hZ2⟩ := (isSSFSector_hgpZ hZ hr₁ hc₂ hX.pos₂).memory_stages_witnessed
    (k := hgpWitDensity Δ₁ Δ₂) (hasWitnessedRounds_hgp hZ hδ0 hr₁ hc₂ hX.pos₂ hc hdZ)
    (one_le_hgpWitDensity Δ₁ Δ₂) hd1 hW0 hW1
    (fun a k ↦ stageBitsAt (zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k)
    (fun k ↦ (hboth k).1) hρZ0 le_rfl (fun _ ↦ 0) (fun _ ↦ ∅)
    (isLocalStochasticSet_empty hW1 (memResRate_pos hDZ _).le) N
  obtain ⟨hX1, hX2⟩ := (isSSFSector_hgpX hX hc₁ hr₂ hZ.pos₂).memory_stages_witnessed
    (k := hgpWitDensity Δ₂' Δ₁') (hasWitnessedRoundsX_hgp hX hδ0' hc₁ hr₂ hZ.pos₂ hc' hdX)
    (one_le_hgpWitDensity Δ₂' Δ₁') hd1 hW0 hW1
    (fun a k ↦ stageBitsAt (xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ a.1 a.2) k)
    (fun k ↦ (hboth k).2) hρX0 le_rfl (fun _ ↦ 0) (fun _ ↦ ∅)
    (isLocalStochasticSet_empty hW1 (memResRate_pos hDX _).le) N
  refine ⟨le_trans (le_of_eq ?_)
    (sum_filter_or_le hW0 (hZ1.trans (le_of_eq ?_)) (hX1.trans (le_of_eq ?_))), hZ2, hX2⟩
  · unfold HgpBothFailsWit
    exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
  · simp [isSupportedMod_zero_empty]
  · simp [isSupportedMod_zero_empty]

end Stages

/-- The bound of `hgp_memory_stages_circuit_both_witnessed` at the radius `d = m + 1` is at most
`N T n (1/2)^m` per sector, since `e D ≥ 1`. -/
theorem mul_stageFailBound_le {D : ℕ} (hD : 1 ≤ D) (N T m : ℕ) {n : ℝ} (hn : 0 ≤ n) :
    (N : ℝ) * (T * (n / (Real.exp 1 * (D : ℝ)) * (1 / 2) ^ (m + 1) / (1 - 1 / 2))) ≤
      (N : ℝ) * T * n * (1 / 2) ^ m := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have heD : (1 : ℝ) ≤ Real.exp 1 * D := by nlinarith
  have hA : 0 ≤ (N : ℝ) * T * n * (1 / 2) ^ m := by positivity
  calc (N : ℝ) * (T * (n / (Real.exp 1 * (D : ℝ)) * (1 / 2) ^ (m + 1) / (1 - 1 / 2)))
      = (N : ℝ) * T * n * (1 / 2) ^ m / (Real.exp 1 * D) := by
        rw [pow_succ]
        field_simp
        ring
    _ ≤ (N : ℝ) * T * n * (1 / 2) ^ m := div_le_self hA heD

open Classical in
/-- **One threshold for a family of quantum expander codes over many stages, both sectors**
(FGL, arXiv:1808.03821v1, Theorem 2 (`thm:main`) and the proof of Theorem 1; Gottesman
`1310.2984v3`, Main Theorem 1). Let `hgp (H₁ i) (H₂ i)` be a family with common degrees, with
`IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ` and
`IsLTZExpanding (H₂ i) (H₁ i) Δ₂' Δ₁' (m₂' i) (m₁' i) δ' δ'`, a witness constant `c` with
`4 ≤ (1 - 16 δ) c` and `4 ≤ (1 - 16 δ') c`, `N i` stages of `T i` rounds, and
`N_i T_i n_i 2^{-μ_i} → 0` with `μ_i = min(m₁ i, m₂ i, m₂' i, m₁' i)`. Then for every `ε > 0`
there is `k₀` such that for every `i ≥ k₀` and every circuit-noise law below
`hgpBothWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L`, both sectors of the `i`-th code are kept with failure
probability at most `ε`.

**Scope restriction (family given):** see the module docstring. -/
theorem hgp_family_memory_stages_both_le {r₁ n₁ r₂ n₂ : ℕ → Type} [∀ i, Fintype (r₁ i)]
    [∀ i, Fintype (n₁ i)] [∀ i, Fintype (r₂ i)] [∀ i, Fintype (n₂ i)] [∀ i, DecidableEq (r₁ i)]
    [∀ i, DecidableEq (n₁ i)] [∀ i, DecidableEq (r₂ i)] [∀ i, DecidableEq (n₂ i)]
    (H₁ : ∀ i, Matrix (r₁ i) (n₁ i) F2) (H₂ : ∀ i, Matrix (r₂ i) (n₂ i) F2)
    {Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ} {δ δ' : ℝ} (m₁ m₂ m₁' m₂' N T : ℕ → ℕ)
    (hZ : ∀ i, IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ)
    (hX : ∀ i, IsLTZExpanding (H₂ i) (H₁ i) Δ₂' Δ₁' (m₂' i) (m₁' i) δ' δ')
    (hδ0 : 0 ≤ δ) (hδ0' : 0 ≤ δ') (hc : 4 ≤ (1 - 16 * δ) * c) (hc' : 4 ≤ (1 - 16 * δ') * c)
    (hlim : Tendsto (fun i ↦ (N i : ℝ) * T i * Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) *
      (1 / 2) ^ min (min (m₁ i) (m₂ i)) (min (m₂' i) (m₁' i))) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ i ≥ k₀, ∀ (τX : r₁ i × n₂ i → (n₁ i × n₂ i) ⊕ (r₁ i × r₂ i) → Fin L)
      (τZ : n₁ i × r₂ i → (n₁ i × n₂ i) ⊕ (r₁ i × r₂ i) → Fin L)
      (w : Finset (Σ _ : Fin (N i),
        BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i) L (T i)) → ℝ) (p : ℝ)
      (κ : Finset (Σ _ : Fin (N i),
          BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i) L (T i)) →
        ((Σ _ : Fin (N i),
          BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i) L (T i)) →
            F2 × F2) → ℝ),
      IsLocalStochastic w (fun _ => p) → (∀ ω x, 0 ≤ κ ω x) → (∀ ω, ∑ x, κ ω x = 1) →
      0 ≤ p → p ≤ hgpBothWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L →
      ∑ a : BothSample ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i) L (T i) (N i)
          with HgpBothFailsWit (H₁ i) (H₂ i) τX τZ c a, w a.1 * κ a.1 a.2 ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨k₀, fun i hi τX τZ w p κ hw hκ0 hκ1 hp0 hp ↦ ?_⟩
  set μ := min (min (m₁ i) (m₂ i)) (min (m₂' i) (m₁' i)) with hμ
  have h := (hgp_memory_stages_circuit_both_witnessed (hZ i) (hX i) hδ0 hδ0' hc hc'
    (d := μ + 1) (Nat.succ_pos _) (by omega) (by omega) τX τZ hw hκ0 hκ1 hp0 hp).1
  have hDZ := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := Δ₂') (hZ i).pos₁ (hX i).pos₂
  have hDX := one_le_hgpDeg (Δ₂ := Δ₁') (w₂ := Δ₁) (hX i).pos₁ (hZ i).pos₂
  have hn : (0 : ℝ) ≤ Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) := Nat.cast_nonneg _
  refine h.trans ((add_le_add (mul_stageFailBound_le hDZ _ _ μ hn)
    (mul_stageFailBound_le hDX _ _ μ hn)).trans ?_)
  linarith [hk₀ i hi]

open Classical in
/-- **One threshold for a family with distance growing like `√n`, over many stages, both
sectors** (FGL, arXiv:1808.03821v1, Theorem 2 (`thm:main`): failure probability `e^{-Ω(√n)}` for
codes whose expansion holds up to `γ₀ √n`; Gottesman `1310.2984v3`, Main Theorem 1). Under the
hypotheses of `hgp_family_memory_stages_both_le`, with
`γ √n_i ≤ min(m₁ i, m₂ i, m₂' i, m₁' i)` for some `γ > 0`, `N_i T_i ≤ n_i ^ A` and `n_i → ∞`,
for every `ε > 0` there is `k₀` such that every member `i ≥ k₀` fails with probability at most
`ε` below `hgpBothWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L`.

**Scope restriction (family given):** see the module docstring. -/
theorem hgp_family_memory_stages_both_le_of_sqrt {r₁ n₁ r₂ n₂ : ℕ → Type}
    [∀ i, Fintype (r₁ i)] [∀ i, Fintype (n₁ i)] [∀ i, Fintype (r₂ i)] [∀ i, Fintype (n₂ i)]
    [∀ i, DecidableEq (r₁ i)] [∀ i, DecidableEq (n₁ i)] [∀ i, DecidableEq (r₂ i)]
    [∀ i, DecidableEq (n₂ i)]
    (H₁ : ∀ i, Matrix (r₁ i) (n₁ i) F2) (H₂ : ∀ i, Matrix (r₂ i) (n₂ i) F2)
    {Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ} {δ δ' : ℝ} (m₁ m₂ m₁' m₂' N T : ℕ → ℕ)
    (hZ : ∀ i, IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ)
    (hX : ∀ i, IsLTZExpanding (H₂ i) (H₁ i) Δ₂' Δ₁' (m₂' i) (m₁' i) δ' δ')
    (hδ0 : 0 ≤ δ) (hδ0' : 0 ≤ δ') (hc : 4 ≤ (1 - 16 * δ) * c) (hc' : 4 ≤ (1 - 16 * δ') * c)
    {γ : ℝ} (hγ : 0 < γ) {A : ℕ}
    (hm : ∀ i, γ * Real.sqrt ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) ≤
      ((min (min (m₁ i) (m₂ i)) (min (m₂' i) (m₁' i)) : ℕ) : ℝ))
    (hNT : ∀ i, N i * T i ≤ Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ^ A)
    (hn : Tendsto (fun i ↦ Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i))) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ i ≥ k₀, ∀ (τX : r₁ i × n₂ i → (n₁ i × n₂ i) ⊕ (r₁ i × r₂ i) → Fin L)
      (τZ : n₁ i × r₂ i → (n₁ i × n₂ i) ⊕ (r₁ i × r₂ i) → Fin L)
      (w : Finset (Σ _ : Fin (N i),
        BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i) L (T i)) → ℝ) (p : ℝ)
      (κ : Finset (Σ _ : Fin (N i),
          BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i) L (T i)) →
        ((Σ _ : Fin (N i),
          BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i) L (T i)) →
            F2 × F2) → ℝ),
      IsLocalStochastic w (fun _ => p) → (∀ ω x, 0 ≤ κ ω x) → (∀ ω, ∑ x, κ ω x = 1) →
      0 ≤ p → p ≤ hgpBothWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L →
      ∑ a : BothSample ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i) L (T i) (N i)
          with HgpBothFailsWit (H₁ i) (H₂ i) τX τZ c a, w a.1 * κ a.1 a.2 ≤ ε := by
  refine hgp_family_memory_stages_both_le H₁ H₂ m₁ m₂ m₁' m₂' N T hZ hX hδ0 hδ0' hc hc' ?_ hε
  have hg := (tendsto_pow_mul_half_rpow_sqrt hγ (A + 1)).comp
    (tendsto_natCast_atTop_atTop.comp hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun i ↦ by positivity) (fun i ↦ ?_)
  simp only [Function.comp]
  have h1 : (N i : ℝ) * T i ≤ ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) ^ A := by
    exact_mod_cast hNT i
  set n : ℝ := ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ)
  have h2 : (1 / 2 : ℝ) ^ min (min (m₁ i) (m₂ i)) (min (m₂' i) (m₁' i)) ≤
      (1 / 2 : ℝ) ^ (γ * Real.sqrt n) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hm i)
  calc (N i : ℝ) * T i * n * (1 / 2 : ℝ) ^ min (min (m₁ i) (m₂ i)) (min (m₂' i) (m₁' i))
      ≤ n ^ A * n * (1 / 2 : ℝ) ^ (γ * Real.sqrt n) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity)
          (by positivity)
    _ = n ^ (A + 1) * (1 / 2 : ℝ) ^ (γ * Real.sqrt n) := by ring

end CSSCode
