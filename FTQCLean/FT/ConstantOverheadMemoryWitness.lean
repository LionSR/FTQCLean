/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SSFWitnessDeterministic

/-!
# A memory gadget for quantum expander codes with a threshold independent of the radius

`CSSCode.hgp_memory_circuit` keeps the `Z`-errors of a quantum expander code in memory under
circuit noise below `hgpMemoryThreshold`, a threshold that depends on the cluster radius `d`
through the bound `V = ⌈d² (e D)^d⌉` on the size of a cluster neighbourhood (BE-17 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). This file replaces the cluster
neighbourhoods by the witnessed regions of Fawzi–Grospellier–Leverrier (arXiv:1808.03821v1,
Lemma 19 (`lem:technical lemma noisy synd`), lines 906–926, and the proof of Theorem 6
(`thm:correction`), lines 950–987), now proved for quantum expander codes
(`CSSCode.hasWitnessedRounds_hgp`), and feeds them to `SmallSetFlip.residual_rounds_witnessed`.

The resulting threshold `hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L` depends on the degrees `Δ₁, Δ₂, w₁, w₂`
of the factors, the witness constant `c` (any `c` with `4 ≤ (1 - 16 δ) c`) and the depth `L` of
the extraction schedule, and not on `d`; the radius `d` enters only the failure bound
`T n / (e D) · (1/2)^d / (1 - 1/2)`, for every `1 ≤ d ≤ min(m₁, m₂) + 1`.

## Main definitions

* `CircuitMemory.witSigma`, `CircuitMemory.witBitRate`: the explicit rates; the region left by
  every round has the rate `memResRate D k` of `CircuitMemory.memory_stages`.
* `CircuitMemory.MemFailsWit`: the memory fails when the residual of `T` rounds is not supported,
  up to stabilizers, in the witnessed region left by the last round.
* `CSSCode.hgpWitDensity`, `CSSCode.hgpWitThreshold`: the density constant of the witnessed
  rounds of quantum expander codes and the circuit threshold.

## Main statements

* `CircuitMemory.witRates_spec`: the rates satisfy the hypotheses of
  `SmallSetFlip.residual_rounds_witnessed`; no term involves `d`.
* `CircuitMemory.IsSSFSector.memory_witnessed`: `T` rounds of a sector with witnessed rounds
  under a local stochastic bit law.
* `CSSCode.hgp_memory_bitLaw_witnessed`, `CSSCode.hgp_memory_circuit_witnessed`: the memory
  gadget of the `Z`-errors of `hgp H₁ H₂` for a local stochastic bit law and under circuit noise
  below `hgpWitThreshold`.

**Scope restriction (Z-errors, one stage, one sector per circuit):** only the `Z`-error sector
of the bit-flip extraction circuit is treated (`ConstantOverheadCircuit`), from a fresh block
(zero initial residual); the stages of `CircuitMemory.IsSSFSector.memory_stages` and the gate
chain still use the radius-dependent regions. FGL's failure probability `e^{-Ω(√n)}` follows
from the bound here at `d = min(m₁, m₂) + 1` when `min(m₁, m₂)` grows like `√n` (see
`FTQCLean.FT.ConstantOverheadMemoryFamily`).
-/

open Finset Matrix ConstantOverheadCircuit SmallSetFlip

namespace CircuitMemory

section Witnessed

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

omit [Fintype Q] in
/-- The checks with a syndrome error in round `r` of a spacetime bit pattern are its flipped
outcomes of round `r`. -/
theorem errChecks_memSynd (Φ : Finset (Bit Q C T)) (r : ℕ) :
    errChecks (memSynd Φ r) = syndSet Φ r := by
  ext j
  by_cases h : j ∈ syndSet Φ r <;> simp [errChecks, memSynd, h]

/-- The memory gadget **fails with witnessed regions** on the spacetime bit pattern `Φ` of `T`
rounds: the residual of `T` rounds of the decoder `decoder H 𝓕`, started from zero, is not
equivalent modulo `S` to a vector supported in the witnessed region left by the last round
(`SmallSetFlip.witRegion`, the support of FGL's `E_ls`, arXiv:1808.03821v1, Lemma 19). -/
def MemFailsWit (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (S : Submodule F2 (Q → F2))
    (G : SimpleGraph Q) (c : ℕ) (Φ : Finset (Bit Q C T)) : Prop :=
  ¬ IsSupportedMod S
    (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (memData Φ) (memSynd Φ) 0 T)
    (witRegion H 𝓕 S G c (memData Φ) (memSynd Φ) 0 ∅ T)

open Classical in
/-- Failure with witnessed regions is decidable (classically). -/
noncomputable instance instDecidablePredMemFailsWit (H : Matrix C Q F2) (𝓕 : Finset (Q → F2))
    (S : Submodule F2 (Q → F2)) (G : SimpleGraph Q) (c : ℕ) :
    DecidablePred (MemFailsWit (T := T) H 𝓕 S G c) :=
  fun _ => inferInstance

end Witnessed

section WitRates

/-- The parameter `σ = memResRate D k / (e 2^b)` of the syndrome errors, chosen so that the
witnessed region has the rate `e 2^b σ = memResRate D k` (FGL, arXiv:1808.03821v1, proof of
Theorem 6, lines 950–987: the rate `e 2^b p_s^{1/c}` with `b` the column weight). -/
noncomputable def witSigma (D k b : ℕ) : ℝ := memResRate D k / (Real.exp 1 * 2 ^ b)

/-- The admissible rate of the spacetime bits with witnessed regions: at most `σ ^ c` (the
syndrome errors), at most `memResRate D k` (the data errors) and at most `(ρ / 2^V')^V'` (the
qubits of the checks with a syndrome error, each check and each qubit meeting at most `V'` of
the other kind). None of the three involves a cluster radius. -/
noncomputable def witBitRate (D k b c V' : ℕ) : ℝ :=
  min (witSigma D k b ^ c) (min (memResRate D k) ((memResRate D k / 2 ^ V') ^ V'))

/-- The syndrome parameter `witSigma` is positive. -/
theorem witSigma_pos {D : ℕ} (hD : 1 ≤ D) (k b : ℕ) : 0 < witSigma D k b := by
  have := memResRate_pos hD k
  unfold witSigma
  positivity

/-- The admissible bit rate `witBitRate` is positive. -/
theorem witBitRate_pos {D : ℕ} (hD : 1 ≤ D) (k b c V' : ℕ) : 0 < witBitRate D k b c V' := by
  have h1 := memResRate_pos hD k
  have h2 := witSigma_pos hD k b
  unfold witBitRate
  exact lt_min (pow_pos h2 c) (lt_min h1 (pow_pos (by positivity) V'))

/-- **The witnessed rates satisfy the hypotheses of `SmallSetFlip.residual_rounds_witnessed`**,
with `q = memQ D`, `σ = witSigma D k b`, the data rate and the syndrome rate both
`witBitRate D k b c V'`, and the syndrome-qubit rate `2^V' s'` with `s' = memResRate D k / 2^V'`.
No term involves a cluster radius. -/
theorem witRates_spec {D k b c V' : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    2 * Real.exp 1 * D * memQ D < 1 ∧ 0 ≤ memQ D ∧ 0 ≤ witSigma D k b ∧
      Real.exp 1 * (2 ^ b * witSigma D k b) = memResRate D k ∧
      2 * Real.exp 1 * D * (2 ^ b * witSigma D k b) ≤ 1 ∧
      0 ≤ witBitRate D k b c V' ∧ witBitRate D k b c V' ≤ 1 ∧
      witBitRate D k b c V' ≤ witSigma D k b ^ c ∧
      0 ≤ memResRate D k / 2 ^ V' ∧ memResRate D k / 2 ^ V' ≤ 1 ∧
      witBitRate D k b c V' ≤ (memResRate D k / 2 ^ V') ^ V' ∧
      Real.sqrt (Real.sqrt (Real.exp 1 * (2 ^ b * witSigma D k b)) +
        Real.sqrt (witBitRate D k b c V')) +
        Real.sqrt (2 ^ V' * (memResRate D k / 2 ^ V')) ≤ memQ D ^ k := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq0 : 0 ≤ memQ D := by unfold memQ; positivity
  have hq1 : memQ D ≤ 1 := by
    unfold memQ
    exact inv_le_one_of_one_le₀ (by nlinarith)
  set β := memQ D ^ k / 3 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hqk : memQ D ^ k ≤ memQ D := pow_le_of_le_one hq0 hq1 (by omega)
  have hβq : β ≤ memQ D ^ k := div_le_self (by positivity) (by norm_num)
  have hβ1 : β ≤ 1 := hβq.trans (hqk.trans hq1)
  have hρ : memResRate D k = β ^ 4 := rfl
  have hρ0 : 0 ≤ memResRate D k := by rw [hρ]; positivity
  have hρβ : memResRate D k ≤ β := by rw [hρ]; exact pow_le_of_le_one hβ0 hβ1 (by norm_num)
  have hρ1 : memResRate D k ≤ 1 := hρβ.trans hβ1
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hσ0 : 0 ≤ witSigma D k b := by unfold witSigma; positivity
  have hσe : Real.exp 1 * (2 ^ b * witSigma D k b) = memResRate D k := by
    unfold witSigma
    field_simp
  have h2eDq := two_mul_memQ hD
  have hσ : 2 * Real.exp 1 * D * (2 ^ b * witSigma D k b) ≤ 1 := by
    have hDq : 0 ≤ (D : ℝ) * memQ D := by positivity
    calc 2 * Real.exp 1 * D * (2 ^ b * witSigma D k b)
        = 2 * D * (Real.exp 1 * (2 ^ b * witSigma D k b)) := by ring
      _ = 2 * D * memResRate D k := by rw [hσe]
      _ ≤ 2 * D * memQ D := by gcongr; exact hρβ.trans (hβq.trans hqk)
      _ ≤ 2 * Real.exp 1 * D * memQ D := by nlinarith
      _ ≤ 1 := by rw [h2eDq]; norm_num
  have h2V' : (1 : ℝ) ≤ 2 ^ V' := one_le_pow₀ (by norm_num)
  have hs'0 : 0 ≤ memResRate D k / 2 ^ V' := by positivity
  have hs'1 : memResRate D k / 2 ^ V' ≤ 1 := (div_le_self hρ0 h2V').trans hρ1
  have h2s' : 2 ^ V' * (memResRate D k / 2 ^ V') = memResRate D k := by field_simp
  have hpr0 : 0 ≤ witBitRate D k b c V' :=
    le_min (pow_nonneg hσ0 c) (le_min hρ0 (pow_nonneg hs'0 V'))
  have hprρ : witBitRate D k b c V' ≤ memResRate D k :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsqrt : Real.sqrt (memResRate D k) = β ^ 2 := by
    rw [hρ, show β ^ 4 = (β ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hprq : Real.sqrt (witBitRate D k b c V') ≤ β ^ 2 := by
    rw [← hsqrt]
    exact Real.sqrt_le_sqrt hprρ
  have hinner : Real.sqrt (Real.exp 1 * (2 ^ b * witSigma D k b)) +
      Real.sqrt (witBitRate D k b c V') ≤ (2 * β) ^ 2 := by
    rw [hσe, hsqrt]
    nlinarith
  have hout : Real.sqrt (Real.sqrt (Real.exp 1 * (2 ^ b * witSigma D k b)) +
      Real.sqrt (witBitRate D k b c V')) ≤ 2 * β :=
    (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨?_, hq0, hσ0, hσe, hσ, hpr0, hprρ.trans hρ1, min_le_left _ _, hs'0, hs'1,
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  · rw [h2eDq]; norm_num
  · have hββ : β ^ 2 ≤ β := by nlinarith
    rw [h2s', hsqrt]
    have : memQ D ^ k = 3 * β := by rw [hβ]; ring
    rw [this]
    linarith

end WitRates

section WitMemory

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

open Classical in
/-- **`T` rounds of a sector with witnessed rounds under a local stochastic bit law** (FGL,
arXiv:1808.03821v1, Theorem 6 (`thm:correction`), lines 562–565, and its iteration in the proof
of Theorem 1; Gottesman `1310.2984v3`, Main Theorem 1, condition (iv)). Let a sector satisfy
`IsSSFSector` (columns of weight at most `Δ`, a graph of degree at most `D`, each check and each
qubit meeting at most `V'` of the other kind) and have witnessed rounds
`HasWitnessedRounds H 𝓕 S G k d c` (FGL, Lemma 19) with `1 ≤ k` and `1 ≤ d`. If the spacetime
bits of `T` rounds of extraction have a local stochastic law of rate `0 ≤ r ≤ witBitRate`, then,
starting from a fresh block,

* the residual fails to be supported (up to `S`) in the witnessed region left by the last round
  with probability at most `T n / (e D) · (1/2)^d / (1 - 1/2)`; and
* that region has a local stochastic law of rate `memResRate D k`.

Neither the admissible rate nor the region rate involves `d`. -/
theorem IsSSFSector.memory_witnessed {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)}
    {S : Submodule F2 (Q → F2)} {G : SimpleGraph Q} [DecidableRel G.Adj] {c' W M Δ D V' : ℕ}
    (hH : IsSSFSector H 𝓕 S G c' W M Δ D V') {k d c : ℕ}
    (hwit : HasWitnessedRounds H 𝓕 S G k d c) (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    {Wt : Finset (Bit Q C T) → ℝ} {r : ℝ} (hW : IsLocalStochastic Wt fun _ => r)
    (hr0 : 0 ≤ r) (hr : r ≤ witBitRate D k Δ c V') :
    ∑ Φ with MemFailsWit H 𝓕 S G c Φ, Wt Φ ≤
      T * ((Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2)) ∧
    IsLocalStochasticSet Wt (fun Φ ↦ witRegion H 𝓕 S G c (memData Φ) (memSynd Φ) 0 ∅ T)
      (memResRate D k) := by
  obtain ⟨hrq, hq0, hσ0, hσe, hσ, -, -, hprσ, hs'0, hs'1, hprs', hpq⟩ :=
    witRates_spec (b := Δ) (c := c) (V' := V') hH.one_le_deg hk
  have hF : ∀ j, IsLocalStochasticSet Wt (fun Φ ↦ dataSet Φ j) r :=
    isLocalStochasticSet_dataSet hW hr0
  have hQ : ∀ j, IsLocalStochasticSet Wt (fun Φ ↦ syndQubits H (memSynd Φ j))
      (2 ^ V' * (memResRate D k / 2 ^ V')) :=
    isLocalStochasticSet_syndQubits H hH.one_le_V' hH.colV' hH.rowV' hW hr0 hs'0 hs'1
      (hr.trans hprs')
  have hY : ∀ j, IsLocalStochasticSet Wt (fun Φ ↦ errChecks (memSynd Φ j)) r := by
    intro j
    have h : (fun Φ : Finset (Bit Q C T) ↦ errChecks (memSynd Φ j)) = fun Φ ↦ syndSet Φ j :=
      funext fun Φ ↦ errChecks_memSynd Φ j
    rw [h]
    exact isLocalStochasticSet_syndSet hW hr0 j
  have hpq' : Real.sqrt (Real.sqrt (Real.exp 1 * (2 ^ Δ * witSigma D k Δ)) + Real.sqrt r) +
      Real.sqrt (2 ^ V' * (memResRate D k / 2 ^ V')) ≤ memQ D ^ k :=
    le_trans (by gcongr) hpq
  have hP₀ : IsLocalStochasticSet Wt (fun _ ↦ (∅ : Finset Q))
      (Real.exp 1 * (2 ^ Δ * witSigma D k Δ)) :=
    isLocalStochasticSet_empty hW.sum_eq_one (by positivity)
  have h := residual_rounds_witnessed H 𝓕 S G hwit hH.stab hH.col hk hd1 hH.deg hH.one_le_deg
    hW.nonneg hW.sum_eq_one (fun Φ ↦ memData Φ) (fun Φ ↦ memSynd Φ) (fun Φ ↦ dataSet Φ)
    (fun _ _ _ h ↦ mem_dataSet_of_memData_ne_zero h) (fun _ ↦ 0) (fun _ ↦ ∅) hr0
    (by positivity) hr0 hσ0 hF hQ hY (hr.trans hprσ) hσ hq0 hpq' hrq hP₀ T
  rw [hσe, two_mul_memQ hH.one_le_deg] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_)), h2⟩
  · unfold MemFailsWit
    exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
  · have h0 : (univ.filter fun Φ : Finset (Bit Q C T) ↦ ¬ IsSupportedMod S 0 ∅) = ∅ :=
      filter_false_of_mem fun Φ _ h ↦ h (isSupportedMod_zero_empty S)
    rw [h0, sum_empty, zero_add]

end WitMemory

end CircuitMemory

namespace CSSCode

open CircuitMemory

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The density constant `(1 + max(Δ₁, Δ₂)) (1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂))` of the witnessed
rounds of a quantum expander code (`CSSCode.hasWitnessedRounds_hgp`; FGL, arXiv:1808.03821v1,
Proposition 15 with Lemma 14, lines 822–845). -/
def hgpWitDensity (Δ₁ Δ₂ : ℕ) : ℕ := (1 + max Δ₁ Δ₂) * (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)

/-- **The circuit threshold of the memory gadget of a quantum expander code with witnessed
regions**: `witBitRate ^ (max(Δ₁, Δ₂) + 1) / extK (w₁ + w₂) L` at the degree
`D = hgpDeg Δ₁ Δ₂ w₁ w₂`, the density `hgpWitDensity Δ₁ Δ₂`, the column weight `max(Δ₁, Δ₂)` of
the `X`-checks, the witness constant `c` and `V' = max(max(Δ₁, Δ₂), w₁ + w₂)`. It does not
depend on a cluster radius. -/
noncomputable def hgpWitThreshold (Δ₁ Δ₂ w₁ w₂ c L : ℕ) : ℝ :=
  witBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (hgpWitDensity Δ₁ Δ₂) (max Δ₁ Δ₂) c
      (max (max Δ₁ Δ₂) (w₁ + w₂)) ^ (max Δ₁ Δ₂ + 1) / extK (w₁ + w₂) L

/-- The witnessed circuit threshold of a quantum expander code is positive. -/
theorem hgpWitThreshold_pos {Δ₁ Δ₂ w₁ w₂ : ℕ} (hΔ : 1 ≤ Δ₁) (hw : 1 ≤ w₁) (c L : ℕ) :
    0 < hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L := by
  have h := witBitRate_pos (one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) hΔ hw) (hgpWitDensity Δ₁ Δ₂)
    (max Δ₁ Δ₂) c (max (max Δ₁ Δ₂) (w₁ + w₂))
  have hK : (0 : ℝ) < extK (w₁ + w₂) L := by unfold extK; positivity
  unfold hgpWitThreshold
  positivity

/-- The density constant of the witnessed rounds is at least one. -/
theorem one_le_hgpWitDensity (Δ₁ Δ₂ : ℕ) : 1 ≤ hgpWitDensity Δ₁ Δ₂ := by
  unfold hgpWitDensity
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

open Classical in
/-- **The memory gadget of a quantum expander code with witnessed regions, for any local
stochastic bit law** (FGL, arXiv:1808.03821v1, Theorem 6 (`thm:correction`), lines 562–565, with
Lemma 19, lines 906–926, for the `Z`-errors of the hypergraph product). Under
`IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ` with `0 ≤ δ`, rows of `H₁` of weight at most `w₁ ≥ 1`,
columns of `H₂` of weight at most `w₂`, a witness constant `c` with `4 ≤ (1 - 16 δ) c` and
`1 ≤ d ≤ min(m₁, m₂) + 1`: if the spacetime bits of `T` rounds of extraction of the `X`-checks
have a local stochastic law of rate `0 ≤ r ≤ witBitRate D k b c V'` (`D = hgpDeg Δ₁ Δ₂ w₁ w₂`,
`k = hgpWitDensity Δ₁ Δ₂`, `b = max(Δ₁, Δ₂)`, `V' = max(max(Δ₁, Δ₂), w₁ + w₂)`), then
small-set-flip from a fresh block fails with probability at most
`T n / (e D) · (1/2)^d / (1 - 1/2)`, and the witnessed region left by the last round has a local
stochastic law of rate `memResRate D k`. The admissible rate does not depend on `d`.

**Scope restriction (Z-errors, one stage):** see the module docstring. -/
theorem hgp_memory_bitLaw_witnessed {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hδ0 : 0 ≤ δ)
    {w₁ w₂ : ℕ} (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁)
    {c d : ℕ} (hc : 4 ≤ (1 - 16 * δ) * c) (hd1 : 1 ≤ d) (hdm : d ≤ min m₁ m₂ + 1) {T : ℕ}
    {W : Finset (Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) → ℝ} {r : ℝ}
    (hW : IsLocalStochastic W fun _ => r) (hr0 : 0 ≤ r)
    (hr : r ≤ witBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (hgpWitDensity Δ₁ Δ₂) (max Δ₁ Δ₂) c
      (max (max Δ₁ Δ₂) (w₁ + w₂))) :
    ∑ Φ with MemFailsWit (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) c Φ, W Φ ≤
      T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
        (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2)) ∧
    IsLocalStochasticSet W
      (fun Φ ↦ witRegion (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) c (memData Φ) (memSynd Φ) 0 ∅ T)
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (hgpWitDensity Δ₁ Δ₂)) :=
  (isSSFSector_hgpZ hL hw₁ hw₂ hw₁0).memory_witnessed
    (hasWitnessedRounds_hgp hL hδ0 hw₁ hw₂ hw₁0 hc hdm) (one_le_hgpWitDensity Δ₁ Δ₂) hd1 hW
    hr0 hr

/-- **A memory gadget for quantum expander codes under circuit noise, with a threshold
independent of the radius** (Gottesman `1310.2984v3`, Main Theorem 1 condition (iv) and
Section 5; FGL, arXiv:1808.03821v1, Theorem 6 (`thm:correction`), lines 562–565, and the proof of
Theorem 1, for the `Z`-errors of the hypergraph product). Under the hypotheses of
`hgp_memory_bitLaw_witnessed`, run `T` rounds of the bit-flip extraction circuit of the
`X`-checks `hgpHX H₁ H₂` (schedule `τ` of depth `L`), each followed by small-set-flip, under
local stochastic circuit faults of rate `0 ≤ p ≤ hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L` with
adversarial faulty operations. Then for every `T` and every `1 ≤ d ≤ min(m₁, m₂) + 1`:

* except with probability at most `T n / (e D) · (1/2)^d / (1 - 1/2)`, the residual is
  equivalent modulo the `Z`-stabilizers to a vector supported in the witnessed region left by
  the last round; and
* that region has a local stochastic law of rate `memResRate D k`.

The threshold depends on `Δ₁, Δ₂, w₁, w₂, c, L` only.

**Scope restriction (Z-errors, one stage):** see the module docstring. -/
theorem hgp_memory_circuit_witnessed {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hδ0 : 0 ≤ δ)
    {w₁ w₂ : ℕ} (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁)
    {c d : ℕ} (hc : 4 ≤ (1 - 16 * δ) * c) (hd1 : 1 ≤ d) (hdm : d ≤ min m₁ m₂ + 1) {L T : ℕ}
    (τ : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {w : Finset (ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) →
      (ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T → F2) → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x)
    (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p) (hp : p ≤ hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L) :
    ∑ ω, ∑ x, (if MemFailsWit (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) c (circuitBits (hgpHX H₁ H₂) τ ω x)
        then w ω * κ ω x else 0) ≤
      T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
        (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2)) ∧
    IsLocalStochasticSet (inducedWeight w κ (circuitBits (hgpHX H₁ H₂) τ))
      (fun Φ ↦ witRegion (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) c (memData Φ) (memSynd Φ) 0 ∅ T)
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (hgpWitDensity Δ₁ Δ₂)) := by
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hD1 := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) hL.pos₁ hw₁0
  obtain ⟨-, -, -, -, -, hpb0, hpb1, -⟩ :=
    witRates_spec (b := max Δ₁ Δ₂) (c := c) (V' := max (max Δ₁ Δ₂) (w₁ + w₂)) hD1
      (one_le_hgpWitDensity Δ₁ Δ₂)
  have hK : (0 : ℝ) < extK (w₁ + w₂) L := by unfold extK; positivity
  have hKp : (extK (w₁ + w₂) L : ℝ) * p ≤
      witBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (hgpWitDensity Δ₁ Δ₂) (max Δ₁ Δ₂) c
        (max (max Δ₁ Δ₂) (w₁ + w₂)) ^ (max Δ₁ Δ₂ + 1) := by
    unfold hgpWitThreshold at hp
    rw [le_div_iff₀ hK] at hp
    linarith
  have hLS : IsLocalStochastic (inducedWeight w κ (circuitBits (hgpHX H₁ H₂) τ)) fun _ =>
      witBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (hgpWitDensity Δ₁ Δ₂) (max Δ₁ Δ₂) c
        (max (max Δ₁ Δ₂) (w₁ + w₂)) :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (spread (hgpHX H₁ H₂) τ)
      (fun ω x => support_bitVec_restrictTo_subset (hgpHX H₁ H₂) τ ω x)
      (Nat.succ_pos (max Δ₁ Δ₂)) (card_spread_le hcX τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touch_le hrX τ b) hp0)
      hpb0 hpb1 hKp
  obtain ⟨h1, h2⟩ := hgp_memory_bitLaw_witnessed hL hδ0 hw₁ hw₂ hw₁0 hc hd1 hdm hLS hpb0 le_rfl
  refine ⟨?_, h2⟩
  rw [← sum_inducedWeight_filter w κ (circuitBits (hgpHX H₁ H₂) τ)]
  exact le_trans (le_of_eq (Finset.sum_congr (Finset.filter_congr_decidable _ _ _)
    fun _ _ ↦ rfl)) h1

end CSSCode
