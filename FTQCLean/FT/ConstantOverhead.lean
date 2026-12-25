/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ThresholdTheorem
import FTQCLean.Stabilizer.PermLift

/-!
# Gottesman's Constant-Overhead Fault-Tolerant Quantum Computation Theorem

This file formalizes **Gottesman's Constant-Overhead Fault-Tolerant Quantum Computation Theorem**
(D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*, Quantum Inf. Comput.
14 (2014) 1338–1372, `arXiv:1310.2984v3`, Sections 2–6; Gottesman book Chapter 16), proving that
any family of constant-rate, bounded-LDPC, super-logarithmic-distance (in particular polynomial-
distance) quantum codes meets the failure-probability budget of fault-tolerant quantum
computation of arbitrary polynomial-depth circuits (see *Not formalized* below for what this
leaves out) with **$O(1)$ asymptotic spatial qubit overhead** (`n_phys / W ≤ 2 * κ / R`, and even
approaching `κ / R` arbitrarily closely as `W → ∞`), strictly beating the polylogarithmic overhead
of concatenated fault tolerance (`ConcatThreshold.polylog_overhead`) and the diverging overhead of
zero-rate 2D topological codes (`surfaceCode`).

The file is organized into six sections:

1. **Peierls threshold helpers and super-logarithmic growth asymptotics**:
   explicit threshold `peierlsThreshold Δ = (2 * e * Δ)⁻²`, decay ratio `peierlsRatio Δ p`,
   block-round failure bound `peierlsBlockFail V Δ d p`, exact logarithmic distance sufficiency
   (`peierlsBlockFail_le_of_dist_ge`), the quantitative proof that polynomial distance growth
   `c_d * (n m)^α ≤ d m` (`α > 0`) implies super-logarithmic growth `d m / log (n m + 2) → ∞`
   (`tendsto_div_log_of_rpow_le`), and polynomial-times-exponential suppression under super-
   logarithmic distance (`tendsto_rpow_mul_pow_zero_of_superlog`).
2. **Constant-rate, bounded-LDPC, growing-distance families (`GoodLDPCFamily`) & multi-block
   architecture**:
   packaging a sequence of `(r, c)`-LDPC binary distance problems with uniform adjacency-graph
   degree bound `Δ ≥ 1`, fault volume `|ι m| ≤ C_v * n m`, constant rate `R * n m ≤ k m`,
   super-logarithmic distance `d m / log (n m + 2) → ∞`, unbounded capacity `k m → ∞`, and
   controlled jump ratio `n (m + 1) ≤ γ * n m`. In Gottesman's multi-block architecture (Sec. 5),
   a circuit of width `W` is encoded across `B = ⌈W / k m⌉₊` data blocks plus an ancilla
   multiplier `κ ≥ 1` (`physQubits κ m W = κ * B * n m`), giving the tight spatial overhead bound
   `physQubits / W ≤ (κ / R) * (1 + k m / W)` and `physQubits / W ≤ 2 * κ / R` whenever `k m ≤ W`.
3. **Peierls block decoding, composable `B × T`-stage TV bounds, and Gottesman's Main Theorem**:
   connecting `GoodLDPCFamily` directly to `Peierls.lean` (`IsClusterHalving.prob_logicalFail_le`)
   and `ThresholdTheorem.lean` (`ComposableFT.FaultTolerant.comp_union`, `composeStages_tv_le`,
   `qicCircuit_decoded_tv_le_of_ldpc`), we prove:
   - `gottesman_constant_overhead_threshold`: below `p < (2 * e * Δ)⁻²`, for any polynomial depth
     `T ≤ A * W^β` and target error `ε > 0`, for all sufficiently large widths `W` there exists a
     block index `m` achieving `totalFail m W T p ≤ ε` at constant spatial overhead
     `physQubits ≤ (2 * κ / R) * W`;
   - `gottesman_asymptotic_overhead_threshold`: for any `η > 0`, the spatial overhead can be made
     at most `(1 + η) * (κ / R)` for all sufficiently large `W`;
   - `gottesman_constant_overhead_composable_tv`: full-circuit composable TV distance `≤ ε` at
     constant overhead via HNP sequential composition (`FaultTolerant.comp_union`);
   - `singleBlock_tendsto_zero`: in the single-block regime `W = k m`, total failure `T(m) *
     blockFail m p → 0` for any polynomial depth `T(m) ≤ A * (n m)^β` at exact overhead `≤ κ / R`.
4. **Strict asymptotic separation from concatenated polylogarithmic overhead & surface codes**:
   proving `constant_overhead_beats_polylog` with explicit crossover threshold
   `W > exp ((C_const / C_poly) ^ (1 / γ))`, deriving a matching polylogarithmic lower bound on
   EVERY valid concatenation level `L` from `ConcatThreshold.levelErr_two_mul_le_iff`
   (`concatenated_overhead_ge_polylog`, `constant_overhead_strictly_beats_concatenated`), and
   proving `surfaceCode_overhead_tendsto_atTop`.
5. **Certified Tillich–Zémor HGP constant-rate instantiation (`ClassicalExpanderFamily`)**:
   proving via `CSSCode.hgp`, `CSSCode.numLogical_hgp`, `CSSCode.min_minDist_le_xDistance_hgp`,
   `CSSCode.min_minDist_le_zDistance_hgp`, and the HGP LDPC weight bounds (`HGP.lean`) that the
   hypergraph product `CSSCode.hgp H_m H_m` of any `(r₀, c₀)`-LDPC classical expander family yields
   certified `GoodLDPCFamily` instances in both `X` and `Z` sectors with rate `R₀² / 2`, distance
   `≥ (c_D / √2) * √n_q` (`α = 1 / 2`), and check weight `≤ r₀ + c₀`, instantiating
   `hgp_constant_overhead_threshold`.
6. **Finite-size certified constant-rate overhead on `PermLift` and `BivariateBicycle` codes**:
   certifying exact rates, `< 2` spatial encoding overheads, and Peierls decoding threshold bounds
   for `ApmSmall64` (`[[64, 34, 4]]`, rate `17/32 > 1/2`), `ApmZhao1152` (`n = 1152, k ≥ 580,
   d ≥ 4`, rate `≥ 580/1152 > 1/2`), the general rate-`> 1/2` Kasai `M = 2 * J` APM family,
   `BB18` (`[[18, 4, 4]]`), and `GrossCode` (`[[144, 12, ≤ 12]]`).

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3` (Main Theorem, Sections 2–6);
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Chapter 16;
* J.-P. Tillich and G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength*, `arXiv:0903.0566v2`.

## Main definitions

* `ConstantOverhead.peierlsThreshold`, `ConstantOverhead.peierlsRatio`,
  `ConstantOverhead.peierlsBlockFail`: Peierls threshold and single-block failure rate.
* `ConstantOverhead.GoodLDPCFamily`: constant-rate, bounded-LDPC, super-logarithmic-distance code
  family with controlled block-size jumps.
* `ConstantOverhead.GoodLDPCFamily.numBlocks`, `ConstantOverhead.GoodLDPCFamily.physQubits`,
  `ConstantOverhead.GoodLDPCFamily.blockFail`, `ConstantOverhead.GoodLDPCFamily.totalFail`,
  `ConstantOverhead.GoodLDPCFamily.blockBad`: Gottesman multi-block FT architecture.
* `ConstantOverhead.ClassicalExpanderFamily`: `(r₀, c₀)`-LDPC constant-rate linear-distance
  classical code family feeding `CSSCode.hgp`.

## Main statements

* `ConstantOverhead.tendsto_div_log_of_rpow_le`: polynomial distance implies super-logarithmic
  distance growth `d m / log (n m + 2) → ∞`.
* `ConstantOverhead.GoodLDPCFamily.spatialOverhead_le_tight`,
  `ConstantOverhead.GoodLDPCFamily.spatialOverhead_le`,
  `ConstantOverhead.GoodLDPCFamily.spatialOverhead_singleBlock`: exact spatial overhead bounds.
* `ConstantOverhead.GoodLDPCFamily.multiBlock_faultTolerant_tv_le`,
  `ConstantOverhead.GoodLDPCFamily.multiBlock_composeStages_tv_le`: `B × T`-stage composable TV
  distance bounds via `ComposableFT.FaultTolerant.comp_union` and `composeStages_tv_le`.
* `ConstantOverhead.gottesman_constant_overhead_threshold`,
  `ConstantOverhead.gottesman_asymptotic_overhead_threshold`,
  `ConstantOverhead.gottesman_constant_overhead_composable_tv`,
  `ConstantOverhead.singleBlock_tendsto_zero`: Gottesman `1310.2984` Main Theorem and corollaries.
* `ConstantOverhead.constant_overhead_beats_polylog`,
  `ConstantOverhead.concatenated_overhead_ge_polylog`,
  `ConstantOverhead.constant_overhead_strictly_beats_concatenated`,
  `ConstantOverhead.surfaceCode_overhead_tendsto_atTop`: strict asymptotic overhead separations.
* `ConstantOverhead.ClassicalExpanderFamily.toGoodLDPCFamilyX`,
  `ConstantOverhead.ClassicalExpanderFamily.toGoodLDPCFamilyZ`,
  `ConstantOverhead.hgp_constant_overhead_threshold`: certified HGP instantiation.
* `ConstantOverhead.apmSmall64_overhead`, `ConstantOverhead.apmZhao1152_overhead_le`,
  `ConstantOverhead.kasaiApm_halfRate_overhead_lt_two`: concrete `PermLift` constant-rate bounds.

## Not formalized

The theorems here bound the failure probability of the blocks by the Peierls bound of one binary
decoding problem per block and round (code-capacity noise on each block), add these bounds over the
`B × T` block-rounds, and count the data qubits; `κ` is a free multiplier, not derived from the
ancillas of any circuit. The total variation statements assume a composed protocol that is exact
whenever every block-round avoids its bad family. No circuit is simulated: the gadgets of
Gottesman's construction (state preparation, gate teleportation, the concatenated-code ancillas) and
the second half of his Theorem 3 (`arXiv:1310.2984v3`: without a logical error the residual error is
local stochastic of rate at most `p₀ / 3`; `docs/paper-gaps/gottesman14_theorem3_residual.tex`) are
not formalized. Circuit noise on the syndrome-extraction circuits is treated in
`FTQCLean.FT.ConstantOverheadCircuit` and `FTQCLean.FT.ConstantOverheadCSS`.
-/

open Finset Matrix

namespace ConstantOverhead

/-! ## Section 1: Peierls threshold helpers and super-logarithmic growth asymptotics -/

section PeierlsAndAsymptotics

/-- The Peierls percolation threshold `p_th(Δ) = (2 * e * Δ)⁻²` for an adjacency graph of maximum
degree at most `Δ`. -/
noncomputable def peierlsThreshold (Δ : ℕ) : ℝ :=
  ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹

/-- The Peierls geometric decay ratio `r(Δ, p) = 2 * e * Δ * √p`. -/
noncomputable def peierlsRatio (Δ : ℕ) (p : ℝ) : ℝ :=
  2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p

/-- The single-block Peierls logical failure upper bound
`(V / (e * Δ)) * (2 * e * Δ * √p) ^ d / (1 - 2 * e * Δ * √p)`. -/
noncomputable def peierlsBlockFail (V : ℝ) (Δ d : ℕ) (p : ℝ) : ℝ :=
  V / (Real.exp 1 * (Δ : ℝ)) * (peierlsRatio Δ p) ^ d / (1 - peierlsRatio Δ p)

theorem peierlsThreshold_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < peierlsThreshold Δ := by
  have hΔ' : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold peierlsThreshold
  positivity

theorem peierlsRatio_nonneg (Δ : ℕ) (p : ℝ) : 0 ≤ peierlsRatio Δ p := by
  unfold peierlsRatio
  positivity

theorem peierlsRatio_pos {Δ : ℕ} {p : ℝ} (hΔ : 1 ≤ Δ) (hp : 0 < p) : 0 < peierlsRatio Δ p := by
  have hΔ' : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  unfold peierlsRatio
  positivity

@[simp]
theorem peierlsRatio_zero (Δ : ℕ) : peierlsRatio Δ 0 = 0 := by
  simp [peierlsRatio]

/-- For `Δ ≥ 1` and `p ≥ 0`, `peierlsRatio Δ p < 1` if and only if `p < peierlsThreshold Δ`. -/
theorem peierlsRatio_lt_one_iff {Δ : ℕ} {p : ℝ} (hΔ : 1 ≤ Δ) (hp0 : 0 ≤ p) :
    peierlsRatio Δ p < 1 ↔ p < peierlsThreshold Δ := by
  have hΔ' : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 < 2 * Real.exp 1 * (Δ : ℝ) := by positivity
  constructor
  · intro hr
    unfold peierlsRatio at hr
    have hsq : (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ 2 < 1 ^ 2 := by
      nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg p)]
    rw [mul_pow, Real.sq_sqrt hp0, one_pow] at hsq
    unfold peierlsThreshold
    rw [inv_eq_one_div, lt_div_iff₀ (pow_pos hc 2)]
    linarith
  · exact two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq hΔ hp0

@[simp]
theorem peierlsBlockFail_zero (V : ℝ) (Δ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    peierlsBlockFail V Δ d 0 = 0 := by
  unfold peierlsBlockFail
  rw [peierlsRatio_zero, zero_pow (by omega : d ≠ 0), mul_zero, zero_div]

theorem peierlsBlockFail_nonneg {V p : ℝ} {Δ d : ℕ} (hV : 0 ≤ V) (hΔ : 1 ≤ Δ) (hp0 : 0 ≤ p)
    (hp : p < peierlsThreshold Δ) : 0 ≤ peierlsBlockFail V Δ d p := by
  have hΔ' : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : peierlsRatio Δ p < 1 := (peierlsRatio_lt_one_iff hΔ hp0).mpr hp
  have hsub : 0 < 1 - peierlsRatio Δ p := sub_pos.mpr hr1
  unfold peierlsBlockFail
  exact div_nonneg
    (mul_nonneg (div_nonneg hV (by positivity)) (pow_nonneg (peierlsRatio_nonneg Δ p) d))
    hsub.le

theorem peierlsBlockFail_mono_vol {V₁ V₂ p : ℝ} {Δ d : ℕ} (hV : V₁ ≤ V₂) (hΔ : 1 ≤ Δ)
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold Δ) :
    peierlsBlockFail V₁ Δ d p ≤ peierlsBlockFail V₂ Δ d p := by
  have hΔ' : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : peierlsRatio Δ p < 1 := (peierlsRatio_lt_one_iff hΔ hp0).mpr hp
  have hsub : 0 < 1 - peierlsRatio Δ p := sub_pos.mpr hr1
  unfold peierlsBlockFail
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hV (by positivity))
      (pow_nonneg (peierlsRatio_nonneg Δ p) d))
    hsub.le

theorem peierlsBlockFail_antitone_dist {V p : ℝ} {Δ d₁ d₂ : ℕ} (hV : 0 ≤ V) (hΔ : 1 ≤ Δ)
    (hd : d₁ ≤ d₂) (hp0 : 0 ≤ p) (hp : p < peierlsThreshold Δ) :
    peierlsBlockFail V Δ d₂ p ≤ peierlsBlockFail V Δ d₁ p := by
  have hΔ' : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : peierlsRatio Δ p < 1 := (peierlsRatio_lt_one_iff hΔ hp0).mpr hp
  have hsub : 0 < 1 - peierlsRatio Δ p := sub_pos.mpr hr1
  unfold peierlsBlockFail
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (peierlsRatio_nonneg Δ p) hr1.le hd)
      (div_nonneg hV (by positivity)))
    hsub.le

/-- **Logarithmic distance sufficiency for Peierls suppression**: below `p < (2 * e * Δ)⁻²`,
any distance `d ≥ log (V / (e * Δ * (1 - r) * δ)) / log (1 / r)` achieves
`peierlsBlockFail V Δ d p ≤ δ`. -/
theorem peierlsBlockFail_le_of_dist_ge {V p δ : ℝ} {Δ d : ℕ}
    (hV : 0 < V) (hΔ : 1 ≤ Δ) (hp0 : 0 < p) (hp : p < peierlsThreshold Δ) (hδ : 0 < δ)
    (hd : Real.log (V / (Real.exp 1 * (Δ : ℝ) * (1 - peierlsRatio Δ p) * δ)) /
        Real.log (1 / peierlsRatio Δ p) ≤ (d : ℝ)) :
    peierlsBlockFail V Δ d p ≤ δ := by
  set r : ℝ := peierlsRatio Δ p
  have hΔ' : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr0 : 0 < r := peierlsRatio_pos hΔ hp0
  have hr1 : r < 1 := (peierlsRatio_lt_one_iff hΔ hp0.le).mpr hp
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden : 0 < Real.exp 1 * (Δ : ℝ) * (1 - r) := by positivity
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have hlog_inv : Real.log (1 / r) = -Real.log r := by
    rw [one_div, Real.log_inv]
  have hlog_inv_pos : 0 < Real.log (1 / r) := by linarith
  have hmul : Real.log (V / (Real.exp 1 * (Δ : ℝ) * (1 - r) * δ)) ≤
      (d : ℝ) * Real.log (1 / r) := (div_le_iff₀ hlog_inv_pos).mp hd
  have hpow_log : Real.log (r ^ d) ≤ Real.log (Real.exp 1 * (Δ : ℝ) * (1 - r) * δ / V) := by
    rw [Real.log_pow]
    have hinv_eq :
        Real.log (Real.exp 1 * (Δ : ℝ) * (1 - r) * δ / V) =
          -Real.log (V / (Real.exp 1 * (Δ : ℝ) * (1 - r) * δ)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv_eq]
    rw [hlog_inv] at hmul
    linarith
  have hpow_le : r ^ d ≤ Real.exp 1 * (Δ : ℝ) * (1 - r) * δ / V :=
    (Real.log_le_log_iff (pow_pos hr0 d) (by positivity)).mp hpow_log
  unfold peierlsBlockFail
  have hrew : V / (Real.exp 1 * (Δ : ℝ)) * r ^ d / (1 - r) =
      (V / (Real.exp 1 * (Δ : ℝ) * (1 - r))) * r ^ d := by
    field_simp [hΔ'.ne', (Real.exp_ne_zero 1), h1r.ne']
  rw [hrew]
  calc (V / (Real.exp 1 * (Δ : ℝ) * (1 - r))) * r ^ d
      ≤ (V / (Real.exp 1 * (Δ : ℝ) * (1 - r))) * (Real.exp 1 * (Δ : ℝ) * (1 - r) * δ / V) :=
        mul_le_mul_of_nonneg_left hpow_le (div_nonneg hV.le hden.le)
    _ = δ := by field_simp [hV.ne', hΔ'.ne', (Real.exp_ne_zero 1), h1r.ne']

/-- Elementary quantitative logarithm-vs-power bound: for all `x > 0` and `η > 0`,
`Real.log x ≤ x ^ η / η`. -/
theorem log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hη, mul_comm]
  linarith

/-- If a natural-number sequence `n m → ∞` and `α > 0`, then `(n m : ℝ) ^ α → ∞`. -/
theorem tendsto_rpow_atTop_of_tendsto_nat {n : ℕ → ℕ} {α : ℝ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (hα : 0 < α) :
    Filter.Tendsto (fun m : ℕ => (n m : ℝ) ^ α) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set b : ℝ := max B 1
  have hb0 : 0 < b := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hNat := Filter.tendsto_atTop_atTop.mp hn ⌈b ^ (1 / α)⌉₊
  obtain ⟨M, hM⟩ := hNat
  refine ⟨M, fun m hm => ?_⟩
  have hnm : b ^ (1 / α) ≤ (n m : ℝ) :=
    (Nat.le_ceil (b ^ (1 / α))).trans (by exact_mod_cast hM m hm)
  calc B ≤ b := le_max_left B 1
    _ = (b ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul hb0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    _ ≤ (n m : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hb0.le _) hnm hα.le

/-- **Polynomial distance implies super-logarithmic distance growth**: if `n m → ∞` and
`c_d * (n m : ℝ) ^ α ≤ (d m : ℝ)` with `c_d > 0` and `α > 0` (such as `α = 1 / 2` for
Tillich–Zémor hypergraph product codes), then `(d m : ℝ) / Real.log ((n m : ℝ) + 2) → ∞`. -/
theorem tendsto_div_log_of_rpow_le {n d : ℕ → ℕ} {c_d α : ℝ}
    (hc_d : 0 < c_d) (hα : 0 < α)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hd : ∀ m, c_d * (n m : ℝ) ^ α ≤ (d m : ℝ)) :
    Filter.Tendsto (fun m : ℕ => (d m : ℝ) / Real.log ((n m : ℝ) + 2))
      Filter.atTop Filter.atTop := by
  have hα2 : 0 < α / 2 := half_pos hα
  set K : ℝ := c_d * (α / 2) / (3 : ℝ) ^ (α / 2)
  have hK : 0 < K := by positivity
  have hrpow : Filter.Tendsto (fun m : ℕ => (n m : ℝ) ^ (α / 2)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop_of_tendsto_nat hn hα2
  have hlower :
      Filter.Tendsto (fun m : ℕ => K * (n m : ℝ) ^ (α / 2)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hK hrpow
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlower
  filter_upwards [Filter.tendsto_atTop.mp hn 1] with m hm
  have hnm1 : (1 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hm
  have hnm0 : (0 : ℝ) < (n m : ℝ) := lt_of_lt_of_le one_pos hnm1
  have hn2_pos : (0 : ℝ) < (n m : ℝ) + 2 := by linarith
  have hlog_pos : 0 < Real.log ((n m : ℝ) + 2) := Real.log_pos (by linarith)
  have hn2_le : (n m : ℝ) + 2 ≤ 3 * (n m : ℝ) := by linarith
  have hlog_le : Real.log ((n m : ℝ) + 2) ≤ (3 : ℝ) ^ (α / 2) * (n m : ℝ) ^ (α / 2) / (α / 2) := by
    calc Real.log ((n m : ℝ) + 2)
        ≤ ((n m : ℝ) + 2) ^ (α / 2) / (α / 2) := log_le_rpow_div hn2_pos hα2
      _ ≤ (3 * (n m : ℝ)) ^ (α / 2) / (α / 2) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hn2_pos.le hn2_le hα2.le) hα2.le
      _ = (3 : ℝ) ^ (α / 2) * (n m : ℝ) ^ (α / 2) / (α / 2) := by
          rw [Real.mul_rpow (by norm_num) hnm0.le]
  have hsplit : (n m : ℝ) ^ α = (n m : ℝ) ^ (α / 2) * (n m : ℝ) ^ (α / 2) := by
    rw [← Real.rpow_add hnm0, add_halves]
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (α / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [le_div_iff₀ hlog_pos]
  calc K * (n m : ℝ) ^ (α / 2) * Real.log ((n m : ℝ) + 2)
      ≤ K * (n m : ℝ) ^ (α / 2) * ((3 : ℝ) ^ (α / 2) * (n m : ℝ) ^ (α / 2) / (α / 2)) :=
        mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hK.le (Real.rpow_nonneg hnm0.le _))
    _ = c_d * ((n m : ℝ) ^ (α / 2) * (n m : ℝ) ^ (α / 2)) := by
        dsimp only [K]
        field_simp [h3pow_pos.ne', hα2.ne']
    _ = c_d * (n m : ℝ) ^ α := by rw [hsplit]
    _ ≤ (d m : ℝ) := hd m

/-- **Polynomial-times-exponential suppression from super-logarithmic distance**: if `0 < n m`,
`d m / Real.log (n m + 2) → ∞`, `0 ≤ r < 1`, and `0 ≤ C`, then for every real exponent `β : ℝ`,
`C * (n m : ℝ) ^ β * r ^ (d m) → 0` as `m → ∞`. -/
theorem tendsto_rpow_mul_pow_zero_of_superlog {n d : ℕ → ℕ} {C β r : ℝ}
    (hn_pos : ∀ m, 0 < n m)
    (hd : Filter.Tendsto (fun m : ℕ => (d m : ℝ) / Real.log ((n m : ℝ) + 2))
      Filter.atTop Filter.atTop)
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun m : ℕ => C * (n m : ℝ) ^ β * r ^ (d m)) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hd (1 / Real.log 2)] with m hm
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_ge : Real.log 2 ≤ Real.log ((n m : ℝ) + 2) :=
      Real.log_le_log two_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n m)])
    have hlog_pos : 0 < Real.log ((n m : ℝ) + 2) := lt_of_lt_of_le hlog2 hlog_ge
    have hd1_real : (1 : ℝ) ≤ (d m : ℝ) := by
      have h1 := (le_div_iff₀ hlog_pos).mp hm
      calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (1 / Real.log 2) * Real.log ((n m : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
        _ ≤ (d m : ℝ) := h1
    have hd_ne : d m ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hd1_real
      linarith
    simp [zero_pow hd_ne]
  · set L : ℝ := -Real.log r
    have hL : 0 < L := neg_pos.mpr (Real.log_neg hr_pos hr1)
    set β' : ℝ := max β 0
    have hβ'0 : 0 ≤ β' := le_max_right β 0
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlin : Filter.Tendsto
        (fun m : ℕ => Real.log 2 * (L * ((d m : ℝ) / Real.log ((n m : ℝ) + 2)) - β'))
        Filter.atTop Filter.atTop := by
      have h1 := Filter.Tendsto.const_mul_atTop hL hd
      have h2 := Filter.Tendsto.atTop_add h1 (tendsto_const_nhds (x := -β'))
      have h3 := Filter.Tendsto.const_mul_atTop hlog2 h2
      simpa [sub_eq_add_neg] using h3
    have hexp_zero : Filter.Tendsto
        (fun m : ℕ =>
          C * Real.exp (-(Real.log 2 * (L * ((d m : ℝ) / Real.log ((n m : ℝ) + 2)) - β'))))
        Filter.atTop (nhds 0) := by
      have hneg := Filter.tendsto_neg_atTop_atBot.comp hlin
      have he := Real.tendsto_exp_atBot.comp hneg
      simpa using he.const_mul C
    refine squeeze_zero' ?_ ?_ hexp_zero
    · exact Filter.Eventually.of_forall fun m =>
        mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) β))
          (pow_nonneg hr_pos.le _)
    · filter_upwards [Filter.tendsto_atTop.mp hd (β' / L)] with m hm
      have hnm1 : (1 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hn_pos m
      have hnm0 : (0 : ℝ) < (n m : ℝ) := lt_of_lt_of_le one_pos hnm1
      have hn2_pos : (0 : ℝ) < (n m : ℝ) + 2 := by linarith
      have hlog_ge : Real.log 2 ≤ Real.log ((n m : ℝ) + 2) :=
        Real.log_le_log two_pos (by linarith)
      have hlog_pos : 0 < Real.log ((n m : ℝ) + 2) := lt_of_lt_of_le hlog2 hlog_ge
      have hq_nonneg : 0 ≤ L * ((d m : ℝ) / Real.log ((n m : ℝ) + 2)) - β' := by
        have := (div_le_iff₀ hL).mp hm
        linarith
      have hpow_le : (n m : ℝ) ^ β ≤ Real.exp (β' * Real.log ((n m : ℝ) + 2)) := by
        calc (n m : ℝ) ^ β
            ≤ (n m : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hnm1 (le_max_left β 0)
          _ ≤ ((n m : ℝ) + 2) ^ β' :=
              Real.rpow_le_rpow hnm0.le (by linarith) hβ'0
          _ = Real.exp (Real.log ((n m : ℝ) + 2) * β') := Real.rpow_def_of_pos hn2_pos β'
          _ = Real.exp (β' * Real.log ((n m : ℝ) + 2)) := by rw [mul_comm]
      have hrpow_eq : r ^ (d m) = Real.exp (-(L * (d m : ℝ))) := by
        rw [← Real.rpow_natCast r (d m), Real.rpow_def_of_pos hr_pos]
        congr 1
        dsimp only [L]
        ring
      have hprod_eq :
          Real.exp (β' * Real.log ((n m : ℝ) + 2)) * Real.exp (-(L * (d m : ℝ))) =
            Real.exp (-(Real.log ((n m : ℝ) + 2) *
              (L * ((d m : ℝ) / Real.log ((n m : ℝ) + 2)) - β'))) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hlog_pos.ne']
        ring
      have hexp_mono :
          Real.exp (-(Real.log ((n m : ℝ) + 2) *
              (L * ((d m : ℝ) / Real.log ((n m : ℝ) + 2)) - β'))) ≤
            Real.exp (-(Real.log 2 *
              (L * ((d m : ℝ) / Real.log ((n m : ℝ) + 2)) - β'))) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        exact mul_le_mul_of_nonneg_right hlog_ge hq_nonneg
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      calc (n m : ℝ) ^ β * r ^ (d m)
          ≤ Real.exp (β' * Real.log ((n m : ℝ) + 2)) * Real.exp (-(L * (d m : ℝ))) := by
            rw [← hrpow_eq]
            exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hr_pos.le _)
        _ = Real.exp (-(Real.log ((n m : ℝ) + 2) *
              (L * ((d m : ℝ) / Real.log ((n m : ℝ) + 2)) - β'))) := hprod_eq
        _ ≤ Real.exp (-(Real.log 2 *
              (L * ((d m : ℝ) / Real.log ((n m : ℝ) + 2)) - β'))) := hexp_mono

end PeierlsAndAsymptotics

/-! ## Section 2: Constant-rate, bounded-LDPC, growing-distance families & spatial overhead -/

/-- A **constant-rate, bounded-LDPC, growing-distance code family**
(Gottesman `1310.2984v3`, Sections 2–5): a sequence of `(r, c)`-LDPC binary distance/decoding
problems indexed by `m : ℕ` with:
* block length `n m`, encoded logical qubits `k m`, and effective distance `d m`;
* uniform `(r, c)`-LDPC row/column weights giving a uniform adjacency-graph degree bound `Δ ≥ 1`;
* linear fault-location volume `|ι m| ≤ C_v * n m` per block-round;
* constant encoding rate `R * n m ≤ k m` (`R > 0`);
* super-logarithmic distance growth `d m / log (n m + 2) → ∞` (automatically satisfied by any
  polynomial distance `d m ≥ c_d * (n m)^α`, `α > 0`, via `GoodLDPCFamily.ofPolyDist`);
* unbounded logical capacity `k m → ∞` and controlled jump ratio `n (m + 1) ≤ γ * n m`. -/
structure GoodLDPCFamily where
  /-- Parity-check (constraint / detector) index type at family index `m`. -/
  Con : ℕ → Type
  /-- Logical-observable index type at family index `m`. -/
  Obs : ℕ → Type
  /-- Fault-location / qubit coordinate index type at family index `m`. -/
  ι : ℕ → Type
  /-- Finiteness of `Con m`. -/
  instFintypeCon : ∀ m, Fintype (Con m)
  /-- Finiteness of `Obs m`. -/
  instFintypeObs : ∀ m, Fintype (Obs m)
  /-- Finiteness of `ι m`. -/
  instFintypeIota : ∀ m, Fintype (ι m)
  /-- Decidable equality on `ι m`. -/
  instDecEqIota : ∀ m, DecidableEq (ι m)
  /-- Binary linear distance problem at family index `m`. -/
  problem : ∀ m, @DistProblem (Con m) (Obs m) (ι m)
    (instFintypeCon m) (instFintypeObs m) (instFintypeIota m)
  /-- Physical qubits per code block. -/
  n : ℕ → ℕ
  /-- Encoded logical qubits per code block. -/
  k : ℕ → ℕ
  /-- Effective distance per code block. -/
  d : ℕ → ℕ
  /-- Uniform LDPC row-weight bound `r`. -/
  r : ℕ
  /-- Uniform LDPC column-weight bound `c`. -/
  c : ℕ
  /-- Every parity check has weight at most `r`. -/
  hrow : ∀ m j, @hammingNorm (ι m) (fun _ => F2) (instFintypeIota m) _ _ ((problem m).H.row j) ≤ r
  /-- Every coordinate participates in at most `c` parity checks. -/
  hcol : ∀ m v, @hammingNorm (Con m) (fun _ => F2) (instFintypeCon m) _ _ ((problem m).H.col v) ≤ c
  /-- Uniform adjacency-graph maximum degree bound `Δ`. -/
  Δ : ℕ
  /-- Positivity of the degree bound (`1 ≤ Δ`). -/
  hΔ_pos : 1 ≤ Δ
  /-- The LDPC degree bound `(r - 1) * c` is at most `Δ`. -/
  hrc_le : (r - 1) * c ≤ Δ
  /-- Per-qubit fault-location multiplier `C_v > 0` (`C_v = 1` for code capacity). -/
  C_v : ℝ
  /-- Positivity of `C_v`. -/
  hCv_pos : 0 < C_v
  /-- Number of fault locations in one block-round is at most `C_v * n m`. -/
  card_le : ∀ m, (@Fintype.card (ι m) (instFintypeIota m) : ℝ) ≤ C_v * (n m : ℝ)
  /-- The distance problem at index `m` has distance at least `d m`. -/
  dist_ge : ∀ m, @DistProblem.DistGE (Con m) (Obs m) (ι m)
    (instFintypeCon m) (instFintypeObs m) (instFintypeIota m) (problem m) (d m)
  /-- Every block has distance at least `1`. -/
  hd_pos : ∀ m, 1 ≤ d m
  /-- Asymptotic constant encoding rate `R > 0`. -/
  R : ℝ
  /-- Positivity of the rate `R`. -/
  hR_pos : 0 < R
  /-- Every block encodes at least one logical qubit. -/
  hk_pos : ∀ m, 0 < k m
  /-- Encoded logical qubits never exceed physical qubits. -/
  hk_le_n : ∀ m, k m ≤ n m
  /-- Constant rate lower bound: `R * n m ≤ k m` for all `m`. -/
  rate_ge : ∀ m, R * (n m : ℝ) ≤ (k m : ℝ)
  /-- Super-logarithmic distance growth: `d m / log (n m + 2) → ∞`. -/
  d_growth : Filter.Tendsto (fun m : ℕ => (d m : ℝ) / Real.log ((n m : ℝ) + 2))
    Filter.atTop Filter.atTop
  /-- Unbounded logical capacity `k m → ∞`. -/
  k_tendsto : Filter.Tendsto k Filter.atTop Filter.atTop
  /-- Controlled block-size jump ratio `γ ≥ 1`. -/
  γ : ℝ
  /-- `1 ≤ γ`. -/
  hγ_ge : 1 ≤ γ
  /-- Consecutive block sizes grow by at most a factor `γ`: `n (m + 1) ≤ γ * n m`. -/
  jump_le : ∀ m, (n (m + 1) : ℝ) ≤ γ * (n m : ℝ)

instance instGoodLDPCFamilyFintypeCon (F : GoodLDPCFamily) (m : ℕ) : Fintype (F.Con m) :=
  F.instFintypeCon m

instance instGoodLDPCFamilyFintypeObs (F : GoodLDPCFamily) (m : ℕ) : Fintype (F.Obs m) :=
  F.instFintypeObs m

instance instGoodLDPCFamilyFintypeIota (F : GoodLDPCFamily) (m : ℕ) : Fintype (F.ι m) :=
  F.instFintypeIota m

instance instGoodLDPCFamilyDecEqIota (F : GoodLDPCFamily) (m : ℕ) : DecidableEq (F.ι m) :=
  F.instDecEqIota m

namespace GoodLDPCFamily

/-- Convenience constructor building a `GoodLDPCFamily` from **polynomial distance growth**
`c_d * (n m : ℝ) ^ α ≤ d m` (`c_d > 0`, `α > 0`, e.g., `α = 1 / 2` for hypergraph products),
automatically deriving super-logarithmic distance growth `d_growth`. -/
def ofPolyDist
    (Con Obs ι : ℕ → Type)
    [instCon : ∀ m, Fintype (Con m)] [instObs : ∀ m, Fintype (Obs m)]
    [instIota : ∀ m, Fintype (ι m)] [instDec : ∀ m, DecidableEq (ι m)]
    (problem : ∀ m, DistProblem (Con m) (Obs m) (ι m))
    (n k d : ℕ → ℕ) (r c Δ : ℕ)
    (hrow : ∀ m j, hammingNorm ((problem m).H.row j) ≤ r)
    (hcol : ∀ m v, hammingNorm ((problem m).H.col v) ≤ c)
    (hΔ_pos : 1 ≤ Δ) (hrc_le : (r - 1) * c ≤ Δ)
    (C_v : ℝ) (hCv_pos : 0 < C_v) (card_le : ∀ m, (Fintype.card (ι m) : ℝ) ≤ C_v * (n m : ℝ))
    (dist_ge : ∀ m, (problem m).DistGE (d m)) (hd_pos : ∀ m, 1 ≤ d m)
    (R : ℝ) (hR_pos : 0 < R) (hk_pos : ∀ m, 0 < k m) (hk_le_n : ∀ m, k m ≤ n m)
    (rate_ge : ∀ m, R * (n m : ℝ) ≤ (k m : ℝ))
    (c_d α : ℝ) (hc_d : 0 < c_d) (hα : 0 < α)
    (hd_poly : ∀ m, c_d * (n m : ℝ) ^ α ≤ (d m : ℝ))
    (k_tendsto : Filter.Tendsto k Filter.atTop Filter.atTop)
    (γ : ℝ) (hγ_ge : 1 ≤ γ) (jump_le : ∀ m, (n (m + 1) : ℝ) ≤ γ * (n m : ℝ)) :
    GoodLDPCFamily where
  Con := Con
  Obs := Obs
  ι := ι
  instFintypeCon := instCon
  instFintypeObs := instObs
  instFintypeIota := instIota
  instDecEqIota := instDec
  problem := problem
  n := n
  k := k
  d := d
  r := r
  c := c
  hrow := hrow
  hcol := hcol
  Δ := Δ
  hΔ_pos := hΔ_pos
  hrc_le := hrc_le
  C_v := C_v
  hCv_pos := hCv_pos
  card_le := card_le
  dist_ge := dist_ge
  hd_pos := hd_pos
  R := R
  hR_pos := hR_pos
  hk_pos := hk_pos
  hk_le_n := hk_le_n
  rate_ge := rate_ge
  d_growth := tendsto_div_log_of_rpow_le hc_d hα
    (Filter.tendsto_atTop_mono hk_le_n k_tendsto) hd_poly
  k_tendsto := k_tendsto
  γ := γ
  hγ_ge := hγ_ge
  jump_le := jump_le

/-- Every block of `F` has at least one physical qubit. -/
theorem hn_pos (F : GoodLDPCFamily) (m : ℕ) : 0 < F.n m :=
  lt_of_lt_of_le (F.hk_pos m) (F.hk_le_n m)

/-- The block length `F.n m` tends to `∞`. -/
theorem n_tendsto (F : GoodLDPCFamily) : Filter.Tendsto F.n Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono F.hk_le_n F.k_tendsto

/-- The constant encoding rate satisfies `R ≤ 1`. -/
theorem rate_le_one (F : GoodLDPCFamily) : F.R ≤ 1 := by
  have h1 := F.rate_ge 0
  have h2 : (F.k 0 : ℝ) ≤ (F.n 0 : ℝ) := by exact_mod_cast F.hk_le_n 0
  have hn0 : (0 : ℝ) < (F.n 0 : ℝ) := Nat.cast_pos.mpr (F.hn_pos 0)
  nlinarith

/-- Per-block encoding overhead bound: `n m / k m ≤ 1 / R`. -/
theorem div_k_le_inv_rate (F : GoodLDPCFamily) (m : ℕ) :
    (F.n m : ℝ) / (F.k m : ℝ) ≤ 1 / F.R := by
  have hk0 : (0 : ℝ) < (F.k m : ℝ) := Nat.cast_pos.mpr (F.hk_pos m)
  rw [div_le_div_iff₀ hk0 F.hR_pos, one_mul, mul_comm]
  exact F.rate_ge m

/-- Uniform adjacency-graph degree bound `deg(v) ≤ F.Δ`, proved directly from the `(r, c)`-LDPC
weights via `DistProblem.degree_adjGraph_le`. -/
theorem degree_le (F : GoodLDPCFamily) (m : ℕ) (v : F.ι m) :
    ((F.problem m).adjGraph.neighborFinset v).card ≤ F.Δ :=
  ((F.problem m).degree_adjGraph_le (F.hrow m) (F.hcol m) v).trans F.hrc_le

/-! ### Gottesman `1310.2984` Multi-Block FT Architecture and Exact Spatial Overhead Bounds -/

/-- Number of LDPC code blocks `B = ⌈W / k m⌉₊` required to encode a logical circuit of width `W`
in code block `m` (Gottesman `1310.2984v3`, Section 5). -/
noncomputable def numBlocks (F : GoodLDPCFamily) (m W : ℕ) : ℕ :=
  ⌈(W : ℝ) / (F.k m : ℝ)⌉₊

/-- Total physical qubits `κ * ⌈W / k m⌉₊ * n m` in Gottesman's multi-block architecture, where
`κ ≥ 1` accounts for data blocks plus constant-factor ancilla/teleportation blocks (e.g., Knill
or Steane ancilla blocks and syndrome extraction ancillas). -/
noncomputable def physQubits (F : GoodLDPCFamily) (κ m W : ℕ) : ℕ :=
  κ * F.numBlocks m W * F.n m

/-- Per-block-round Peierls logical failure bound `blockFail m p` using `|ι m| ≤ C_v * n m`. -/
noncomputable def blockFail (F : GoodLDPCFamily) (m : ℕ) (p : ℝ) : ℝ :=
  peierlsBlockFail (F.C_v * (F.n m : ℝ)) F.Δ (F.d m) p

/-- Union-bound total failure probability `B * T * blockFail m p` across `B = ⌈W / k m⌉₊` blocks
and `T` logical time steps. -/
noncomputable def totalFail (F : GoodLDPCFamily) (m W T : ℕ) (p : ℝ) : ℝ :=
  (F.numBlocks m W : ℝ) * (T : ℝ) * F.blockFail m p

/-- The bad family of half-faulty connected clusters of size `≥ F.d m` on one block-round
`(F.problem m).adjGraph`. -/
noncomputable def blockBad (F : GoodLDPCFamily) (m : ℕ) : BadFamily (F.ι m) :=
  open Classical in
  BadFamily.halfBad ((F.problem m).adjGraph.connectedClustersGE (F.d m))

theorem numBlocks_pos (F : GoodLDPCFamily) (m : ℕ) {W : ℕ} (hW : 1 ≤ W) :
    1 ≤ F.numBlocks m W := by
  unfold numBlocks
  have hk0 : (0 : ℝ) < (F.k m : ℝ) := Nat.cast_pos.mpr (F.hk_pos m)
  have hW0 : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos hW0 hk0))

/-- Exact single-block count: encoding `W = k m` logical qubits uses exactly `1` block. -/
@[simp]
theorem numBlocks_self (F : GoodLDPCFamily) (m : ℕ) : F.numBlocks m (F.k m) = 1 := by
  have hk_ne : (F.k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F.hk_pos m).ne'
  simp [numBlocks, div_self hk_ne]

/-- General ceiling upper bound: `numBlocks m W ≤ W / k m + 1`. -/
theorem numBlocks_le_add_one (F : GoodLDPCFamily) (m W : ℕ) :
    (F.numBlocks m W : ℝ) ≤ (W : ℝ) / (F.k m : ℝ) + 1 :=
  (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg W) (Nat.cast_nonneg (F.k m)))).le

/-- When `k m ≤ W`, `⌈W / k m⌉₊ ≤ 2 * W / k m`. -/
theorem numBlocks_le_two_mul_div (F : GoodLDPCFamily) {m W : ℕ} (hkm : F.k m ≤ W) :
    (F.numBlocks m W : ℝ) ≤ 2 * (W : ℝ) / (F.k m : ℝ) := by
  have hk0 : (0 : ℝ) < (F.k m : ℝ) := Nat.cast_pos.mpr (F.hk_pos m)
  have hge1 : (1 : ℝ) ≤ (W : ℝ) / (F.k m : ℝ) :=
    (one_le_div hk0).mpr (by exact_mod_cast hkm)
  have h1 := F.numBlocks_le_add_one m W
  have h2 : (W : ℝ) / (F.k m : ℝ) + 1 ≤ 2 * ((W : ℝ) / (F.k m : ℝ)) := by linarith
  calc (F.numBlocks m W : ℝ)
      ≤ (W : ℝ) / (F.k m : ℝ) + 1 := h1
    _ ≤ 2 * ((W : ℝ) / (F.k m : ℝ)) := h2
    _ = 2 * (W : ℝ) / (F.k m : ℝ) := by ring

/-- **Tight Spatial Overhead Bound**: for any circuit width `W ≥ 1`,
`(physQubits κ m W : ℝ) / W ≤ (κ / R) * (1 + k m / W)`, approaching `κ / R = O(1)` as
`W / k m → ∞`. -/
theorem spatialOverhead_le_tight (F : GoodLDPCFamily) (κ m : ℕ) {W : ℕ} (hW : 1 ≤ W) :
    (F.physQubits κ m W : ℝ) / (W : ℝ) ≤
      ((κ : ℝ) / F.R) * (1 + (F.k m : ℝ) / (W : ℝ)) := by
  have hW0 : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < (F.k m : ℝ) := Nat.cast_pos.mpr (F.hk_pos m)
  have hceil := F.numBlocks_le_add_one m W
  have hrate := F.div_k_le_inv_rate m
  have hκ0 : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
  have hn0 : (0 : ℝ) ≤ (F.n m : ℝ) := Nat.cast_nonneg (F.n m)
  have hrew : ((W : ℝ) / (F.k m : ℝ) + 1) * (F.n m : ℝ) / (W : ℝ) =
      ((F.n m : ℝ) / (F.k m : ℝ)) * (1 + (F.k m : ℝ) / (W : ℝ)) := by
    field_simp [hW0.ne', hk0.ne']
  calc (F.physQubits κ m W : ℝ) / (W : ℝ)
      = (κ : ℝ) * ((F.numBlocks m W : ℝ) * (F.n m : ℝ) / (W : ℝ)) := by
          unfold physQubits
          push_cast
          ring
    _ ≤ (κ : ℝ) * (((W : ℝ) / (F.k m : ℝ) + 1) * (F.n m : ℝ) / (W : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hκ0
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hceil hn0) hW0.le
    _ = (κ : ℝ) * (((F.n m : ℝ) / (F.k m : ℝ)) * (1 + (F.k m : ℝ) / (W : ℝ))) := by
          rw [hrew]
    _ ≤ (κ : ℝ) * ((1 / F.R) * (1 + (F.k m : ℝ) / (W : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hκ0
          exact mul_le_mul_of_nonneg_right hrate (by positivity)
    _ = ((κ : ℝ) / F.R) * (1 + (F.k m : ℝ) / (W : ℝ)) := by ring

/-- **Exact `O(1)` Spatial Overhead Bound (`spatialOverhead_le`)**: whenever `k m ≤ W`,
`(physQubits κ m W : ℝ) / W ≤ 2 * κ / R`, completely independent of `W`, `T`, and `ε`. -/
theorem spatialOverhead_le (F : GoodLDPCFamily) (κ : ℕ) {m W : ℕ} (hkm : F.k m ≤ W) :
    (F.physQubits κ m W : ℝ) / (W : ℝ) ≤ 2 * (κ : ℝ) / F.R := by
  have hW : 1 ≤ W := le_trans (F.hk_pos m) hkm
  have hW0 : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : (F.k m : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW0).mpr (by exact_mod_cast hkm)
  calc (F.physQubits κ m W : ℝ) / (W : ℝ)
      ≤ ((κ : ℝ) / F.R) * (1 + (F.k m : ℝ) / (W : ℝ)) := F.spatialOverhead_le_tight κ m hW
    _ ≤ ((κ : ℝ) / F.R) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Nat.cast_nonneg κ) F.hR_pos.le)
    _ = 2 * (κ : ℝ) / F.R := by ring

/-- Multiplication form of `spatialOverhead_le`: whenever `k m ≤ W`,
`(physQubits κ m W : ℝ) ≤ (2 * κ / R) * W`. -/
theorem physQubits_le (F : GoodLDPCFamily) (κ : ℕ) {m W : ℕ} (hkm : F.k m ≤ W) :
    (F.physQubits κ m W : ℝ) ≤ (2 * (κ : ℝ) / F.R) * (W : ℝ) := by
  have hW0 : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (F.hk_pos m) hkm)
  exact (div_le_iff₀ hW0).mp (F.spatialOverhead_le κ hkm)

/-- **Exact single-block spatial overhead**: at `W = k m`, `physQubits / k m ≤ κ / R`. -/
theorem spatialOverhead_singleBlock (F : GoodLDPCFamily) (κ m : ℕ) :
    (F.physQubits κ m (F.k m) : ℝ) / (F.k m : ℝ) ≤ (κ : ℝ) / F.R := by
  unfold physQubits
  rw [F.numBlocks_self m, mul_one]
  push_cast
  have hrate := F.div_k_le_inv_rate m
  calc (κ : ℝ) * (F.n m : ℝ) / (F.k m : ℝ)
      = (κ : ℝ) * ((F.n m : ℝ) / (F.k m : ℝ)) := by ring
    _ ≤ (κ : ℝ) * (1 / F.R) := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg κ)
    _ = (κ : ℝ) / F.R := by ring

/-! ## Section 3: Peierls decoding, Composable FT `B × T`-stage TV bounds, and Gottesman's Main
Theorem -/

/-- **Single-block Peierls decoding bound** (directly from `Peierls.lean`):
for any cluster-halving decoder `dec` of `F.problem m` and any local stochastic noise `w` of
uniform rate `0 ≤ p < peierlsThreshold F.Δ`, the logical decoding failure probability is at most
`F.blockFail m p`. -/
theorem prob_logicalFail_le (F : GoodLDPCFamily) (m : ℕ)
    {dec : Decoder (F.problem m)} (hdec : dec.IsClusterHalving)
    {w : Finset (F.ι m) → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    ∑ Φ with (F.problem m).L *ᵥ (F2.indicator Φ + dec.decode ((F.problem m).H *ᵥ F2.indicator Φ)) ≠
        0, w Φ ≤
      F.blockFail m p := by
  have hr : peierlsRatio F.Δ p < 1 := (peierlsRatio_lt_one_iff F.hΔ_pos hp0).mpr hp
  have hpeierls := hdec.prob_logicalFail_le (F.degree_le m) F.hΔ_pos (F.dist_ge m) (F.hd_pos m)
    hw hr
  exact hpeierls.trans (peierlsBlockFail_mono_vol (F.card_le m) F.hΔ_pos hp0 hp)

/-- Minimum-weight decoder specialization of `GoodLDPCFamily.prob_logicalFail_le`. -/
theorem prob_logicalFail_le_minWeight (F : GoodLDPCFamily) (m : ℕ)
    {w : Finset (F.ι m) → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    ∑ Φ with (F.problem m).L *ᵥ
        (F2.indicator Φ + (F.problem m).minWeightDecoder.decode ((F.problem m).H *ᵥ F2.indicator Φ))
        ≠ 0, w Φ ≤
      F.blockFail m p :=
  F.prob_logicalFail_le m ((F.problem m).isMinWeight_minWeightDecoder).isClusterHalving hw hp0 hp

/-- Weight-enumerator bound for one block-round bad family `F.blockBad m`, proved directly from
`ComposableFT.enumerator_halfBad_connectedClustersGE_le` (`ThresholdTheorem.lean`). -/
theorem enumerator_blockBad_le (F : GoodLDPCFamily) (m : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    (F.blockBad m).enumerator (fun _ => p) ≤ F.blockFail m p := by
  let : DecidablePred (F.problem m).adjGraph.IsConnectedFinset :=
    Classical.decPred _
  unfold blockBad blockFail
  exact (ComposableFT.enumerator_halfBad_connectedClustersGE_le (F.problem m).adjGraph
    (F.degree_le m) F.hΔ_pos (F.hd_pos m) hp0 hp).trans
    (peierlsBlockFail_mono_vol (F.card_le m) F.hΔ_pos hp0 hp)

/-- **Multi-block `B × T`-stage Composable FT TV Bound** (via `FaultTolerant.comp_union` from
`ThresholdTheorem.lean`): any protocol on `B * T` block-rounds (`B = numBlocks m W`) that
agrees with `liftIdeal ideal` whenever every block-round avoids `F.blockBad m` is `FaultTolerant`
with respect to `unionStageBad` and achieves total variation distance at most `F.totalFail m W T p`
under any local stochastic fault distribution of uniform rate `0 ≤ p < peierlsThreshold F.Δ`. -/
theorem multiBlock_faultTolerant_tv_le (F : GoodLDPCFamily) (m W T : ℕ)
    {Out : Type*} [Fintype Out]
    {runComposed : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) →
      ComposableFT.OptionOutLaw Out}
    {ideal : Out → ℝ}
    (hstages : ∀ E,
      (∀ k : Fin (F.numBlocks m W * T),
        (F.blockBad m).Avoiding (ComposableFT.restrictStage k E)) →
      runComposed E = ComposableFT.liftIdeal ideal)
    (hrun : ∀ E, IsProbDist (runComposed E)) (hideal : IsProbDist ideal)
    {w : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    ComposableFT.FaultTolerant runComposed ideal
        (ComposableFT.unionStageBad (fun _ : Fin (F.numBlocks m W * T) => F.blockBad m)) ∧
      ComposableFT.tvDist (ComposableFT.mixedLaw w runComposed) (ComposableFT.liftIdeal ideal) ≤
        F.totalFail m W T p := by
  have hcomp := ComposableFT.FaultTolerant.comp_union
    (fun _ : Fin (F.numBlocks m W * T) => F.blockBad m) hstages hrun hideal hw
  refine ⟨hcomp.1, hcomp.2.trans ?_⟩
  calc ∑ _k : Fin (F.numBlocks m W * T), (F.blockBad m).enumerator (fun _ => p)
      ≤ ∑ _k : Fin (F.numBlocks m W * T), F.blockFail m p :=
        Finset.sum_le_sum fun _ _ => F.enumerator_blockBad_le m hp0 hp
    _ = ((F.numBlocks m W * T : ℕ) : ℝ) * F.blockFail m p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = F.totalFail m W T p := by
        unfold totalFail
        push_cast
        rfl

/-- **Explicit Markov-kernel `B × T`-stage Sequential Composition Bound** (via
`ComposableFT.composeStages_tv_le`): composing `B * T` fault-tolerant block-round stochastic
kernels each tolerant to `F.blockBad m` yields a protocol whose TV distance to the ideal
composition is at most `F.totalFail m W T p`. -/
theorem multiBlock_composeStages_tv_le (F : GoodLDPCFamily) (m W T : ℕ)
    {S : Fin (F.numBlocks m W * T + 1) → Type*} [∀ i, Fintype (S i)]
    {K : ∀ k : Fin (F.numBlocks m W * T), Finset (F.ι m) → S k.castSucc →
      ComposableFT.OptionOutLaw (S k.succ)}
    {K_id : ∀ k : Fin (F.numBlocks m W * T), S k.castSucc → S k.succ → ℝ}
    {init : S 0 → ℝ}
    (hinit : IsProbDist init)
    (hK : ∀ k E s, IsProbDist (K k E s)) (hKid : ∀ k s, IsProbDist (K_id k s))
    (hFT : ∀ k s, ComposableFT.FaultTolerant (fun E_k => K k E_k s) (K_id k s) (F.blockBad m))
    {w : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    ComposableFT.FaultTolerant (ComposableFT.composeStages K init)
        (ComposableFT.composeIdeal K_id init)
        (ComposableFT.unionStageBad (fun _ : Fin (F.numBlocks m W * T) => F.blockBad m)) ∧
      ComposableFT.tvDist
          (ComposableFT.mixedLaw w (ComposableFT.composeStages K init))
          (ComposableFT.liftIdeal (ComposableFT.composeIdeal K_id init)) ≤
        F.totalFail m W T p :=
  F.multiBlock_faultTolerant_tv_le m W T
    (ComposableFT.composeStages_eq_liftIdeal hFT)
    (ComposableFT.isProbDist_composeStages hinit hK)
    (ComposableFT.isProbDist_composeIdeal hinit hKid) hw hp0 hp

/-- **End-to-end `QICLean.Circuit` block TV bridge**: if block `m` of `F` is realized by an actual
flat stabilizer circuit `c`, detector data `δ`, and fault model `Λ` with `dem c δ Λ = F.problem m`,
then `ComposableFT.qicCircuit_decoded_tv_le_of_ldpc` bounds the decoded `QICLean.Circuit` TV
distance directly by `F.blockFail m p`. -/
theorem qicCircuit_block_tv_le (F : GoodLDPCFamily) (m : ℕ)
    {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq (F.Con m)] [DecidableEq (F.Obs m)]
    (c : FlatCircuit Q) (δ : DetectorData c (F.Con m) (F.Obs m)) (Λ : FaultModel c)
    (hMech : Λ.Mech = F.ι m)
    (hdem : ∀ v : Λ.Mech, ((dem c δ Λ).adjGraph.neighborFinset v).card ≤ F.Δ)
    (hd : (dem c δ Λ).DistGE (F.d m))
    {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : F.Con m → F2) (o₀ : F.Obs m → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    ComposableFT.tvDist (ComposableFT.mixedDecodedOutLaw c δ Λ dec d₀ ρ w)
        (ComposableFT.liftIdeal (ComposableFT.delta o₀)) ≤
      F.blockFail m p := by
  have htv := ComposableFT.qicCircuit_decoded_tv_le_of_ldpc c δ Λ hdec hdem F.hΔ_pos hd
    (F.hd_pos m) ρ d₀ o₀ hdet hw hp0 hp
  have hcard : (Fintype.card Λ.Mech : ℝ) ≤ F.C_v * (F.n m : ℝ) := by
    have heq : Fintype.card Λ.Mech = Fintype.card (F.ι m) :=
      Fintype.card_congr (Equiv.cast hMech)
    rw [heq]
    exact F.card_le m
  exact htv.trans (peierlsBlockFail_mono_vol hcard F.hΔ_pos hp0 hp)

/-- **Maximal block-index selection lemma**: without requiring `F.k` to be monotone, because
`F.k → ∞`, for any lower threshold `M₀`, any `δ > 0`, and any circuit width `W` with
`k M₀ ≤ δ * W`, there exists an index `m ≥ M₀` such that `k m ≤ δ * W < k (m + 1)`. -/
theorem exists_max_index_le (F : GoodLDPCFamily) (M₀ : ℕ) {δ : ℝ} {W : ℕ}
    (hW : (F.k M₀ : ℝ) ≤ δ * (W : ℝ)) :
    ∃ m : ℕ, M₀ ≤ m ∧ (F.k m : ℝ) ≤ δ * (W : ℝ) ∧ δ * (W : ℝ) < (F.k (m + 1) : ℝ) := by
  classical
  obtain ⟨M₁, hM₁⟩ := Filter.tendsto_atTop_atTop.mp F.k_tendsto (⌈δ * (W : ℝ)⌉₊ + 1)
  have hM₁_gt : ∀ j : ℕ, M₁ ≤ j → δ * (W : ℝ) < (F.k j : ℝ) := by
    intro j hj
    have h1 : (⌈δ * (W : ℝ)⌉₊ + 1 : ℝ) ≤ (F.k j : ℝ) := by exact_mod_cast hM₁ j hj
    have h2 : δ * (W : ℝ) ≤ (⌈δ * (W : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hM0_lt : M₀ < M₁ := by
    by_contra hge
    push Not at hge
    linarith [hM₁_gt M₀ hge]
  set S : Finset ℕ := (Finset.range M₁).filter fun j => (F.k j : ℝ) ≤ δ * (W : ℝ)
  have hM0_mem : M₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM0_lt, hW⟩
  set m : ℕ := S.max' ⟨M₀, hM0_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨M₀, hM0_mem⟩
  have hM0_le : M₀ ≤ m := Finset.le_max' S M₀ hM0_mem
  have hkm_le : (F.k m : ℝ) ≤ δ * (W : ℝ) := (Finset.mem_filter.mp hm_mem).2
  have hkm1_gt : δ * (W : ℝ) < (F.k (m + 1) : ℝ) := by
    by_contra hle
    push Not at hle
    have hm1_lt : m + 1 < M₁ := by
      by_contra hge
      push Not at hge
      linarith [hM₁_gt (m + 1) hge]
    have hm1_mem : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, hle⟩
    have hm1_le : m + 1 ≤ m := Finset.le_max' S (m + 1) hm1_mem
    omega
  exact ⟨m, hM0_le, hkm_le, hkm1_gt⟩

/-- **Core parameterized Gottesman constant-overhead theorem**: for any overhead-slack parameter
`0 < δ ≤ 1`, ancilla multiplier `κ ≥ 1`, physical noise rate `0 ≤ p < peierlsThreshold F.Δ`,
polynomial depth bound `T ≤ A * W^β` (`0 ≤ A`, `0 ≤ β`), and target error `0 < ε`, there exists
a minimum circuit width `W₀ ≥ 1` such that for every `W ≥ W₀` and `T` with `T ≤ A * W^β`, there
exists a block index `m` achieving:
1. `(F.k m : ℝ) ≤ δ * (W : ℝ)` (in particular `F.k m ≤ W`),
2. `F.totalFail m W T p ≤ ε`, and
3. `(F.physQubits κ m W : ℝ) / (W : ℝ) ≤ (1 + δ) * ((κ : ℝ) / F.R)`. -/
theorem gottesman_overhead_threshold_of_delta (F : GoodLDPCFamily)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {κ : ℕ} {p A β ε : ℝ}
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧
      ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
        ∃ m : ℕ,
          (F.k m : ℝ) ≤ δ * (W : ℝ) ∧
          F.k m ≤ W ∧
          F.totalFail m W T p ≤ ε ∧
          (F.physQubits κ m W : ℝ) / (W : ℝ) ≤ (1 + δ) * ((κ : ℝ) / F.R) := by
  set r : ℝ := peierlsRatio F.Δ p
  have hr0 : 0 ≤ r := peierlsRatio_nonneg F.Δ p
  have hr1 : r < 1 := (peierlsRatio_lt_one_iff F.hΔ_pos hp0).mpr hp
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hΔ' : (0 : ℝ) < (F.Δ : ℝ) := Nat.cast_pos.mpr (by have := F.hΔ_pos; omega)
  have hCv_pos : 0 < F.C_v := F.hCv_pos
  have hR_pos : 0 < F.R := F.hR_pos
  have hγδ_pos : 0 < F.γ / δ := div_pos (lt_of_lt_of_le one_pos F.hγ_ge) hδ0
  set C_tot : ℝ :=
    (2 * A * F.C_v / (F.R * Real.exp 1 * (F.Δ : ℝ) * (1 - r))) * (F.γ / δ) ^ (β + 1)
  have hC_tot : 0 ≤ C_tot := by
    have h1 : 0 ≤ 2 * A * F.C_v / (F.R * Real.exp 1 * (F.Δ : ℝ) * (1 - r)) :=
      div_nonneg (by positivity) (by positivity)
    exact mul_nonneg h1 (Real.rpow_nonneg hγδ_pos.le _)
  have hlim : Filter.Tendsto (fun m : ℕ => C_tot * (F.n m : ℝ) ^ (β + 1) * r ^ (F.d m))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_pow_zero_of_superlog F.hn_pos F.d_growth hC_tot hr0 hr1
  have hev : ∀ᶠ m : ℕ in Filter.atTop, C_tot * (F.n m : ℝ) ^ (β + 1) * r ^ (F.d m) ≤ ε :=
    hlim (Iic_mem_nhds hε)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  set W₀ : ℕ := max 1 ⌈(F.k M₀ : ℝ) / δ⌉₊
  refine ⟨W₀, le_max_left _ _, fun W T hW hT => ?_⟩
  have hW1 : 1 ≤ W := le_trans (le_max_left _ _) hW
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWM0 : (F.k M₀ : ℝ) ≤ δ * (W : ℝ) := by
    have hceil : (F.k M₀ : ℝ) / δ ≤ (W : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hW)
    exact (div_le_iff₀ hδ0).mp hceil |> fun h => by linarith
  obtain ⟨m, hmM0, hkm_δW, hδW_lt⟩ := F.exists_max_index_le M₀ hWM0
  have hkm_W : F.k m ≤ W := by
    have hle : (F.k m : ℝ) ≤ (W : ℝ) := hkm_δW.trans (by nlinarith)
    exact_mod_cast hle
  have hk_pos : (0 : ℝ) < (F.k m : ℝ) := Nat.cast_pos.mpr (F.hk_pos m)
  have hn_pos : (0 : ℝ) < (F.n m : ℝ) := Nat.cast_pos.mpr (F.hn_pos m)
  -- Upper bound `W ≤ (γ / δ) * n m` using `δ * W < k (m + 1) ≤ n (m + 1) ≤ γ * n m`.
  have hW_le_nm : (W : ℝ) ≤ (F.γ / δ) * (F.n m : ℝ) := by
    have hk1_le : (F.k (m + 1) : ℝ) ≤ (F.n (m + 1) : ℝ) := by exact_mod_cast F.hk_le_n (m + 1)
    have hδW_le : δ * (W : ℝ) ≤ F.γ * (F.n m : ℝ) :=
      hδW_lt.le.trans (hk1_le.trans (F.jump_le m))
    calc (W : ℝ) = (δ * (W : ℝ)) / δ := by field_simp [hδ0.ne']
      _ ≤ (F.γ * (F.n m : ℝ)) / δ := div_le_div_of_nonneg_right hδW_le hδ0.le
      _ = (F.γ / δ) * (F.n m : ℝ) := by ring
  -- Bound `totalFail m W T p` by `C_tot * (n m) ^ (β + 1) * r ^ (d m) ≤ ε`.
  have hfail_le : F.totalFail m W T p ≤ ε := by
    have hB_le : (F.numBlocks m W : ℝ) ≤ 2 * (W : ℝ) / (F.k m : ℝ) :=
      F.numBlocks_le_two_mul_div hkm_W
    have hbf_nonneg : 0 ≤ F.blockFail m p :=
      peierlsBlockFail_nonneg (mul_nonneg F.hCv_pos.le hn_pos.le) F.hΔ_pos hp0 hp
    have hW_pow : (W : ℝ) * (W : ℝ) ^ β = (W : ℝ) ^ (β + 1) := by
      rw [Real.rpow_add hW_pos, Real.rpow_one, mul_comm]
    have hWpow_le : (W : ℝ) ^ (β + 1) ≤ (F.γ / δ) ^ (β + 1) * (F.n m : ℝ) ^ (β + 1) := by
      rw [← Real.mul_rpow hγδ_pos.le hn_pos.le]
      exact Real.rpow_le_rpow hW_pos.le hW_le_nm (by linarith)
    have hcoef_nonneg : 0 ≤ 2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r)) :=
      div_nonneg (by positivity) (by positivity)
    have hbf_rew :
        (2 * (W : ℝ) / (F.k m : ℝ)) * (A * (W : ℝ) ^ β) * F.blockFail m p =
          (2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r))) *
            ((F.n m : ℝ) / (F.k m : ℝ)) * ((W : ℝ) * (W : ℝ) ^ β) * r ^ (F.d m) := by
      unfold blockFail peierlsBlockFail
      change (2 * (W : ℝ) / (F.k m : ℝ)) * (A * (W : ℝ) ^ β) *
          (F.C_v * (F.n m : ℝ) / (Real.exp 1 * (F.Δ : ℝ)) * r ^ (F.d m) / (1 - r)) = _
      field_simp [hk_pos.ne', hΔ'.ne', (Real.exp_ne_zero 1), h1r.ne']
    have hmain_rew :
        (2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r))) * (1 / F.R) *
            ((F.γ / δ) ^ (β + 1) * (F.n m : ℝ) ^ (β + 1)) * r ^ (F.d m) =
          C_tot * (F.n m : ℝ) ^ (β + 1) * r ^ (F.d m) := by
      dsimp only [C_tot]
      field_simp [F.hR_pos.ne', hΔ'.ne', (Real.exp_ne_zero 1), h1r.ne']
    calc F.totalFail m W T p
        = (F.numBlocks m W : ℝ) * (T : ℝ) * F.blockFail m p := rfl
      _ ≤ (2 * (W : ℝ) / (F.k m : ℝ)) * (A * (W : ℝ) ^ β) * F.blockFail m p := by
          refine mul_le_mul_of_nonneg_right ?_ hbf_nonneg
          exact mul_le_mul hB_le hT (Nat.cast_nonneg T) (by positivity)
      _ = (2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r))) *
            ((F.n m : ℝ) / (F.k m : ℝ)) * ((W : ℝ) * (W : ℝ) ^ β) * r ^ (F.d m) := hbf_rew
      _ = (2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r))) *
            ((F.n m : ℝ) / (F.k m : ℝ)) * (W : ℝ) ^ (β + 1) * r ^ (F.d m) := by rw [hW_pow]
      _ ≤ (2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r))) * (1 / F.R) *
            ((F.γ / δ) ^ (β + 1) * (F.n m : ℝ) ^ (β + 1)) * r ^ (F.d m) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
          refine mul_le_mul ?_ hWpow_le (Real.rpow_nonneg hW_pos.le _) (by positivity)
          exact mul_le_mul_of_nonneg_left (F.div_k_le_inv_rate m) hcoef_nonneg
      _ = C_tot * (F.n m : ℝ) ^ (β + 1) * r ^ (F.d m) := hmain_rew
      _ ≤ ε := hM₀ m hmM0
  -- Bound the spatial overhead by `(1 + δ) * (κ / R)`.
  have hov_le : (F.physQubits κ m W : ℝ) / (W : ℝ) ≤ (1 + δ) * ((κ : ℝ) / F.R) := by
    have hratio : (F.k m : ℝ) / (W : ℝ) ≤ δ := (div_le_iff₀ hW_pos).mpr (by linarith)
    calc (F.physQubits κ m W : ℝ) / (W : ℝ)
        ≤ ((κ : ℝ) / F.R) * (1 + (F.k m : ℝ) / (W : ℝ)) := F.spatialOverhead_le_tight κ m hW1
      _ ≤ ((κ : ℝ) / F.R) * (1 + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Nat.cast_nonneg κ) F.hR_pos.le)
      _ = (1 + δ) * ((κ : ℝ) / F.R) := mul_comm _ _
  exact ⟨m, hkm_δW, hkm_W, hfail_le, hov_le⟩

end GoodLDPCFamily

/-- **Gottesman's Constant-Overhead Fault-Tolerant Quantum Computation Theorem**
(D. Gottesman, `arXiv:1310.2984v3`, Main Theorem; Gottesman book Chapter 16):
for any `GoodLDPCFamily` `F` with constant rate `R > 0` and uniform adjacency-graph degree bound
`Δ ≥ 1`, any ancilla multiplier `κ ≥ 1`, any physical local-stochastic noise rate
`0 ≤ p < (2 * e * Δ)⁻²`, any polynomial circuit depth bound `T ≤ A * W^β`, and any target logical
error `ε > 0`, there exists a threshold circuit width `W₀ ≥ 1` such that for EVERY width `W ≥ W₀`
and EVERY depth `T` with `T ≤ A * W^β`, there exists a code block index `m` achieving:
1. `F.k m ≤ W`,
2. **Target accuracy**: `F.totalFail m W T p ≤ ε`, and
3. **Strict `O(1)` spatial qubit overhead**:
   `(F.physQubits κ m W : ℝ) ≤ (2 * κ / R) * W` (equivalently `physQubits / W ≤ 2 * κ / R`),
   with the constant `2 * κ / R` completely independent of `W`, `T`, and `ε`. -/
theorem gottesman_constant_overhead_threshold (F : GoodLDPCFamily)
    {κ : ℕ} {p A β ε : ℝ}
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧
      ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
        ∃ m : ℕ,
          F.k m ≤ W ∧
          F.totalFail m W T p ≤ ε ∧
          (F.physQubits κ m W : ℝ) ≤ (2 * (κ : ℝ) / F.R) * (W : ℝ) ∧
          (F.physQubits κ m W : ℝ) / (W : ℝ) ≤ 2 * (κ : ℝ) / F.R := by
  obtain ⟨W₀, hW₀, hmain⟩ :=
    F.gottesman_overhead_threshold_of_delta (δ := 1) (κ := κ) one_pos le_rfl hp0 hp hA hβ hε
  refine ⟨W₀, hW₀, fun W T hW hT => ?_⟩
  obtain ⟨m, _, hkm, hfail, hov⟩ := hmain W T hW hT
  have hov' : (F.physQubits κ m W : ℝ) / (W : ℝ) ≤ 2 * (κ : ℝ) / F.R := by
    linarith [show (1 + 1 : ℝ) * ((κ : ℝ) / F.R) = 2 * (κ : ℝ) / F.R by ring]
  exact ⟨m, hkm, hfail, F.physQubits_le κ hkm, hov'⟩

/-- **Arbitrarily Tight Asymptotic Constant-Overhead Theorem**: for ANY slack `η > 0`, below the
Peierls threshold `p < (2 * e * Δ)⁻²`, all sufficiently wide polynomial-depth circuits can be
implemented to target error `ε` with spatial overhead at most `(1 + η) * (κ / R)` (approaching
`κ / R` as `W → ∞`). -/
theorem gottesman_asymptotic_overhead_threshold (F : GoodLDPCFamily)
    {κ : ℕ} {η p A β ε : ℝ} (hη : 0 < η)
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧
      ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
        ∃ m : ℕ,
          F.k m ≤ W ∧
          F.totalFail m W T p ≤ ε ∧
          (F.physQubits κ m W : ℝ) / (W : ℝ) ≤ (1 + η) * ((κ : ℝ) / F.R) := by
  set δ : ℝ := min η 1
  have hδ0 : 0 < δ := lt_min hη one_pos
  have hδ1 : δ ≤ 1 := min_le_right η 1
  have hδη : δ ≤ η := min_le_left η 1
  obtain ⟨W₀, hW₀, hmain⟩ :=
    F.gottesman_overhead_threshold_of_delta (κ := κ) hδ0 hδ1 hp0 hp hA hβ hε
  refine ⟨W₀, hW₀, fun W T hW hT => ?_⟩
  obtain ⟨m, _, hkm, hfail, hov⟩ := hmain W T hW hT
  refine ⟨m, hkm, hfail, hov.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg κ) F.hR_pos.le)

/-- **Composable TV Distance Constant-Overhead Theorem**: combining
`gottesman_constant_overhead_threshold` with `ComposableFT.FaultTolerant.comp_union`, for all
sufficiently wide polynomial-depth circuits there exists a block index `m` such that ANY
`(B * T)`-stage protocol whose stages are exact whenever they avoid `F.blockBad m` achieves full-
circuit total variation distance `≤ ε` under any local stochastic noise of rate `p < (2 * e * Δ)⁻²`
at strict `O(1)` spatial overhead `physQubits ≤ (2 * κ / R) * W`. -/
theorem gottesman_constant_overhead_composable_tv (F : GoodLDPCFamily)
    {κ : ℕ} {p A β ε : ℝ}
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧
      ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
        ∃ m : ℕ,
          (F.physQubits κ m W : ℝ) ≤ (2 * (κ : ℝ) / F.R) * (W : ℝ) ∧
          ∀ {Out : Type} [Fintype Out]
            (runComposed : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) →
              ComposableFT.OptionOutLaw Out)
            (ideal : Out → ℝ),
            (∀ E,
              (∀ k : Fin (F.numBlocks m W * T),
                (F.blockBad m).Avoiding (ComposableFT.restrictStage k E)) →
              runComposed E = ComposableFT.liftIdeal ideal) →
            (∀ E, IsProbDist (runComposed E)) → IsProbDist ideal →
            ∀ {w : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) → ℝ},
              IsLocalStochastic w (fun _ => p) →
              ComposableFT.tvDist (ComposableFT.mixedLaw w runComposed)
                (ComposableFT.liftIdeal ideal) ≤ ε := by
  obtain ⟨W₀, hW₀, hmain⟩ := gottesman_constant_overhead_threshold F (κ := κ) hp0 hp hA hβ hε
  refine ⟨W₀, hW₀, fun W T hW hT => ?_⟩
  obtain ⟨m, _, hfail, hphys, _⟩ := hmain W T hW hT
  refine ⟨m, hphys, fun {_ _} runComposed ideal hstages hrun hideal {_} hw => ?_⟩
  exact (F.multiBlock_faultTolerant_tv_le m W T hstages hrun hideal hw hp0 hp).2.trans hfail

/-- **Single-Block Regime (`W = k m`)**: for ANY polynomial depth `T(m) ≤ A * (n m) ^ β` and any
fixed physical noise rate `0 ≤ p < (2 * e * Δ)⁻²`, the total failure probability
`T(m) * blockFail m p` (equivalently `totalFail m (k m) (T m) p`) tends to `0` as `m → ∞` while
maintaining exact constant spatial overhead `(physQubits κ m (k m) : ℝ) / (k m : ℝ) ≤ κ / R`. -/
theorem singleBlock_tendsto_zero (F : GoodLDPCFamily) (κ : ℕ)
    {T : ℕ → ℕ} {A β p : ℝ}
    (hA : 0 ≤ A) (hT : ∀ m, (T m : ℝ) ≤ A * (F.n m : ℝ) ^ β)
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    Filter.Tendsto (fun m : ℕ => (T m : ℝ) * F.blockFail m p) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m : ℕ => F.totalFail m (F.k m) (T m) p) Filter.atTop (nhds 0) ∧
      ∀ m : ℕ, (F.physQubits κ m (F.k m) : ℝ) / (F.k m : ℝ) ≤ (κ : ℝ) / F.R := by
  set r : ℝ := peierlsRatio F.Δ p
  have hr0 : 0 ≤ r := peierlsRatio_nonneg F.Δ p
  have hr1 : r < 1 := (peierlsRatio_lt_one_iff F.hΔ_pos hp0).mpr hp
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hΔ' : (0 : ℝ) < (F.Δ : ℝ) := Nat.cast_pos.mpr (by have := F.hΔ_pos; omega)
  set C : ℝ := A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r))
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hA F.hCv_pos.le) (by positivity)
  have htop : Filter.Tendsto (fun m : ℕ => C * (F.n m : ℝ) ^ (β + 1) * r ^ (F.d m))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_pow_zero_of_superlog F.hn_pos F.d_growth hC hr0 hr1
  have hlim : Filter.Tendsto (fun m : ℕ => (T m : ℝ) * F.blockFail m p) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun m => ?_) (fun m => ?_) htop
    · exact mul_nonneg (Nat.cast_nonneg _)
        (peierlsBlockFail_nonneg (mul_nonneg F.hCv_pos.le (Nat.cast_nonneg _)) F.hΔ_pos hp0 hp)
    · have hn0 : (0 : ℝ) < (F.n m : ℝ) := Nat.cast_pos.mpr (F.hn_pos m)
      have hpow : (F.n m : ℝ) ^ β * (F.n m : ℝ) = (F.n m : ℝ) ^ (β + 1) := by
        rw [Real.rpow_add hn0, Real.rpow_one]
      have hbf_nonneg : 0 ≤ F.blockFail m p :=
        peierlsBlockFail_nonneg (mul_nonneg F.hCv_pos.le hn0.le) F.hΔ_pos hp0 hp
      calc (T m : ℝ) * F.blockFail m p
          ≤ (A * (F.n m : ℝ) ^ β) * F.blockFail m p :=
            mul_le_mul_of_nonneg_right (hT m) hbf_nonneg
        _ = C * ((F.n m : ℝ) ^ β * (F.n m : ℝ)) * r ^ (F.d m) := by
            unfold GoodLDPCFamily.blockFail peierlsBlockFail
            dsimp only [C]
            change (A * (F.n m : ℝ) ^ β) *
                (F.C_v * (F.n m : ℝ) / (Real.exp 1 * (F.Δ : ℝ)) * r ^ (F.d m) / (1 - r)) = _
            field_simp [hΔ'.ne', (Real.exp_ne_zero 1), h1r.ne']
        _ = C * (F.n m : ℝ) ^ (β + 1) * r ^ (F.d m) := by rw [hpow]
  have htot : Filter.Tendsto (fun m : ℕ => F.totalFail m (F.k m) (T m) p) Filter.atTop
      (nhds 0) := by
    refine hlim.congr fun m => ?_
    simp [GoodLDPCFamily.totalFail, F.numBlocks_self m]
  exact ⟨hlim, htot, fun m => F.spatialOverhead_singleBlock κ m⟩

/-! ## Section 4: Asymptotic separation from concatenated polylog & surface-code overhead -/

section OverheadSeparation

/-- Explicit crossover threshold: whenever `W > exp ((C_const / C_poly) ^ (1 / γ))`, constant
overhead `C_const` is strictly smaller than polylogarithmic overhead `C_poly * (log W) ^ γ`. -/
theorem constant_overhead_lt_polylog_of_gt_exp {C_const C_poly γ W : ℝ}
    (hCc : 0 < C_const) (hCp : 0 < C_poly) (hγ : 0 < γ)
    (hW : Real.exp ((C_const / C_poly) ^ (1 / γ)) < W) :
    C_const < C_poly * (Real.log W) ^ γ := by
  have hratio_pos : 0 < C_const / C_poly := div_pos hCc hCp
  have hbase_pos : 0 < (C_const / C_poly) ^ (1 / γ) := Real.rpow_pos_of_pos hratio_pos _
  have hW_pos : 0 < W := lt_trans (Real.exp_pos _) hW
  have hlog : (C_const / C_poly) ^ (1 / γ) < Real.log W := by
    have h := Real.log_lt_log (Real.exp_pos _) hW
    rwa [Real.log_exp] at h
  have hpow : C_const / C_poly < (Real.log W) ^ γ := by
    have h := Real.rpow_lt_rpow hbase_pos.le hlog hγ
    rwa [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h
  exact (div_lt_iff₀ hCp).mp hpow |> fun h => by linarith

/-- **Strict Asymptotic Separation (`constant_overhead_beats_polylog`)**: for any constant
overhead `C_const > 0` and any polylogarithmic overhead `C_poly * (log W) ^ γ` (`C_poly > 0`,
`γ > 0`), eventually as `W → ∞`, `C_const < C_poly * (log W) ^ γ` (with explicit threshold
`W > exp ((C_const / C_poly) ^ (1 / γ))`). -/
theorem constant_overhead_beats_polylog {C_const C_poly γ : ℝ}
    (hCc : 0 < C_const) (hCp : 0 < C_poly) (hγ : 0 < γ) :
    ∀ᶠ W : ℝ in Filter.atTop, C_const < C_poly * (Real.log W) ^ γ := by
  refine Filter.eventually_atTop.mpr ⟨Real.exp ((C_const / C_poly) ^ (1 / γ)) + 1, fun W hW => ?_⟩
  exact constant_overhead_lt_polylog_of_gt_exp hCc hCp hγ (by linarith)

/-- Natural-number version of `constant_overhead_beats_polylog`. -/
theorem constant_overhead_beats_polylog_nat {C_const C_poly γ : ℝ}
    (hCc : 0 < C_const) (hCp : 0 < C_poly) (hγ : 0 < γ) :
    ∀ᶠ W : ℕ in Filter.atTop, C_const < C_poly * (Real.log (W : ℝ)) ^ γ := by
  refine Filter.eventually_atTop.mpr
    ⟨⌈Real.exp ((C_const / C_poly) ^ (1 / γ))⌉₊ + 1, fun W hW => ?_⟩
  have hW_gt : Real.exp ((C_const / C_poly) ^ (1 / γ)) < (W : ℝ) := by
    have h1 : (⌈Real.exp ((C_const / C_poly) ^ (1 / γ))⌉₊ : ℝ) + 1 ≤ (W : ℝ) := by
      exact_mod_cast hW
    linarith [Nat.le_ceil (Real.exp ((C_const / C_poly) ^ (1 / γ)))]
  exact constant_overhead_lt_polylog_of_gt_exp hCc hCp hγ hW_gt

/-- **Matching Polylogarithmic Lower Bound on Concatenated Overhead**: using the exact
characterization `ConcatThreshold.levelErr_two_mul_le_iff` (`ThresholdTheorem.lean`), EVERY
concatenation level `L` achieving `(N : ℝ) * ConcatThreshold.levelErr C 2 p L ≤ ε` below
threshold `0 < p < C⁻¹` with per-level overhead factor `S ≥ 2` incurs overhead factor at least
`(log (N / (C * ε)) / log (1 / (C * p))) ^ (log S / log 2)`. -/
theorem concatenated_overhead_ge_polylog {N S L : ℕ} {ε C p : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hC : 0 < C) (hS : 2 ≤ S)
    (hp0 : 0 < p) (hp : p < C⁻¹)
    (hregime : 1 / (C * p) ≤ (N : ℝ) / (C * ε))
    (hacc : (N : ℝ) * ConcatThreshold.levelErr C 2 p L ≤ ε) :
    (Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))) ^ (Real.log (S : ℝ) / Real.log 2) ≤
      (S : ℝ) ^ L := by
  have h2L : Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p)) ≤ (2 : ℝ) ^ L :=
    (ConcatThreshold.levelErr_two_mul_le_iff hN hε hC hp0 hp).mp hacc
  have hCp0 : 0 < C * p := mul_pos hC hp0
  have hCp1 : C * p < 1 := by
    calc C * p < C * C⁻¹ := mul_lt_mul_of_pos_left hp hC
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have hden_pos : 0 < Real.log (1 / (C * p)) := Real.log_pos (one_lt_one_div hCp0 hCp1)
  have hx_nonneg : 0 ≤ Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p)) :=
    div_nonneg (hden_pos.le.trans (Real.log_le_log (by positivity) hregime)) hden_pos.le
  have hS_ge2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_nonneg : 0 ≤ Real.log (S : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  have hSL_eq : (S : ℝ) ^ L = ((2 : ℝ) ^ L) ^ (Real.log (S : ℝ) / Real.log 2) := by
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [← Real.rpow_natCast (S : ℝ) L, Real.rpow_def_of_pos hS_pos,
      Real.rpow_def_of_pos h2L_pos, Real.log_pow]
    congr 1
    field_simp [hlog2_pos.ne']
  rw [hSL_eq]
  exact Real.rpow_le_rpow hx_nonneg h2L hexp_nonneg

/-- **Constant Overhead Strictly Beats Concatenated Fault Tolerance**: for any constant overhead
`C_const > 0` (such as `2 * κ / R` from `gottesman_constant_overhead_threshold`) and any
concatenated fault-tolerant scheme (`C > 0`, `S ≥ 2`, `0 < p < C⁻¹`, `ε > 0`), for all
sufficiently large circuit sizes `N`, `C_const` is strictly smaller than `(S : ℝ) ^ L` for EVERY
concatenation level `L` achieving `(N : ℝ) * ConcatThreshold.levelErr C 2 p L ≤ ε`. -/
theorem constant_overhead_strictly_beats_concatenated {C_const ε C p : ℝ} {S : ℕ}
    (hCc : 0 < C_const) (hε : 0 < ε) (hC : 0 < C) (hS : 2 ≤ S)
    (hp0 : 0 < p) (hp : p < C⁻¹) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N L : ℕ, N₀ ≤ N → (N : ℝ) * ConcatThreshold.levelErr C 2 p L ≤ ε →
        C_const < (S : ℝ) ^ L := by
  have hCp0 : 0 < C * p := mul_pos hC hp0
  have hCp1 : C * p < 1 := by
    calc C * p < C * C⁻¹ := mul_lt_mul_of_pos_left hp hC
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have hlog_den_pos : 0 < Real.log (1 / (C * p)) := Real.log_pos (one_lt_one_div hCp0 hCp1)
  have hS_ge2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pos : 0 < Real.log (S : ℝ) / Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) hlog2_pos
  set γ : ℝ := Real.log (S : ℝ) / Real.log 2
  set C_poly : ℝ := (Real.log (1 / (C * p))) ^ (-γ)
  have hCp_pos : 0 < C_poly := Real.rpow_pos_of_pos hlog_den_pos _
  set X₀ : ℝ := max (1 / (C * p)) (Real.exp ((C_const / C_poly) ^ (1 / γ)) + 1)
  set N₀ : ℕ := max 1 ⌈C * ε * X₀⌉₊
  refine ⟨N₀, le_max_left _ _, fun N L hN hacc => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hCe_pos : 0 < C * ε := mul_pos hC hε
  have hX_ge : X₀ ≤ (N : ℝ) / (C * ε) := by
    rw [le_div_iff₀ hCe_pos, mul_comm]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hregime : 1 / (C * p) ≤ (N : ℝ) / (C * ε) := (le_max_left _ _).trans hX_ge
  have hgt_exp : Real.exp ((C_const / C_poly) ^ (1 / γ)) < (N : ℝ) / (C * ε) := by
    have := (le_max_right (1 / (C * p)) _).trans hX_ge
    linarith
  have hlt := constant_overhead_lt_polylog_of_gt_exp hCc hCp_pos hγ_pos hgt_exp
  have hlb := concatenated_overhead_ge_polylog hN1 hε hC hS hp0 hp hregime hacc
  have hlog_num_nonneg : 0 ≤ Real.log ((N : ℝ) / (C * ε)) :=
    hlog_den_pos.le.trans (Real.log_le_log (by positivity) hregime)
  have hrewrite :
      C_poly * (Real.log ((N : ℝ) / (C * ε))) ^ γ =
        (Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))) ^ γ := by
    rw [Real.div_rpow hlog_num_nonneg hlog_den_pos.le, div_eq_mul_inv, mul_comm]
    dsimp only [C_poly]
    rw [Real.rpow_neg hlog_den_pos.le, mul_comm]
    exact (div_eq_inv_mul _ _).symm
  rw [hrewrite] at hlt
  exact lt_of_lt_of_le hlt hlb

/-- **Zero-rate contrast — Surface Code spatial overhead diverges**: for the unrotated surface
code family `surfaceCode m` (`[[(m + 1)^2 + m^2, 1, m + 1]]` from `HGP.lean`), the physical-to-
logical qubit ratio diverges to `∞` (and the encoding rate tends to `0`), strictly separated from
any constant-rate `GoodLDPCFamily`. -/
theorem surfaceCode_overhead_tendsto_atTop :
    Filter.Tendsto
        (fun m : ℕ =>
          (Fintype.card (AFT.SurfaceQubit m) : ℝ) / ((surfaceCode m).toStabCode.numLogical : ℝ))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun m : ℕ =>
          ((surfaceCode m).toStabCode.numLogical : ℝ) / (Fintype.card (AFT.SurfaceQubit m) : ℝ))
        Filter.atTop (nhds 0) := by
  have heq : ∀ m : ℕ,
      (Fintype.card (AFT.SurfaceQubit m) : ℝ) / ((surfaceCode m).toStabCode.numLogical : ℝ) =
        (((m + 1) ^ 2 + m ^ 2 : ℕ) : ℝ) := fun m => by
    rw [card_qubits_surfaceCode, numLogical_surfaceCode, Nat.cast_one, div_one]
  have hdiv : Filter.Tendsto
      (fun m : ℕ =>
        (Fintype.card (AFT.SurfaceQubit m) : ℝ) / ((surfaceCode m).toStabCode.numLogical : ℝ))
      Filter.atTop Filter.atTop := by
    simp_rw [heq]
    refine Filter.tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (show m ≤ (m + 1) ^ 2 + m ^ 2 by nlinarith)
  have hrate : Filter.Tendsto
      (fun m : ℕ =>
        ((surfaceCode m).toStabCode.numLogical : ℝ) / (Fintype.card (AFT.SurfaceQubit m) : ℝ))
      Filter.atTop (nhds 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hdiv
    refine hinv.congr fun m => ?_
    simp [Function.comp_apply, inv_div]
  exact ⟨hdiv, hrate⟩

end OverheadSeparation

/-! ## Section 5: Certified Tillich–Zémor HGP constant-rate instantiation -/

/-- A sequence of `(r₀, c₀)`-LDPC classical binary codes `H_m : Matrix (Fin (M m)) (Fin (N m)) F2`
with constant rate `R₀ > 0`, linear distance `D_m ≥ c_D * N_m` (both for `ker H_m` and
`ker H_mᵀ`, automatic when `H_m` has full row rank via `ClassicalExpanderFamily.ofFullRowRank`),
unbounded length `N_m → ∞`, and controlled jumps `N (m + 1) ≤ γ₀ * N m`. Taking the symmetric
hypergraph product `CSSCode.hgp (H m) (H m)` yields a certified constant-rate, `√n`-distance
`GoodLDPCFamily` (Tillich–Zémor `0903.0566v2`). -/
structure ClassicalExpanderFamily where
  /-- Number of classical parity checks at index `m`. -/
  M : ℕ → ℕ
  /-- Classical block length at index `m`. -/
  N : ℕ → ℕ
  /-- Classical binary parity-check matrix at index `m`. -/
  H : ∀ m, Matrix (Fin (M m)) (Fin (N m)) F2
  /-- Classical check-weight (row-weight) bound `r₀ ≥ 1`. -/
  r₀ : ℕ
  /-- Classical bit-degree (column-weight) bound `c₀ ≥ 1`. -/
  c₀ : ℕ
  /-- `1 ≤ r₀`. -/
  hr₀_pos : 1 ≤ r₀
  /-- `1 ≤ c₀`. -/
  hc₀_pos : 1 ≤ c₀
  /-- Every row of `H m` has Hamming weight at most `r₀`. -/
  hrow : ∀ m, (H m).RowWeightLe r₀
  /-- Every column of `H m` has Hamming weight at most `c₀`. -/
  hcol : ∀ m, (H m).ColWeightLe c₀
  /-- At most as many checks as bits (`M m ≤ N m`). -/
  hM_le_N : ∀ m, M m ≤ N m
  /-- Constant classical rate `R₀ > 0`. -/
  R₀ : ℝ
  /-- `0 < R₀`. -/
  hR₀_pos : 0 < R₀
  /-- Every classical code has positive dimension. -/
  hK_pos : ∀ m, 0 < Module.finrank F2 (LinearCode.ofCheck (H m))
  /-- Constant classical rate lower bound: `R₀ * N m ≤ dim (ker H m)`. -/
  hK_rate : ∀ m, R₀ * (N m : ℝ) ≤ (Module.finrank F2 (LinearCode.ofCheck (H m)) : ℝ)
  /-- Classical distance lower-bound sequence `D m`. -/
  D : ℕ → ℕ
  /-- Linear distance constant `c_D > 0`. -/
  c_D : ℝ
  /-- `0 < c_D`. -/
  hcD_pos : 0 < c_D
  /-- Every code has distance at least `1`. -/
  hD_pos : ∀ m, 1 ≤ D m
  /-- `D m` lower-bounds the minimum distance of `ker (H m)`. -/
  hD_le_ker : ∀ m,
    (D m : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck (H m) : Set (Fin (N m) → F2))
  /-- `D m` lower-bounds the minimum distance of `ker (H m)ᵀ` (vacuous when `ker (H m)ᵀ = ⊥`). -/
  hD_le_kerT : ∀ m,
    (D m : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck (H m)ᵀ : Set (Fin (M m) → F2))
  /-- Linear classical distance growth: `c_D * N m ≤ D m`. -/
  hD_linear : ∀ m, c_D * (N m : ℝ) ≤ (D m : ℝ)
  /-- Classical block lengths tend to `∞`. -/
  hN_tendsto : Filter.Tendsto N Filter.atTop Filter.atTop
  /-- Controlled classical jump ratio `γ₀ ≥ 1`. -/
  γ₀ : ℝ
  /-- `1 ≤ γ₀`. -/
  hγ₀_ge : 1 ≤ γ₀
  /-- Consecutive classical lengths satisfy `N (m + 1) ≤ γ₀ * N m`. -/
  hN_jump : ∀ m, (N (m + 1) : ℝ) ≤ γ₀ * (N m : ℝ)

namespace ClassicalExpanderFamily

/-- Full-row-rank constructor: whenever every check matrix `H m` has trivial transpose kernel
(`LinearCode.ofCheck (H m)ᵀ = ⊥`, i.e., linearly independent rows), `ker (H m)ᵀ` has minimum
distance `⊤ ≥ D m`, discharging `hD_le_kerT` automatically. -/
def ofFullRowRank
    (M N : ℕ → ℕ) (H : ∀ m, Matrix (Fin (M m)) (Fin (N m)) F2)
    (r₀ c₀ : ℕ) (hr₀_pos : 1 ≤ r₀) (hc₀_pos : 1 ≤ c₀)
    (hrow : ∀ m, (H m).RowWeightLe r₀) (hcol : ∀ m, (H m).ColWeightLe c₀)
    (hM_le_N : ∀ m, M m ≤ N m)
    (R₀ : ℝ) (hR₀_pos : 0 < R₀)
    (hK_pos : ∀ m, 0 < Module.finrank F2 (LinearCode.ofCheck (H m)))
    (hK_rate : ∀ m, R₀ * (N m : ℝ) ≤ (Module.finrank F2 (LinearCode.ofCheck (H m)) : ℝ))
    (D : ℕ → ℕ) (c_D : ℝ) (hcD_pos : 0 < c_D) (hD_pos : ∀ m, 1 ≤ D m)
    (hD_le_ker : ∀ m,
      (D m : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck (H m) : Set (Fin (N m) → F2)))
    (hfull : ∀ m, LinearCode.ofCheck (H m)ᵀ = ⊥)
    (hD_linear : ∀ m, c_D * (N m : ℝ) ≤ (D m : ℝ))
    (hN_tendsto : Filter.Tendsto N Filter.atTop Filter.atTop)
    (γ₀ : ℝ) (hγ₀_ge : 1 ≤ γ₀) (hN_jump : ∀ m, (N (m + 1) : ℝ) ≤ γ₀ * (N m : ℝ)) :
    ClassicalExpanderFamily where
  M := M
  N := N
  H := H
  r₀ := r₀
  c₀ := c₀
  hr₀_pos := hr₀_pos
  hc₀_pos := hc₀_pos
  hrow := hrow
  hcol := hcol
  hM_le_N := hM_le_N
  R₀ := R₀
  hR₀_pos := hR₀_pos
  hK_pos := hK_pos
  hK_rate := hK_rate
  D := D
  c_D := c_D
  hcD_pos := hcD_pos
  hD_pos := hD_pos
  hD_le_ker := hD_le_ker
  hD_le_kerT := fun m => by rw [hfull m, LinearCode.minDist_bot]; exact le_top
  hD_linear := hD_linear
  hN_tendsto := hN_tendsto
  γ₀ := γ₀
  hγ₀_ge := hγ₀_ge
  hN_jump := hN_jump

/-- Qubit index type of the symmetric hypergraph product `CSSCode.hgp (E.H m) (E.H m)`. -/
abbrev HGPQubit (E : ClassicalExpanderFamily) (m : ℕ) : Type :=
  (Fin (E.N m) × Fin (E.N m)) ⊕ (Fin (E.M m) × Fin (E.M m))

/-- The symmetric hypergraph product CSS code `CSSCode.hgp (E.H m) (E.H m)`. -/
def hgpCode (E : ClassicalExpanderFamily) (m : ℕ) : CSSCode (E.HGPQubit m) :=
  CSSCode.hgp (E.H m) (E.H m)

/-- Physical qubit count `n_q(m) = (N m)² + (M m)²` of `E.hgpCode m`. -/
def hgpN (E : ClassicalExpanderFamily) (m : ℕ) : ℕ :=
  (E.N m) ^ 2 + (E.M m) ^ 2

/-- Uniform adjacency-graph degree bound `Δ_q = (r₀ + c₀ - 1) * max c₀ r₀` of `E.hgpCode m`. -/
def hgpΔ (E : ClassicalExpanderFamily) : ℕ :=
  (E.r₀ + E.c₀ - 1) * max E.c₀ E.r₀

theorem hgpΔ_pos (E : ClassicalExpanderFamily) : 1 ≤ E.hgpΔ := by
  unfold hgpΔ
  have h1 : 1 ≤ E.r₀ + E.c₀ - 1 := by have := E.hr₀_pos; have := E.hc₀_pos; omega
  have h2 : 1 ≤ max E.c₀ E.r₀ := le_trans E.hc₀_pos (le_max_left _ _)
  exact Nat.mul_pos h1 h2

/-- Exact qubit count of `E.hgpCode m`. -/
theorem card_hgpQubit (E : ClassicalExpanderFamily) (m : ℕ) :
    Fintype.card (E.HGPQubit m) = E.hgpN m := by
  simp [HGPQubit, hgpN, sq]

/-- `n_q(m) ≤ 2 * (N m)²`. -/
theorem hgpN_le_two_mul_sq (E : ClassicalExpanderFamily) (m : ℕ) :
    E.hgpN m ≤ 2 * (E.N m) ^ 2 := by
  have hM : (E.M m) ^ 2 ≤ (E.N m) ^ 2 := Nat.pow_le_pow_left (E.hM_le_N m) 2
  unfold hgpN
  omega

/-- Logical qubit lower bound from `CSSCode.numLogical_hgp` (`HGP.lean`):
`k_q(m) ≥ (dim ker H_m)²`. -/
theorem hgp_numLogical_ge (E : ClassicalExpanderFamily) (m : ℕ) :
    (Module.finrank F2 (LinearCode.ofCheck (E.H m))) ^ 2 ≤ (E.hgpCode m).toStabCode.numLogical := by
  rw [hgpCode, CSSCode.numLogical_hgp, sq]
  exact Nat.le_add_right _ _

/-- Positive logical dimension of `E.hgpCode m`. -/
theorem hgp_numLogical_pos (E : ClassicalExpanderFamily) (m : ℕ) :
    0 < (E.hgpCode m).toStabCode.numLogical :=
  lt_of_lt_of_le (Nat.pow_pos (E.hK_pos m)) (E.hgp_numLogical_ge m)

/-- Encoded logical qubits never exceed physical qubits. -/
theorem hgp_numLogical_le_hgpN (E : ClassicalExpanderFamily) (m : ℕ) :
    (E.hgpCode m).toStabCode.numLogical ≤ E.hgpN m := by
  have h := (E.hgpCode m).numLogical_toStabCode_add
  rw [E.card_hgpQubit m] at h
  omega

/-- **Certified Constant Quantum Rate for HGP Codes**:
`(R₀² / 2) * n_q(m) ≤ (E.hgpCode m).toStabCode.numLogical`. -/
theorem hgp_rate_ge (E : ClassicalExpanderFamily) (m : ℕ) :
    (E.R₀ ^ 2 / 2) * (E.hgpN m : ℝ) ≤ ((E.hgpCode m).toStabCode.numLogical : ℝ) := by
  have hK_sq : (E.R₀ * (E.N m : ℝ)) ^ 2 ≤
      ((Module.finrank F2 (LinearCode.ofCheck (E.H m)) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg E.hR₀_pos.le (Nat.cast_nonneg _)) (E.hK_rate m) 2
  have hkq : ((Module.finrank F2 (LinearCode.ofCheck (E.H m)) : ℝ)) ^ 2 ≤
      ((E.hgpCode m).toStabCode.numLogical : ℝ) := by
    exact_mod_cast E.hgp_numLogical_ge m
  have hn_le : (E.hgpN m : ℝ) ≤ 2 * (E.N m : ℝ) ^ 2 := by
    exact_mod_cast E.hgpN_le_two_mul_sq m
  calc (E.R₀ ^ 2 / 2) * (E.hgpN m : ℝ)
      ≤ (E.R₀ ^ 2 / 2) * (2 * (E.N m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hn_le (by positivity)
    _ = (E.R₀ * (E.N m : ℝ)) ^ 2 := by ring
    _ ≤ ((Module.finrank F2 (LinearCode.ofCheck (E.H m)) : ℝ)) ^ 2 := hK_sq
    _ ≤ ((E.hgpCode m).toStabCode.numLogical : ℝ) := hkq

/-- **Certified HGP `X`-distance lower bound** (from `CSSCode.min_minDist_le_xDistance_hgp`). -/
theorem hgp_xDistGE (E : ClassicalExpanderFamily) (m : ℕ) : (E.hgpCode m).XDistGE (E.D m) := by
  rw [← CSSCode.le_xDistance_iff, hgpCode]
  exact (le_min (E.hD_le_ker m) (E.hD_le_kerT m)).trans
    (CSSCode.min_minDist_le_xDistance_hgp (E.H m) (E.H m))

/-- **Certified HGP `Z`-distance lower bound** (from `CSSCode.min_minDist_le_zDistance_hgp`). -/
theorem hgp_zDistGE (E : ClassicalExpanderFamily) (m : ℕ) : (E.hgpCode m).ZDistGE (E.D m) := by
  rw [← CSSCode.le_zDistance_iff, hgpCode]
  exact (le_min (E.hD_le_ker m) (E.hD_le_kerT m)).trans
    (CSSCode.min_minDist_le_zDistance_hgp (E.H m) (E.H m))

/-- **Certified HGP stabilizer distance lower bound** (`D m ≤ d_q(m)`). -/
theorem hgp_distance_ge (E : ClassicalExpanderFamily) (m : ℕ) :
    (E.D m : ℕ∞) ≤ (E.hgpCode m).toStabCode.distance := by
  rw [CSSCode.distance_toStabCode, le_min_iff, CSSCode.le_xDistance_iff, CSSCode.le_zDistance_iff]
  exact ⟨E.hgp_xDistGE m, E.hgp_zDistGE m⟩

/-- **Certified Tillich–Zémor `α = 1 / 2` Polynomial Distance Growth**:
`(c_D / √2) * (n_q(m)) ^ (1 / 2) ≤ D m`. -/
theorem hgp_sqrt_distance (E : ClassicalExpanderFamily) (m : ℕ) :
    (E.c_D / Real.sqrt 2) * (E.hgpN m : ℝ) ^ ((1 : ℝ) / 2) ≤ (E.D m : ℝ) := by
  have hn_le : (E.hgpN m : ℝ) ≤ 2 * (E.N m : ℝ) ^ 2 := by
    exact_mod_cast E.hgpN_le_two_mul_sq m
  have hsqrt_le : (E.hgpN m : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt 2 * (E.N m : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (E.hgpN m : ℝ)
        ≤ Real.sqrt (2 * (E.N m : ℝ) ^ 2) := Real.sqrt_le_sqrt hn_le
      _ = Real.sqrt 2 * Real.sqrt ((E.N m : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (E.N m : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg _)]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  calc (E.c_D / Real.sqrt 2) * (E.hgpN m : ℝ) ^ ((1 : ℝ) / 2)
      ≤ (E.c_D / Real.sqrt 2) * (Real.sqrt 2 * (E.N m : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (div_nonneg E.hcD_pos.le hsq2_pos.le)
    _ = E.c_D * (E.N m : ℝ) := by field_simp [hsq2_pos.ne']
    _ ≤ (E.D m : ℝ) := E.hD_linear m

/-- Controlled jump ratio for HGP block lengths: `n_q(m + 1) ≤ (2 * γ₀²) * n_q(m)`. -/
theorem hgpN_jump_le (E : ClassicalExpanderFamily) (m : ℕ) :
    (E.hgpN (m + 1) : ℝ) ≤ (2 * E.γ₀ ^ 2) * (E.hgpN m : ℝ) := by
  have h1 : (E.hgpN (m + 1) : ℝ) ≤ 2 * (E.N (m + 1) : ℝ) ^ 2 := by
    exact_mod_cast E.hgpN_le_two_mul_sq (m + 1)
  have h2 : (E.N (m + 1) : ℝ) ^ 2 ≤ (E.γ₀ * (E.N m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (E.hN_jump m) 2
  have h3 : (E.N m : ℝ) ^ 2 ≤ (E.hgpN m : ℝ) := by
    exact_mod_cast (Nat.le_add_right ((E.N m) ^ 2) ((E.M m) ^ 2))
  calc (E.hgpN (m + 1) : ℝ)
      ≤ 2 * (E.N (m + 1) : ℝ) ^ 2 := h1
    _ ≤ 2 * (E.γ₀ * (E.N m : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = (2 * E.γ₀ ^ 2) * (E.N m : ℝ) ^ 2 := by ring
    _ ≤ (2 * E.γ₀ ^ 2) * (E.hgpN m : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Unbounded logical capacity `k_q(m) → ∞` of `E.hgpCode m`. -/
theorem hgp_numLogical_tendsto (E : ClassicalExpanderFamily) :
    Filter.Tendsto (fun m : ℕ => (E.hgpCode m).toStabCode.numLogical)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp E.hN_tendsto ⌈(B : ℝ) / E.R₀⌉₊
  refine ⟨M, fun m hm => ?_⟩
  have hNm : (B : ℝ) / E.R₀ ≤ (E.N m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hM m hm)
  have hBK : (B : ℝ) ≤ (Module.finrank F2 (LinearCode.ofCheck (E.H m)) : ℝ) := by
    calc (B : ℝ) = E.R₀ * ((B : ℝ) / E.R₀) := by field_simp [E.hR₀_pos.ne']
      _ ≤ E.R₀ * (E.N m : ℝ) := mul_le_mul_of_nonneg_left hNm E.hR₀_pos.le
      _ ≤ (Module.finrank F2 (LinearCode.ofCheck (E.H m)) : ℝ) := E.hK_rate m
  have hBK_nat : B ≤ Module.finrank F2 (LinearCode.ofCheck (E.H m)) := by exact_mod_cast hBK
  have hle_sq : Module.finrank F2 (LinearCode.ofCheck (E.H m)) ≤
      (Module.finrank F2 (LinearCode.ofCheck (E.H m))) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self _
  exact hBK_nat.trans (hle_sq.trans (E.hgp_numLogical_ge m))

/-- **Certified HGP `X`-error `GoodLDPCFamily`** (built from `CSSCode.hgp (E.H m) (E.H m)` and
`xDistProblem (hgpHZ (E.H m) (E.H m))`, with `R = R₀² / 2`, `α = 1 / 2`, and
`Δ = (r₀ + c₀ - 1) * max c₀ r₀`). -/
noncomputable def toGoodLDPCFamilyX (E : ClassicalExpanderFamily) : GoodLDPCFamily :=
  GoodLDPCFamily.ofPolyDist
    (fun m => Fin (E.N m) × Fin (E.M m))
    (fun m => Fin (Module.finrank F2 (E.hgpCode m).C_X.dual))
    (fun m => E.HGPQubit m)
    (fun m => (E.hgpCode m).xDistProblem (hgpHZ (E.H m) (E.H m)))
    E.hgpN
    (fun m => (E.hgpCode m).toStabCode.numLogical)
    E.D
    (E.r₀ + E.c₀) (max E.c₀ E.r₀) E.hgpΔ
    (fun m j => rowWeightLe_hgpHZ (E.hcol m) (E.hrow m) j)
    (fun m v => colWeightLe_hgpHZ (E.hrow m) (E.hcol m) v)
    E.hgpΔ_pos le_rfl
    1 one_pos (fun m => by rw [E.card_hgpQubit m, one_mul])
    (fun m => ((E.hgpCode m).distGE_xDistProblem_iff rfl (E.D m)).mpr (E.hgp_xDistGE m))
    E.hD_pos
    (E.R₀ ^ 2 / 2) (by have := E.hR₀_pos; positivity)
    E.hgp_numLogical_pos E.hgp_numLogical_le_hgpN E.hgp_rate_ge
    (E.c_D / Real.sqrt 2) ((1 : ℝ) / 2)
    (div_pos E.hcD_pos (Real.sqrt_pos.mpr two_pos)) (by norm_num)
    E.hgp_sqrt_distance
    E.hgp_numLogical_tendsto
    (2 * E.γ₀ ^ 2) (by nlinarith [E.hγ₀_ge]) E.hgpN_jump_le

/-- **Certified HGP `Z`-error `GoodLDPCFamily`** (built from `CSSCode.hgp (E.H m) (E.H m)` and
`zDistProblem (hgpHX (E.H m) (E.H m))`, with identical parameters `(n_q, k_q, d_q, Δ_q, R_q)`). -/
noncomputable def toGoodLDPCFamilyZ (E : ClassicalExpanderFamily) : GoodLDPCFamily :=
  GoodLDPCFamily.ofPolyDist
    (fun m => Fin (E.M m) × Fin (E.N m))
    (fun m => Fin (Module.finrank F2 (E.hgpCode m).C_Z.dual))
    (fun m => E.HGPQubit m)
    (fun m => (E.hgpCode m).zDistProblem (hgpHX (E.H m) (E.H m)))
    E.hgpN
    (fun m => (E.hgpCode m).toStabCode.numLogical)
    E.D
    (E.r₀ + E.c₀) (max E.c₀ E.r₀) E.hgpΔ
    (fun m j => rowWeightLe_hgpHX (E.hrow m) (E.hcol m) j)
    (fun m v => colWeightLe_hgpHX (E.hcol m) (E.hrow m) v)
    E.hgpΔ_pos le_rfl
    1 one_pos (fun m => by rw [E.card_hgpQubit m, one_mul])
    (fun m => ((E.hgpCode m).distGE_zDistProblem_iff rfl (E.D m)).mpr (E.hgp_zDistGE m))
    E.hD_pos
    (E.R₀ ^ 2 / 2) (by have := E.hR₀_pos; positivity)
    E.hgp_numLogical_pos E.hgp_numLogical_le_hgpN E.hgp_rate_ge
    (E.c_D / Real.sqrt 2) ((1 : ℝ) / 2)
    (div_pos E.hcD_pos (Real.sqrt_pos.mpr two_pos)) (by norm_num)
    E.hgp_sqrt_distance
    E.hgp_numLogical_tendsto
    (2 * E.γ₀ ^ 2) (by nlinarith [E.hγ₀_ge]) E.hgpN_jump_le

/-- Direct CSS `X`-error Peierls decoding bound for `E.hgpCode m` (via `Peierls.lean`). -/
theorem hgp_prob_xLogicalFail_le (E : ClassicalExpanderFamily) (m : ℕ)
    [DecidablePred (· ∈ (E.hgpCode m).C_X)]
    {dec : Decoder ((E.hgpCode m).xDistProblem (hgpHZ (E.H m) (E.H m)))}
    (hdec : dec.IsClusterHalving)
    {w : Finset (E.HGPQubit m) → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold E.hgpΔ) :
    ∑ Φ with F2.indicator Φ + dec.decode (hgpHZ (E.H m) (E.H m) *ᵥ F2.indicator Φ) ∉
        (E.hgpCode m).C_X, w Φ ≤
      E.toGoodLDPCFamilyX.blockFail m p := by
  have hr : 2 * Real.exp 1 * (((E.r₀ + E.c₀ - 1) * max E.c₀ E.r₀ : ℕ) : ℝ) * Real.sqrt p < 1 :=
    (peierlsRatio_lt_one_iff E.hgpΔ_pos hp0).mpr hp
  have h1 := (E.hgpCode m).prob_xLogicalFail_le_of_ldpc rfl hdec
    (rowWeightLe_hgpHZ (E.hcol m) (E.hrow m))
    (colWeightLe_hgpHZ (E.hrow m) (E.hcol m))
    E.hgpΔ_pos (E.hgp_xDistGE m) (E.hD_pos m) hw hr
  simpa [toGoodLDPCFamilyX, GoodLDPCFamily.ofPolyDist, GoodLDPCFamily.blockFail,
    peierlsBlockFail, peierlsRatio, hgpΔ, E.card_hgpQubit m] using h1

/-- Direct CSS `Z`-error Peierls decoding bound for `E.hgpCode m` (via `Peierls.lean`). -/
theorem hgp_prob_zLogicalFail_le (E : ClassicalExpanderFamily) (m : ℕ)
    [DecidablePred (· ∈ (E.hgpCode m).C_Z)]
    {dec : Decoder ((E.hgpCode m).zDistProblem (hgpHX (E.H m) (E.H m)))}
    (hdec : dec.IsClusterHalving)
    {w : Finset (E.HGPQubit m) → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold E.hgpΔ) :
    ∑ Φ with F2.indicator Φ + dec.decode (hgpHX (E.H m) (E.H m) *ᵥ F2.indicator Φ) ∉
        (E.hgpCode m).C_Z, w Φ ≤
      E.toGoodLDPCFamilyZ.blockFail m p := by
  have hr : 2 * Real.exp 1 * (((E.r₀ + E.c₀ - 1) * max E.c₀ E.r₀ : ℕ) : ℝ) * Real.sqrt p < 1 :=
    (peierlsRatio_lt_one_iff E.hgpΔ_pos hp0).mpr hp
  have h1 := (E.hgpCode m).prob_zLogicalFail_le_of_ldpc rfl hdec
    (rowWeightLe_hgpHX (E.hrow m) (E.hcol m))
    (colWeightLe_hgpHX (E.hcol m) (E.hrow m))
    E.hgpΔ_pos (E.hgp_zDistGE m) (E.hD_pos m) hw hr
  simpa [toGoodLDPCFamilyZ, GoodLDPCFamily.ofPolyDist, GoodLDPCFamily.blockFail,
    peierlsBlockFail, peierlsRatio, hgpΔ, E.card_hgpQubit m] using h1

end ClassicalExpanderFamily

/-- **Certified HGP Constant-Overhead Fault-Tolerance Theorem (`hgp_constant_overhead_threshold`)**:
taking the symmetric Tillich–Zémor hypergraph product `CSSCode.hgp (E.H m) (E.H m)` of ANY
`(r₀, c₀)`-LDPC classical expander family `E` meets the failure and overhead bounds of
`gottesman_constant_overhead_threshold` for every sufficiently wide polynomial-depth circuit
(`T ≤ A * W^β`) below the uniform LDPC Peierls threshold
`p < (2 * e * (r₀ + c₀ - 1) * max c₀ r₀)⁻²`, suppressing the combined `X` + `Z` CSS failure
probability below `ε` at strict `O(1)` spatial overhead `≤ (4 * κ / R₀²) * W`. -/
theorem hgp_constant_overhead_threshold (E : ClassicalExpanderFamily)
    {κ : ℕ} {p A β ε : ℝ}
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold E.hgpΔ)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧
      ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
        ∃ m : ℕ,
          (E.hgpCode m).toStabCode.numLogical ≤ W ∧
          E.toGoodLDPCFamilyX.totalFail m W T p + E.toGoodLDPCFamilyZ.totalFail m W T p ≤ ε ∧
          (E.toGoodLDPCFamilyX.physQubits κ m W : ℝ) ≤ (4 * (κ : ℝ) / E.R₀ ^ 2) * (W : ℝ) ∧
          (E.toGoodLDPCFamilyX.physQubits κ m W : ℝ) / (W : ℝ) ≤ 4 * (κ : ℝ) / E.R₀ ^ 2 := by
  have hpX : p < peierlsThreshold E.toGoodLDPCFamilyX.Δ := hp
  obtain ⟨W₀, hW₀, hmain⟩ :=
    gottesman_constant_overhead_threshold E.toGoodLDPCFamilyX (κ := κ) hp0 hpX hA hβ (half_pos hε)
  refine ⟨W₀, hW₀, fun W T hW hT => ?_⟩
  obtain ⟨m, hkm, hfailX, hphys, hov⟩ := hmain W T hW hT
  have hZX_eq : E.toGoodLDPCFamilyZ.totalFail m W T p = E.toGoodLDPCFamilyX.totalFail m W T p :=
    rfl
  have hrate_eq : 2 * (κ : ℝ) / E.toGoodLDPCFamilyX.R = 4 * (κ : ℝ) / E.R₀ ^ 2 := by
    change 2 * (κ : ℝ) / (E.R₀ ^ 2 / 2) = 4 * (κ : ℝ) / E.R₀ ^ 2
    field_simp [(pow_pos E.hR₀_pos 2).ne']
    ring
  rw [hrate_eq] at hphys hov
  exact ⟨m, hkm, by linarith [hZX_eq], hphys, hov⟩

/-! ## Section 6: Finite-size constant-rate overhead on `PermLift` & `BivariateBicycle` -/

section ConcreteCodes

/-- **Certified rate and spatial overhead of `ApmSmall64`** (`[[64, 34, 4]]` from `PermLift.lean`):
exact rate `34 / 64 = 17 / 32 > 1 / 2` and exact encoding overhead `64 / 34 = 32 / 17 < 2`. -/
theorem apmSmall64_overhead :
    (ApmSmall64.css.toStabCode.numLogical : ℝ) /
        (Fintype.card ((ZMod 4 ⊕ ZMod 4) × ZMod 8) : ℝ) = 17 / 32 ∧
      (1 / 2 : ℝ) <
        (ApmSmall64.css.toStabCode.numLogical : ℝ) /
          (Fintype.card ((ZMod 4 ⊕ ZMod 4) × ZMod 8) : ℝ) ∧
      (Fintype.card ((ZMod 4 ⊕ ZMod 4) × ZMod 8) : ℝ) /
        (ApmSmall64.css.toStabCode.numLogical : ℝ) = 32 / 17 ∧
      (Fintype.card ((ZMod 4 ⊕ ZMod 4) × ZMod 8) : ℝ) /
        (ApmSmall64.css.toStabCode.numLogical : ℝ) < 2 := by
  rw [ApmSmall64.numLogical, ApmSmall64.card_qubits]
  norm_num

/-- **Certified `X`-error Peierls decoding bound for `ApmSmall64`** (`r = 8, c = 2, Δ = 14, d = 4`):
below `p < (28 * e)⁻²`, any cluster-halving decoder fails logically with probability at most
`peierlsBlockFail 64 14 4 p`. -/
theorem apmSmall64_prob_xLogicalFail_le
    [DecidablePred (· ∈ ApmSmall64.css.C_X)]
    {dec : Decoder (ApmSmall64.css.xDistProblem (kasaiApmHZ 2 ApmSmall64.F ApmSmall64.G))}
    (hdec : dec.IsClusterHalving)
    {w : Finset ((ZMod 4 ⊕ ZMod 4) × ZMod 8) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold 14) :
    ∑ Φ with F2.indicator Φ +
        dec.decode (kasaiApmHZ 2 ApmSmall64.F ApmSmall64.G *ᵥ F2.indicator Φ) ∉
        ApmSmall64.css.C_X, w Φ ≤
      peierlsBlockFail 64 14 4 p := by
  have hr : 2 * Real.exp 1 * (((8 - 1) * 2 : ℕ) : ℝ) * Real.sqrt p < 1 :=
    (peierlsRatio_lt_one_iff (Δ := 14) (by decide) hp0).mpr hp
  have hd : ApmSmall64.css.XDistGE 4 := by
    rw [← CSSCode.le_xDistance_iff, ApmSmall64.xDistance]
    rfl
  have h1 := ApmSmall64.css.prob_xLogicalFail_le_of_ldpc rfl hdec
    (fun k => (ApmSmall64.checkWeight_Z k.1 k.2).le)
    (fun q => (hammingNorm_col_kasaiApmHZ 2 ApmSmall64.F ApmSmall64.G q).le)
    (by decide) hd (by decide) hw hr
  simpa [ApmSmall64.card_qubits, peierlsBlockFail, peierlsRatio] using h1

/-- **Certified `Z`-error Peierls decoding bound for `ApmSmall64`**
(`r = 8, c = 2, Δ = 14, d = 4`). -/
theorem apmSmall64_prob_zLogicalFail_le
    [DecidablePred (· ∈ ApmSmall64.css.C_Z)]
    {dec : Decoder (ApmSmall64.css.zDistProblem (kasaiApmHX 2 ApmSmall64.F ApmSmall64.G))}
    (hdec : dec.IsClusterHalving)
    {w : Finset ((ZMod 4 ⊕ ZMod 4) × ZMod 8) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold 14) :
    ∑ Φ with F2.indicator Φ +
        dec.decode (kasaiApmHX 2 ApmSmall64.F ApmSmall64.G *ᵥ F2.indicator Φ) ∉
        ApmSmall64.css.C_Z, w Φ ≤
      peierlsBlockFail 64 14 4 p := by
  have hr : 2 * Real.exp 1 * (((8 - 1) * 2 : ℕ) : ℝ) * Real.sqrt p < 1 :=
    (peierlsRatio_lt_one_iff (Δ := 14) (by decide) hp0).mpr hp
  have hd : ApmSmall64.css.ZDistGE 4 := by
    rw [← CSSCode.le_zDistance_iff, ApmSmall64.zDistance]
    rfl
  have h1 := ApmSmall64.css.prob_zLogicalFail_le_of_ldpc rfl hdec
    (fun k => (ApmSmall64.checkWeight_X k.1 k.2).le)
    (fun q => (hammingNorm_col_kasaiApmHX 2 ApmSmall64.F ApmSmall64.G q).le)
    (by decide) hd (by decide) hw hr
  simpa [ApmSmall64.card_qubits, peierlsBlockFail, peierlsRatio] using h1

/-- **Certified rate and spatial overhead of `ApmZhao1152`** (`J = 3, L = 12, n = 1152, k ≥ 580,
d ≥ 4` from `PermLift.lean`): rate `≥ 580 / 1152 > 1 / 2` and spatial encoding overhead
`n / k ≤ 1152 / 580 = 288 / 145 < 2`. -/
theorem apmZhao1152_overhead_le :
    (1 / 2 : ℝ) < (580 : ℝ) / 1152 ∧
      (580 : ℝ) / 1152 ≤
        (ApmZhao1152.css.toStabCode.numLogical : ℝ) /
          (Fintype.card ((ZMod 6 ⊕ ZMod 6) × ZMod 96) : ℝ) ∧
      (Fintype.card ((ZMod 6 ⊕ ZMod 6) × ZMod 96) : ℝ) /
        (ApmZhao1152.css.toStabCode.numLogical : ℝ) ≤ 288 / 145 ∧
      (Fintype.card ((ZMod 6 ⊕ ZMod 6) × ZMod 96) : ℝ) /
        (ApmZhao1152.css.toStabCode.numLogical : ℝ) < 2 := by
  rw [ApmZhao1152.card_qubits]
  push_cast
  have hk : (580 : ℝ) ≤ (ApmZhao1152.css.toStabCode.numLogical : ℝ) := by
    exact_mod_cast ApmZhao1152.numLogical_ge
  have hk_pos : (0 : ℝ) < (ApmZhao1152.css.toStabCode.numLogical : ℝ) := by linarith
  have hrate : (580 : ℝ) / 1152 ≤ (ApmZhao1152.css.toStabCode.numLogical : ℝ) / 1152 :=
    div_le_div_of_nonneg_right hk (by norm_num)
  have hov : (1152 : ℝ) / (ApmZhao1152.css.toStabCode.numLogical : ℝ) ≤ 288 / 145 := by
    rw [div_le_iff₀ hk_pos]
    linarith
  exact ⟨by norm_num, hrate, hov, hov.trans_lt (by norm_num)⟩

/-- **Certified `X`-error Peierls decoding bound for `ApmZhao1152`**
(`r = 12, c = 3, Δ = 33, d ≥ 4`): below `p < (66 * e)⁻²`, any cluster-halving decoder fails
logically with probability at most `peierlsBlockFail 1152 33 4 p`. -/
theorem apmZhao1152_prob_xLogicalFail_le
    [DecidablePred (· ∈ ApmZhao1152.css.C_X)]
    {dec : Decoder (ApmZhao1152.css.xDistProblem (kasaiApmHZ 3 ApmZhao1152.F ApmZhao1152.G))}
    (hdec : dec.IsClusterHalving)
    {w : Finset ((ZMod 6 ⊕ ZMod 6) × ZMod 96) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold 33) :
    ∑ Φ with F2.indicator Φ +
        dec.decode (kasaiApmHZ 3 ApmZhao1152.F ApmZhao1152.G *ᵥ F2.indicator Φ) ∉
        ApmZhao1152.css.C_X, w Φ ≤
      peierlsBlockFail 1152 33 4 p := by
  have hr : 2 * Real.exp 1 * (((12 - 1) * 3 : ℕ) : ℝ) * Real.sqrt p < 1 :=
    (peierlsRatio_lt_one_iff (Δ := 33) (by decide) hp0).mpr hp
  have hd : ApmZhao1152.css.XDistGE 4 := by
    rw [← CSSCode.le_xDistance_iff]
    exact ApmZhao1152.four_le_minDist_dual_C_Z.trans ApmZhao1152.css.minDist_dual_le_xDistance
  have h1 := ApmZhao1152.css.prob_xLogicalFail_le_of_ldpc rfl hdec
    (fun k => (ApmZhao1152.checkWeight_Z k.1 k.2).le)
    (fun q => (hammingNorm_col_kasaiApmHZ 3 ApmZhao1152.F ApmZhao1152.G q).le)
    (by decide) hd (by decide) hw hr
  simpa [ApmZhao1152.card_qubits, peierlsBlockFail, peierlsRatio] using h1

/-- **Certified `Z`-error Peierls decoding bound for `ApmZhao1152`**
(`r = 12, c = 3, Δ = 33, d ≥ 4`). -/
theorem apmZhao1152_prob_zLogicalFail_le
    [DecidablePred (· ∈ ApmZhao1152.css.C_Z)]
    {dec : Decoder (ApmZhao1152.css.zDistProblem (kasaiApmHX 3 ApmZhao1152.F ApmZhao1152.G))}
    (hdec : dec.IsClusterHalving)
    {w : Finset ((ZMod 6 ⊕ ZMod 6) × ZMod 96) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold 33) :
    ∑ Φ with F2.indicator Φ +
        dec.decode (kasaiApmHX 3 ApmZhao1152.F ApmZhao1152.G *ᵥ F2.indicator Φ) ∉
        ApmZhao1152.css.C_Z, w Φ ≤
      peierlsBlockFail 1152 33 4 p := by
  have hr : 2 * Real.exp 1 * (((12 - 1) * 3 : ℕ) : ℝ) * Real.sqrt p < 1 :=
    (peierlsRatio_lt_one_iff (Δ := 33) (by decide) hp0).mpr hp
  have hd : ApmZhao1152.css.ZDistGE 4 := by
    rw [← CSSCode.le_zDistance_iff]
    exact ApmZhao1152.four_le_minDist_dual_C_X.trans ApmZhao1152.css.minDist_dual_le_zDistance
  have h1 := ApmZhao1152.css.prob_zLogicalFail_le_of_ldpc rfl hdec
    (fun k => (ApmZhao1152.checkWeight_X k.1 k.2).le)
    (fun q => (hammingNorm_col_kasaiApmHX 3 ApmZhao1152.F ApmZhao1152.G q).le)
    (by decide) hd (by decide) hw hr
  simpa [ApmZhao1152.card_qubits, peierlsBlockFail, peierlsRatio] using h1

/-- **General Kasai rate-`> 1 / 2` APM-LDPC family bound**: for EVERY `J ≥ 2`, lift size `P ≥ 1`,
and active-orthogonal `F, G : ZMod (2 * J) → AffinePerm P`, the Kasai APM-LDPC code
`CSSCode.kasaiApm J F G h` has rate strictly greater than `1 / 2` and spatial encoding overhead
strictly less than `2` (proved from `CSSCode.numLogical_kasaiApm_ge` in `PermLift.lean`). -/
theorem kasaiApm_halfRate_overhead_lt_two {J P : ℕ} [NeZero (2 * J)] [NeZero P]
    (hJ : 2 ≤ J) (hP : 1 ≤ P)
    (F G : ZMod (2 * J) → AffinePerm P) (h : KasaiApmActiveOrth J F G) :
    (1 / 2 : ℝ) <
        ((CSSCode.kasaiApm J F G h).toStabCode.numLogical : ℝ) /
          (Fintype.card ((ZMod (2 * J) ⊕ ZMod (2 * J)) × ZMod P) : ℝ) ∧
      (Fintype.card ((ZMod (2 * J) ⊕ ZMod (2 * J)) × ZMod P) : ℝ) /
        ((CSSCode.kasaiApm J F G h).toStabCode.numLogical : ℝ) < 2 := by
  rw [card_kasaiApm]
  have hge := CSSCode.numLogical_kasaiApm_ge F G h
  have hk_gt : 2 * J * P < (CSSCode.kasaiApm J F G h).toStabCode.numLogical := by
    have h4 : 2 * (2 * J) * P = 2 * J * P + 2 * J * P := by ring
    omega
  have hk_gt_real : (2 * (J : ℝ) * (P : ℝ)) <
      ((CSSCode.kasaiApm J F G h).toStabCode.numLogical : ℝ) := by
    exact_mod_cast hk_gt
  have hJP_pos : (0 : ℝ) < (J : ℝ) * (P : ℝ) := by
    have : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcard_pos : (0 : ℝ) < ((2 * (2 * J) * P : ℕ) : ℝ) := by push_cast; linarith
  have hk_pos : (0 : ℝ) < ((CSSCode.kasaiApm J F G h).toStabCode.numLogical : ℝ) := by linarith
  constructor
  · rw [div_lt_div_iff₀ two_pos hcard_pos]
    push_cast
    linarith
  · rw [div_lt_iff₀ hk_pos]
    push_cast
    linarith

/-- **Certified rate and spatial overhead of the Bravyi et al. `GrossCode` (`[[144, 12, ≤ 12]]`)
and `BB18` (`[[18, 4, 4]]`)** (`BivariateBicycle.lean`):
`GrossCode` achieves rate `1 / 12` (overhead `12`), and `BB18` achieves rate `2 / 9` (overhead
`9 / 2`). -/
theorem bivariateBicycle_concrete_overheads :
    (GrossCode.css.toStabCode.numLogical : ℝ) /
        (Fintype.card ((ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) : ℝ) = 1 / 12 ∧
      (Fintype.card ((ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) : ℝ) /
        (GrossCode.css.toStabCode.numLogical : ℝ) = 12 ∧
      (BB18.css.toStabCode.numLogical : ℝ) /
        (Fintype.card ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) : ℝ) = 2 / 9 ∧
      (Fintype.card ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) : ℝ) /
        (BB18.css.toStabCode.numLogical : ℝ) = 9 / 2 := by
  rw [GrossCode.numLogical, GrossCode.card_qubits, BB18.numLogical, BB18.card_qubits]
  norm_num

end ConcreteCodes

end ConstantOverhead
