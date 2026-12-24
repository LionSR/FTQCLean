/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFT
import FTQCLean.FT.Gadgets
import FTQCLean.FT.Threshold.Threshold
import FTQCLean.Semantics.CircuitBridge

/-!
# Fault-tolerant threshold theorems: concatenated overhead, composable HNP bounds, and QICLean
circuit TV thresholds

This file establishes three tightly connected pillars of fault-tolerant quantum computation:

1. **Gottesman Chapter 14 / AGP (`quant-ph/0504218`) Concatenated Threshold &
   Polylogarithmic Overhead
   (`namespace ConcatThreshold`)**:
   - The recursive level-`L` failure bound `levelErr C r p L`
     (`0 ↦ p`, `L + 1 ↦ C * (levelErr) ^ r`), its exact closed-form doubly-exponential identity
     `levelErr_eq` for every `r ≥ 2`, its elementary `r = 2` identity
     `levelErr_two_eq : levelErr C 2 p L = C⁻¹ * (C * p) ^ (2 ^ L)`,
     and the recursive upper-bound lemma `le_levelErr_of_rec`.
   - Direct coupling to `exRec` fault counting (`exRecBad`, `exRec_t_bound`, `exRec_pair_bound`)
     proved from `IsLocalStochastic` and `BadFamily.prob_not_avoiding_le`, yielding the AGP
     threshold `p_th = (A.choose 2)⁻¹` for `t = 1` extended rectangles.
   - Gottesman Theorem 14.1 (`tendsto_zero_levelErr`, `threshold_exists_level`,
     `polylog_overhead`): explicit existence and exact minimality of a concatenation level `L`
     achieving `N * levelErr C 2 p L ≤ ε` below `p < C⁻¹`, together with the sharp polylogarithmic
     gate-overhead bound
     `N * S ^ L ≤ N * (2 * log (N / (C * ε)) / log (1 / (C * p))) ^ (log S / log 2)`.

2. **Total Variation Distance & Composable HNP Fault Tolerance (`namespace ComposableFT`)**:
   - Finite-support total variation distance `tvDist` (agreeing with `statDist`) with metric
     properties, the Data Processing Inequality (`tvDist_pushforward_le`), and the Mixture Coupling
     Lemma (`tvDist_mixture_le`).
   - Heralded-abort output distributions `OptionOutLaw Out` (`none` = abort, `some o` = accepted
     output), lifted ideal laws `liftIdeal`, abort probability `abortProb`, and the sharp bound
     `abortProb_le_tvDist`.
   - Composable fault tolerance `FaultTolerant runWith ideal F` (He–Nguyen–Pattison `2508.08246v2`
     Proposition 5.1; `docs/definitions.md` §3.9), its weight-enumerator TV and abort bounds
     (`FaultTolerant.tv_le`, `FaultTolerant.abortProb_le`, Proposition 5.2), dominance monotonicity
     (`FaultTolerant.mono`), `T`-stage sequential composition (`FaultTolerant.comp_union` and
     explicit Markov-kernel `composeStages_tv_le`, Proposition 4.9), and substitution composition
     (`FaultTolerant.comp_sub`, Proposition 2.8).

3. **End-to-End `QICLean.Circuit` Fault-Tolerant Memory TV Threshold (Roadmap F2 Bridge)**:
   - Defining `decodedOutLaw` directly on `QICLean`'s `QuantumCircuit.Circuit.outcomeProb` of the
     fault-injected circuit `FlatCircuit.toNoisyQICCircuit c Λ f`, we prove via
     `FlatCircuit.dem_sound_law` and `Decoder.IsClusterHalving` (`Peierls.lean`) that every
     cluster-halving (in particular minimum-weight) DEM decoder is `FaultTolerant` with respect to
     the half-faulty connected-cluster bad family
     `BadFamily.halfBad (adjGraph.connectedClustersGE d)`.
   - Deducing the end-to-end qLDPC memory TV threshold `qicCircuit_decoded_tv_le_of_ldpc` below
     `p < (2 * e * Δ)⁻²`, and instantiating it directly on the unrotated surface code memory
     circuit `AFT.surfaceCodeMemoryCircuit m T` on the normalized logical `|0̄⟩` code state
     (`surfaceCode_qicCircuit_decoded_tv_le`, `surfaceCode_qicCircuit_decoded_tv_tendsto_zero`),
     proving exponential decay of the actual `QICLean.Circuit` total variation distance to `0` as
     `m → ∞`.

Sources:
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Chapter 10 (Theorem 10.4) and Chapter 14 (Theorems 14.1, 14.6, 14.7, eqs. (14.54)–(14.59));
* P. Aliferis, D. Gottesman, and J. Preskill, *Quantum accuracy threshold for concatenated
  distance-3 codes*, Quantum Inf. Comput. 6 (2006) 97-165 (`quant-ph/0504218`); D. Gottesman,
  *An introduction to quantum error correction and fault-tolerant quantum computation*
  (`0904.2557v1`), Section 5;
* Z. He, Q. T. Nguyen, and C. A. Pattison, *Composable fault tolerance* (`2508.08246v2`),
  Definition 4.8, Propositions 2.8, 4.9, 5.1, 5.2;
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead* (`1310.2984v3`),
  Theorem 3.

## Main definitions

* `ConcatThreshold.levelErr`: level-`L` recursive concatenated failure bound.
* `ConcatThreshold.exRecBad`: bad family of `(t + 1)`-subsets of an extended rectangle.
* `ComposableFT.tvDist`, `ComposableFT.pushforward`: total variation distance and pushforward.
* `ComposableFT.OptionOutLaw`, `ComposableFT.liftIdeal`, `ComposableFT.abortProb`,
  `ComposableFT.delta`, `ComposableFT.mixedLaw`: heralded-abort output laws.
* `ComposableFT.FaultTolerant`: composable bad-family fault tolerance (HNP Proposition 5.1).
* `ComposableFT.liftStageBad`, `ComposableFT.unionStageBad`, `ComposableFT.bindOptionLaw`,
  `ComposableFT.composeStages`: `T`-stage sequential composition of fault-tolerant gadgets.
* `ComposableFT.decodeDetObs`, `ComposableFT.noisyDecodedReadout`, `ComposableFT.decodedOutLaw`,
  `ComposableFT.mixedDecodedOutLaw`: decoded `QICLean.Circuit` output laws.
* `ComposableFT.cssZeroState`, `ComposableFT.surfaceCodeZeroState`: normalized logical `|0̄⟩`
  stabilizer states.

## Main statements

* `ConcatThreshold.levelErr_eq`, `ConcatThreshold.levelErr_two_eq`,
  `ConcatThreshold.le_levelErr_of_rec`: doubly-exponential closed forms and recurrence comparison.
* `ConcatThreshold.exRec_t_bound`, `ConcatThreshold.exRec_pair_bound`: `exRec` fault counting via
  `BadFamily.prob_not_avoiding_le`.
* `ConcatThreshold.tendsto_zero_levelErr`, `ConcatThreshold.threshold_exists_level`,
  `ConcatThreshold.polylog_overhead`, `ConcatThreshold.exists_level_polylog_overhead`: Gottesman
  Theorem 14.1 threshold existence and exact polylogarithmic overhead.
* `ComposableFT.tvDist_pushforward_le`, `ComposableFT.tvDist_mixture_le`,
  `ComposableFT.abortProb_le_tvDist`: TV distance DPI, mixture coupling, and abort bound.
* `ComposableFT.FaultTolerant.tv_le`, `ComposableFT.FaultTolerant.abortProb_le`,
  `ComposableFT.FaultTolerant.mono`, `ComposableFT.FaultTolerant.comp_union`,
  `ComposableFT.composeStages_tv_le`, `ComposableFT.FaultTolerant.comp_sub`: HNP Propositions 2.8,
  4.9, 5.1, 5.2.
* `ComposableFT.decodedOutLaw_faultTolerant`, `ComposableFT.qicCircuit_decoded_tv_le_of_ldpc`,
  `ComposableFT.qicCircuit_decoded_tv_le_of_isStateDeterministic`: end-to-end `QICLean.Circuit`
  qLDPC memory TV thresholds via `dem_sound_law` and `Peierls`.
* `ComposableFT.surfaceCode_qicCircuit_decoded_tv_le`,
  `ComposableFT.surfaceCode_qicCircuit_decoded_tv_tendsto_zero`: exponential decay to `0` of the
  actual `QICLean.Circuit` TV distance on the unrotated surface code memory circuit.

## Not formalized

Part 1 is the arithmetic of the threshold theorem: the bounds are on the recursion `levelErr`
and on `exRec` fault counting, and no theorem here shows that a level-`L` concatenated simulation
of a circuit fails with probability at most `levelErr C 2 p L`. The simulation statements of
Gottesman Chapter 14 are in `FTQCLean.FT.ExRec`. In Part 2, `FaultTolerant` is a definition (exact
ideal output on every fault set avoiding the bad family); the results proved are its consequences
and its composition rules, and it is established for concrete protocols only in Part 3.
-/

open Finset

/-! ## Part 1: Gottesman Chapter 14 / AGP Concatenated Threshold & Polylogarithmic Overhead -/

namespace ConcatThreshold

/-- Level-`L` recursive failure bound for a concatenated fault-tolerant code whose level-reduction
recurrence satisfies `p_{L+1} ≤ C * p_L ^ r` (with `r = t + 1 ≥ 2`; canonical `r = 2` for
`t = 1` AGP extended rectangles). -/
def levelErr (C : ℝ) (r : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | L + 1 => C * (levelErr C r p L) ^ r

@[simp]
theorem levelErr_zero (C : ℝ) (r : ℕ) (p : ℝ) : levelErr C r p 0 = p :=
  rfl

@[simp]
theorem levelErr_succ (C : ℝ) (r : ℕ) (p : ℝ) (L : ℕ) :
    levelErr C r p (L + 1) = C * (levelErr C r p L) ^ r :=
  rfl

/-- `levelErr C r p L` is the `L`-th iterate of `q ↦ C * q ^ r` applied to `p`. -/
theorem levelErr_eq_iterate (C : ℝ) (r : ℕ) (p : ℝ) (L : ℕ) :
    levelErr C r p L = (fun q : ℝ => C * q ^ r)^[L] p := by
  induction L with
  | zero => rfl
  | succ L ih => rw [levelErr_succ, ih, Function.iterate_succ_apply']

/-- `levelErr C r p L` is nonnegative whenever `0 ≤ C` and `0 ≤ p`. -/
theorem levelErr_nonneg {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (r L : ℕ) :
    0 ≤ levelErr C r p L := by
  induction L with
  | zero => exact hp
  | succ L ih => exact mul_nonneg hC (pow_nonneg ih r)

/-- **Exact Closed-Form Doubly-Exponential Identity** (Gottesman Chapter 14 / AGP): for any `C > 0`
and `r ≥ 2`, the `L`-th level error rate equals
`C ^ (-1 / (r - 1)) * (C ^ (1 / (r - 1)) * p) ^ (r ^ L)`. -/
theorem levelErr_eq {C : ℝ} {r : ℕ} (hC : 0 < C) (hr : 2 ≤ r) (p : ℝ) (L : ℕ) :
    levelErr C r p L =
      C ^ (-(1 : ℝ) / ((r : ℝ) - 1)) * (C ^ ((1 : ℝ) / ((r : ℝ) - 1)) * p) ^ (r ^ L) := by
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  induction L with
  | zero =>
    rw [levelErr_zero, pow_zero, pow_one, ← mul_assoc, ← Real.rpow_add hC]
    have hzero : -(1 : ℝ) / ((r : ℝ) - 1) + (1 : ℝ) / ((r : ℝ) - 1) = 0 := by ring
    rw [hzero, Real.rpow_zero, one_mul]
  | succ L ih =>
    rw [levelErr_succ, ih, mul_pow, ← pow_mul, ← pow_succ, ← mul_assoc]
    congr 1
    have hexp : (1 : ℝ) + (-(1 : ℝ) / ((r : ℝ) - 1)) * (r : ℝ) = -(1 : ℝ) / ((r : ℝ) - 1) := by
      field_simp [hr1]
      ring
    calc C * (C ^ (-(1 : ℝ) / ((r : ℝ) - 1))) ^ r
        = C ^ (1 : ℝ) * (C ^ (-(1 : ℝ) / ((r : ℝ) - 1))) ^ (r : ℝ) := by
            rw [Real.rpow_one, Real.rpow_natCast]
      _ = C ^ (1 : ℝ) * C ^ ((-(1 : ℝ) / ((r : ℝ) - 1)) * (r : ℝ)) := by
            rw [← Real.rpow_mul hC.le]
      _ = C ^ ((1 : ℝ) + (-(1 : ℝ) / ((r : ℝ) - 1)) * (r : ℝ)) := by
            rw [← Real.rpow_add hC]
      _ = C ^ (-(1 : ℝ) / ((r : ℝ) - 1)) := by rw [hexp]

/-- **Canonical `r = 2` (`t = 1` AGP `exRec`) Closed-Form Identity** (Gottesman eq. (14.57)):
`levelErr C 2 p L = C⁻¹ * (C * p) ^ (2 ^ L)`, proved by elementary algebra without real powers. -/
theorem levelErr_two_eq {C : ℝ} (hC : C ≠ 0) (p : ℝ) (L : ℕ) :
    levelErr C 2 p L = C⁻¹ * (C * p) ^ (2 ^ L) := by
  induction L with
  | zero =>
    rw [levelErr_zero, pow_zero, pow_one, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  | succ L ih =>
    rw [levelErr_succ, ih, mul_pow, ← pow_mul, ← pow_succ, ← mul_assoc]
    congr 1
    field_simp [hC]

/-- **Recursive Upper-Bound Lemma**: any nonnegative sequence `ε` with `ε 0 ≤ p` and
`ε (L + 1) ≤ C * (ε L) ^ r` is bounded at every level `L` by `levelErr C r p L`. -/
theorem le_levelErr_of_rec {C p : ℝ} {r : ℕ} {ε : ℕ → ℝ}
    (hC : 0 ≤ C) (hε0 : ∀ L, 0 ≤ ε L)
    (hbase : ε 0 ≤ p) (hrec : ∀ L, ε (L + 1) ≤ C * (ε L) ^ r) (L : ℕ) :
    ε L ≤ levelErr C r p L := by
  induction L with
  | zero => exact hbase
  | succ L ih =>
    calc ε (L + 1) ≤ C * (ε L) ^ r := hrec L
      _ ≤ C * (levelErr C r p L) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hε0 L) ih r) hC
      _ = levelErr C r p (L + 1) := rfl

/-- Closed-form quadratic recurrence bound (`r = 2`): if `0 < C`, `0 ≤ ε L`, `ε 0 ≤ p`, and
`ε (L + 1) ≤ C * (ε L) ^ 2`, then `ε L ≤ C⁻¹ * (C * p) ^ (2 ^ L)`. -/
theorem le_inv_mul_pow_of_rec_two {C p : ℝ} {ε : ℕ → ℝ}
    (hC : 0 < C) (hε0 : ∀ L, 0 ≤ ε L)
    (hbase : ε 0 ≤ p) (hrec : ∀ L, ε (L + 1) ≤ C * (ε L) ^ 2) (L : ℕ) :
    ε L ≤ C⁻¹ * (C * p) ^ (2 ^ L) := by
  rw [← levelErr_two_eq hC.ne' p L]
  exact le_levelErr_of_rec hC.le hε0 hbase hrec L

/-! ### Coupling to extended-rectangle (`exRec`) fault counting via `BadFamily` -/

/-- The bad family of all `(t + 1)`-element subsets of an extended rectangle `R`: a fault path
fails to avoid `exRecBad R t` if and only if at least `t + 1` locations of `R` are faulty. -/
def exRecBad {Ω : Type*} [DecidableEq Ω] (R : Finset Ω) (t : ℕ) : BadFamily Ω :=
  R.powersetCard (t + 1)

/-- A fault path `Φ` fails to avoid `exRecBad R t` if and only if `t + 1 ≤ #(Φ ∩ R)`. -/
theorem not_avoiding_exRecBad_iff {Ω : Type*} [DecidableEq Ω] (R : Finset Ω) (t : ℕ)
    (Φ : Finset Ω) :
    ¬ (exRecBad R t).Avoiding Φ ↔ t + 1 ≤ (Φ ∩ R).card := by
  rw [BadFamily.not_avoiding_iff]
  simp only [exRecBad, mem_powersetCard]
  constructor
  · rintro ⟨S, ⟨hSR, hcard⟩, hSΦ⟩
    exact hcard ▸ card_le_card (subset_inter hSΦ hSR)
  · intro hle
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hle
    exact ⟨S, ⟨hS.trans inter_subset_right, hcard⟩, hS.trans inter_subset_left⟩

/-- Weight-enumerator bound for `exRecBad R t`: if `R` has at most `A` locations, each with rate
in `[0, p]`, then `(exRecBad R t).enumerator q ≤ A.choose (t + 1) * p ^ (t + 1)`. -/
theorem enumerator_exRecBad_le {Ω : Type*} [DecidableEq Ω] (R : Finset Ω) {A t : ℕ}
    {q : Ω → ℝ} {p : ℝ} (hA : R.card ≤ A) (hq0 : ∀ l ∈ R, 0 ≤ q l)
    (hq : ∀ l ∈ R, q l ≤ p) (hp : 0 ≤ p) :
    (exRecBad R t).enumerator q ≤ (A.choose (t + 1) : ℝ) * p ^ (t + 1) := by
  unfold BadFamily.enumerator exRecBad
  calc ∑ S ∈ R.powersetCard (t + 1), ∏ l ∈ S, q l
      ≤ ∑ _S ∈ R.powersetCard (t + 1), p ^ (t + 1) := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨hSR, hcard⟩ := mem_powersetCard.mp hS
        calc ∏ l ∈ S, q l
            ≤ ∏ _l ∈ S, p := prod_le_prod₀ (fun l hl => hq0 l (hSR hl)) fun l hl => hq l (hSR hl)
          _ = p ^ (t + 1) := by rw [prod_const, hcard]
    _ = ((R.card.choose (t + 1)) : ℝ) * p ^ (t + 1) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (A.choose (t + 1) : ℝ) * p ^ (t + 1) := by
        gcongr

/-- **Extended-rectangle `(t + 1)`-fault counting bound** (Gottesman eq. (14.29), proved directly
from `IsLocalStochastic` and `BadFamily.prob_not_avoiding_le`): if an `exRec` has at most `A`
fault locations, each failing with rate at most `p`, then the probability that `≥ t + 1` locations
fail is at most `A.choose (t + 1) * p ^ (t + 1)`. -/
theorem exRec_t_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Finset Ω → ℝ} {q : Ω → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w q) (R : Finset Ω) {A t : ℕ}
    (hA : R.card ≤ A) (hq : ∀ l ∈ R, q l ≤ p) (hp : 0 ≤ p) :
    ∑ Φ with t + 1 ≤ (Φ ∩ R).card, w Φ ≤ (A.choose (t + 1) : ℝ) * p ^ (t + 1) := by
  have hsum :
      (∑ Φ with t + 1 ≤ (Φ ∩ R).card, w Φ) = ∑ Φ with ¬ (exRecBad R t).Avoiding Φ, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp [not_avoiding_exRecBad_iff]
  rw [hsum]
  exact (BadFamily.prob_not_avoiding_le hw (exRecBad R t)).trans
    (enumerator_exRecBad_le R hA (fun l _ => hw.rate_nonneg l) hq hp)

/-- **AGP extended-rectangle pair-counting bound (`t = 1`)** (Aliferis–Gottesman–Preskill;
Gottesman eq. (14.54)): in an `exRec` with at most `A` fault locations of rate at most `p`, the
probability that `≥ 2` locations fail is at most `A.choose 2 * p ^ 2`, giving the AGP threshold
`p_th = (A.choose 2)⁻¹`. -/
theorem exRec_pair_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Finset Ω → ℝ} {q : Ω → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w q) (R : Finset Ω) {A : ℕ}
    (hA : R.card ≤ A) (hq : ∀ l ∈ R, q l ≤ p) (hp : 0 ≤ p) :
    ∑ Φ with 2 ≤ (Φ ∩ R).card, w Φ ≤ (A.choose 2 : ℝ) * p ^ 2 :=
  exRec_t_bound hw R (t := 1) hA hq hp

/-- Connecting `exRec_pair_bound` to `Gadget.exRec_correct`: for a `t`-fault-tolerant extended
rectangle (`EC₁`, `Ga`, `EC₂`) whose fault locations form `R` with `#R ≤ A`, any fault path
avoiding `exRecBad R t` has at most `t` faults in `R`, so `Gadget.exRec_correct` applies; the
complementary failure probability is bounded by `A.choose (t + 1) * p ^ (t + 1)`. -/
theorem exRec_correct_on_avoiding {ι lam κ Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] [DecidableEq Ω]
    {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {t r s₁ s₂ s₃ : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {op₁ op₂ op₃ : Matrix (ι → F2) (ι → F2) ℂ}
    {R Φ : Finset Ω}
    (havoid : (exRecBad R t).Avoiding Φ)
    (hs_le : s₁ + s₂ + s₃ ≤ (Φ ∩ R).card)
    (h₁ : Gadget.IsEC F z t op₁ s₁) (h₂ : Gadget.IsGa F z t U_L op₂ s₂)
    (h₃ : Gadget.IsEC F z t op₃ s₃) (hr : r + s₁ ≤ t) :
    Gadget.MapsErrorSpace S r s₃ (op₃ * op₂ * op₁) ∧
      Gadget.IdealDecodeCorrect F z r U_L (op₃ * op₂ * op₁) := by
  have hcard : (Φ ∩ R).card ≤ t := by
    have hnot : ¬ t + 1 ≤ (Φ ∩ R).card := by
      rw [← not_avoiding_exRecBad_iff]
      exact not_not.mpr havoid
    omega
  exact Gadget.exRec_correct h₁ h₂ h₃ hr (hs_le.trans hcard)

/-! ### Gottesman Theorem 14.1: Doubly-exponential decay, threshold, and polylog overhead -/

/-- **Doubly-exponential decay to `0` (`r = 2`)**: whenever `0 < C` and `0 ≤ p < C⁻¹`, the level-`L`
error rate `levelErr C 2 p L` converges to `0` as `L → ∞`. -/
theorem tendsto_zero_levelErr {C p : ℝ} (hC : 0 < C) (hp0 : 0 ≤ p) (hp : p < C⁻¹) :
    Filter.Tendsto (fun L : ℕ => levelErr C 2 p L) Filter.atTop (nhds 0) := by
  have hCp0 : 0 ≤ C * p := mul_nonneg hC.le hp0
  have hCp1 : C * p < 1 := by
    calc C * p < C * C⁻¹ := mul_lt_mul_of_pos_left hp hC
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have h2pow : Filter.Tendsto (fun L : ℕ => 2 ^ L) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun L => (Nat.lt_two_pow_self (n := L)).le) Filter.tendsto_id
  have hpow : Filter.Tendsto (fun L : ℕ => (C * p) ^ (2 ^ L)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hCp0 hCp1).comp h2pow
  have hlim : Filter.Tendsto (fun L : ℕ => C⁻¹ * (C * p) ^ (2 ^ L)) Filter.atTop (nhds 0) := by
    simpa using hpow.const_mul C⁻¹
  simpa only [levelErr_two_eq hC.ne' p] using hlim

/-- **Doubly-exponential decay to `0` (general `r ≥ 2`)**: whenever `0 < C`, `0 ≤ p`, and
`C * p ^ (r - 1) < 1`, `levelErr C r p L → 0` as `L → ∞`. -/
theorem tendsto_zero_levelErr_gen {C p : ℝ} {r : ℕ} (hC : 0 < C) (hr : 2 ≤ r)
    (hp0 : 0 ≤ p) (hθ : C * p ^ (r - 1) < 1) :
    Filter.Tendsto (fun L : ℕ => levelErr C r p L) Filter.atTop (nhds 0) := by
  have hr1_pos : 0 < r - 1 := by omega
  have hr1_ne : (r - 1 : ℕ) ≠ 0 := hr1_pos.ne'
  have hbase0 : 0 ≤ C ^ ((1 : ℝ) / ((r : ℝ) - 1)) * p :=
    mul_nonneg (Real.rpow_nonneg hC.le _) hp0
  have hbase1 : C ^ ((1 : ℝ) / ((r : ℝ) - 1)) * p < 1 := by
    have hpow_lt : (C ^ ((1 : ℝ) / ((r : ℝ) - 1)) * p) ^ (r - 1) < 1 ^ (r - 1) := by
      rw [mul_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hC.le]
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ r by omega))
      have hne : (r : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      rw [hcast, one_div, inv_mul_cancel₀ hne, Real.rpow_one]
      exact hθ
    by_contra hge
    push Not at hge
    have : 1 ^ (r - 1) ≤ (C ^ ((1 : ℝ) / ((r : ℝ) - 1)) * p) ^ (r - 1) :=
      pow_le_pow_left₀ zero_le_one hge (r - 1)
    linarith
  have hrpow : Filter.Tendsto (fun L : ℕ => r ^ L) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun L => ?_) Filter.tendsto_id
    exact le_trans (Nat.lt_two_pow_self (n := L)).le (Nat.pow_le_pow_left hr L)
  have hpow :
      Filter.Tendsto (fun L : ℕ => (C ^ ((1 : ℝ) / ((r : ℝ) - 1)) * p) ^ (r ^ L))
        Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hbase0 hbase1).comp hrpow
  have hlim := hpow.const_mul (C ^ (-(1 : ℝ) / ((r : ℝ) - 1)))
  rw [mul_zero] at hlim
  simpa only [levelErr_eq hC hr p] using hlim

/-- Exact logarithmic characterization of the target circuit-failure inequality
`N * levelErr C 2 p L ≤ ε` (Gottesman eq. (14.58)): for `N ≥ 1`, `ε > 0`, `C > 0`, and
`0 < p < C⁻¹`, the bound holds if and only if `log (N / (C * ε)) / log (1 / (C * p)) ≤ 2 ^ L`. -/
theorem levelErr_two_mul_le_iff {N L : ℕ} {ε C p : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hC : 0 < C) (hp0 : 0 < p) (hp : p < C⁻¹) :
    (N : ℝ) * levelErr C 2 p L ≤ ε ↔
      Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p)) ≤ (2 : ℝ) ^ L := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCp0 : 0 < C * p := mul_pos hC hp0
  have hCp1 : C * p < 1 := by
    calc C * p < C * C⁻¹ := mul_lt_mul_of_pos_left hp hC
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have hlogCp_neg : Real.log (C * p) < 0 := Real.log_neg hCp0 hCp1
  have hlog_eq :
      Real.log (C * ε / (N : ℝ)) / Real.log (C * p) =
        Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p)) := by
    rw [← neg_div_neg_eq, ← Real.log_inv, ← Real.log_inv, inv_div, one_div]
  rw [levelErr_two_eq hC.ne' p L]
  have h1 : (N : ℝ) * (C⁻¹ * (C * p) ^ (2 ^ L)) ≤ ε ↔ (C * p) ^ (2 ^ L) ≤ C * ε / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hC.le
      calc (C * p) ^ (2 ^ L) * (N : ℝ)
          = C * ((N : ℝ) * (C⁻¹ * (C * p) ^ (2 ^ L))) := by field_simp [hC.ne']
        _ ≤ C * ε := hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)
      calc (N : ℝ) * (C⁻¹ * (C * p) ^ (2 ^ L))
          = C⁻¹ * ((C * p) ^ (2 ^ L) * (N : ℝ)) := by ring
        _ ≤ C⁻¹ * (C * ε) := hmul
        _ = ε := by field_simp [hC.ne']
  rw [h1, ← Real.log_le_log_iff (pow_pos hCp0 _) (div_pos (mul_pos hC hε) hN_pos),
    Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, ← div_le_iff_of_neg hlogCp_neg, hlog_eq]

/-- **Gottesman Theorem 14.1 (Part 1 — Existence of explicit concatenation level)**, the
arithmetic step: for any ideal
circuit of `N ≥ 1` locations, target total failure probability `ε > 0`, `exRec` constant `C > 0`,
and physical error rate `0 ≤ p < C⁻¹`, there exists an explicit concatenation level `L` such that
`N * levelErr C 2 p L ≤ ε`. -/
theorem threshold_exists_level {N : ℕ} {ε C p : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hC : 0 < C) (hp0 : 0 ≤ p) (hp : p < C⁻¹) :
    ∃ L : ℕ, (N : ℝ) * levelErr C 2 p L ≤ ε := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · exact ⟨0, by simp [hε.le]⟩
  · set x : ℝ := max 1 (Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p)))
    have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨⌈Real.logb 2 x⌉₊, ?_⟩
    rw [levelErr_two_mul_le_iff hN hε hC hp_pos hp]
    calc Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))
        ≤ x := le_max_right _ _
      _ = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = (2 : ℝ) ^ ⌈Real.logb 2 x⌉₊ := Real.rpow_natCast 2 _

/-- **Gottesman Theorem 14.1 (Part 2 — Minimal level & exact polylogarithmic gate overhead)**, the
arithmetic step:
given an ideal circuit of `N ≥ 1` locations, target total error `0 < ε`, `exRec` pair-count
constant `C > 0`, overhead factor per level `S ≥ 2`, and physical error rate `0 < p < C⁻¹` in the
nontrivial regime `1 / (C * p) ≤ N / (C * ε)`, the explicit concatenation level
`L = ⌈log₂ (log (N / (C * ε)) / log (1 / (C * p)))⌉₊` is the exact minimal level achieving
`N * levelErr C 2 p L ≤ ε`, satisfies
`2 ^ L ≤ 2 * (log (N / (C * ε)) / log (1 / (C * p)))`, and yields the polylogarithmic gate
overhead bound
`N * S ^ L ≤ N * (2 * log (N / (C * ε)) / log (1 / (C * p))) ^ (log S / log 2)`. -/
theorem polylog_overhead {N S : ℕ} {ε C p : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hC : 0 < C) (hS : 2 ≤ S)
    (hp0 : 0 < p) (hp : p < C⁻¹)
    (hregime : 1 / (C * p) ≤ (N : ℝ) / (C * ε)) :
    let L : ℕ := ⌈Real.logb 2 (Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p)))⌉₊
    (∀ L' : ℕ, (N : ℝ) * levelErr C 2 p L' ≤ ε ↔ L ≤ L') ∧
      (N : ℝ) * levelErr C 2 p L ≤ ε ∧
      ((2 ^ L : ℕ) : ℝ) ≤ 2 * (Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))) ∧
      (N : ℝ) * (S : ℝ) ^ L ≤
        (N : ℝ) *
          (2 * Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))) ^
            (Real.log (S : ℝ) / Real.log 2) := by
  set x : ℝ := Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))
  set L : ℕ := ⌈Real.logb 2 x⌉₊
  have hCp0 : 0 < C * p := mul_pos hC hp0
  have hCp1 : C * p < 1 := by
    calc C * p < C * C⁻¹ := mul_lt_mul_of_pos_left hp hC
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have hinv_gt1 : 1 < 1 / (C * p) := one_lt_one_div hCp0 hCp1
  have hlog_den_pos : 0 < Real.log (1 / (C * p)) := Real.log_pos hinv_gt1
  have hlog_le : Real.log (1 / (C * p)) ≤ Real.log ((N : ℝ) / (C * ε)) :=
    Real.log_le_log (by positivity) hregime
  have hx1 : 1 ≤ x := (one_le_div hlog_den_pos).2 hlog_le
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hlogb_nonneg : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two hx1
  have hmin : ∀ L' : ℕ, (N : ℝ) * levelErr C 2 p L' ≤ ε ↔ L ≤ L' := by
    intro L'
    rw [levelErr_two_mul_le_iff hN hε hC hp0 hp]
    have hrpow : x ≤ (2 : ℝ) ^ L' ↔ Real.logb 2 x ≤ (L' : ℝ) := by
      calc x ≤ (2 : ℝ) ^ L'
          ↔ (2 : ℝ) ^ Real.logb 2 x ≤ (2 : ℝ) ^ (L' : ℝ) := by
              rw [Real.rpow_logb two_pos (by norm_num) hx0, Real.rpow_natCast]
        _ ↔ Real.logb 2 x ≤ (L' : ℝ) := Real.rpow_le_rpow_left_iff one_lt_two
    rw [hrpow, ← Nat.ceil_le]
  have h2L_le : ((2 ^ L : ℕ) : ℝ) ≤ 2 * x := by
    have hL_le : (L : ℝ) ≤ Real.logb 2 x + 1 := (Nat.ceil_lt_add_one hlogb_nonneg).le
    calc ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ (L : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (Real.logb 2 x + 1) := Real.rpow_le_rpow_of_exponent_le one_le_two hL_le
      _ = (2 : ℝ) ^ Real.logb 2 x * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add two_pos _ _
      _ = 2 * x := by rw [Real.rpow_logb two_pos (by norm_num) hx0, Real.rpow_one, mul_comm]
  have hoverhead :
      (N : ℝ) * (S : ℝ) ^ L ≤
        (N : ℝ) *
          (2 * Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))) ^
            (Real.log (S : ℝ) / Real.log 2) := by
    have hS_ge2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_nonneg : 0 ≤ Real.log (S : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
    have hSL_eq : (S : ℝ) ^ L = (((2 ^ L : ℕ) : ℝ)) ^ (Real.log (S : ℝ) / Real.log 2) := by
      have h2L_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
      rw [← Real.rpow_natCast (S : ℝ) L, Real.rpow_def_of_pos hS_pos,
        Real.rpow_def_of_pos h2L_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      congr 1
      field_simp [hlog2_pos.ne']
    have h2x_eq : 2 * x = 2 * Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p)) :=
      (mul_div_assoc 2 _ _).symm
    rw [hSL_eq, ← h2x_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) h2L_le hexp_nonneg) (Nat.cast_nonneg N)
  exact ⟨hmin, (hmin L).mpr le_rfl, h2L_le, hoverhead⟩

/-- Existential form of **Gottesman Theorem 14.1**: below threshold `0 < p < C⁻¹`, there exists a
concatenation level `L` achieving `N * levelErr C 2 p L ≤ ε` with exact polylogarithmic overhead
`N * S ^ L ≤ N * (2 * log (N / (C * ε)) / log (1 / (C * p))) ^ (log S / log 2)`. -/
theorem exists_level_polylog_overhead {N S : ℕ} {ε C p : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hC : 0 < C) (hS : 2 ≤ S)
    (hp0 : 0 < p) (hp : p < C⁻¹)
    (hregime : 1 / (C * p) ≤ (N : ℝ) / (C * ε)) :
    ∃ L : ℕ,
      (N : ℝ) * levelErr C 2 p L ≤ ε ∧
      ((2 ^ L : ℕ) : ℝ) ≤ 2 * (Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))) ∧
      (N : ℝ) * (S : ℝ) ^ L ≤
        (N : ℝ) *
          (2 * Real.log ((N : ℝ) / (C * ε)) / Real.log (1 / (C * p))) ^
            (Real.log (S : ℝ) / Real.log 2) := by
  obtain ⟨_, herr, h2L, hov⟩ := polylog_overhead hN hε hC hS hp0 hp hregime
  exact ⟨_, herr, h2L, hov⟩

/-- **AGP Concatenated Threshold Specialization (`C = A.choose 2`)**: for `t = 1` extended
rectangles with `A ≥ 2` fault locations, any physical error rate below the AGP threshold
`p_th = (A.choose 2)⁻¹` achieves doubly-exponential suppression `levelErr (A.choose 2) 2 p L → 0`
and `N * levelErr (A.choose 2) 2 p L ≤ ε` for some `L`, for any `ε > 0` and circuit size `N ≥ 1`.
This is a statement about the recursion `levelErr`; that the level-`L` simulation of a circuit
fails with probability at most `levelErr (A.choose 2) 2 p L` is not proved here. -/
theorem agp_concatenated_threshold {A N : ℕ} {ε p : ℝ}
    (hA : 2 ≤ A) (hN : 1 ≤ N) (hε : 0 < ε)
    (hp0 : 0 ≤ p) (hp : p < (A.choose 2 : ℝ)⁻¹) :
    Filter.Tendsto (fun L : ℕ => levelErr (A.choose 2 : ℝ) 2 p L) Filter.atTop (nhds 0) ∧
      ∃ L : ℕ, (N : ℝ) * levelErr (A.choose 2 : ℝ) 2 p L ≤ ε := by
  have hC : (0 : ℝ) < (A.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hA)
  exact ⟨tendsto_zero_levelErr hC hp0 hp, threshold_exists_level hN hε hC hp0 hp⟩

end ConcatThreshold

/-! ## Part 2: Total Variation Distance & Composable HNP Fault Tolerance -/

namespace ComposableFT

/-! ### Total variation distance, Data Processing Inequality, and Mixture Coupling -/

section TVDist

variable {α β ι : Type*} [Fintype α]

/-- Total variation distance between two real-valued distributions on a finite type `α`:
half of their `ℓ¹` distance. On probability distributions it lies in `[0, 1]` and agrees
definitionally with `statDist`. -/
noncomputable def tvDist (μ ν : α → ℝ) : ℝ :=
  (1 / 2) * ∑ x, |μ x - ν x|

theorem tvDist_eq_statDist (μ ν : α → ℝ) : tvDist μ ν = statDist μ ν :=
  rfl

theorem tvDist_nonneg (μ ν : α → ℝ) : 0 ≤ tvDist μ ν :=
  statDist_nonneg μ ν

@[simp]
theorem tvDist_self (μ : α → ℝ) : tvDist μ μ = 0 :=
  statDist_self μ

theorem tvDist_comm (μ ν : α → ℝ) : tvDist μ ν = tvDist ν μ :=
  statDist_comm μ ν

theorem tvDist_triangle (μ ν ξ : α → ℝ) : tvDist μ ξ ≤ tvDist μ ν + tvDist ν ξ :=
  statDist_triangle μ ν ξ

theorem tvDist_le_one {μ ν : α → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDist μ ν ≤ 1 :=
  statDist_le_one hμ hν

theorem tvDist_le_one' {μ ν : α → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) :
    tvDist μ ν ≤ 1 :=
  statDist_le_one ⟨hμ0, hμ1⟩ ⟨hν0, hν1⟩

/-- Pushforward (marginal / classical post-processing) of a finite distribution `μ` along a
deterministic map `g : α → β`. -/
def pushforward [DecidableEq β] (g : α → β) (μ : α → ℝ) (y : β) : ℝ :=
  ∑ x with g x = y, μ x

/-- The pushforward of a probability distribution is a probability distribution. -/
theorem isProbDist_pushforward [Fintype β] [DecidableEq β] (g : α → β) {μ : α → ℝ}
    (hμ : IsProbDist μ) : IsProbDist (pushforward g μ) where
  nonneg _ := sum_nonneg fun x _ => hμ.nonneg x
  sum_eq_one := by
    unfold pushforward
    rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _), hμ.sum_eq_one]

/-- **Data Processing Inequality**: deterministic post-processing along `g : α → β` cannot increase
total variation distance. -/
theorem tvDist_pushforward_le [Fintype β] [DecidableEq β] (g : α → β) (μ ν : α → ℝ) :
    tvDist (pushforward g μ) (pushforward g ν) ≤ tvDist μ ν :=
  statDist_map_le g μ ν

/-- **Mixture Coupling Lemma (predicate form)**: if `μ = ∑ f, w f • μ_f` is a mixture of
probability distributions agreeing with `ν` outside a bad event `bad`, then
`tvDist μ ν ≤ ∑ f with bad f, w f`. -/
theorem tvDist_mixture_le_pred [Fintype ι] {w : ι → ℝ} (hw0 : ∀ f, 0 ≤ w f)
    (hw1 : ∑ f, w f = 1) {μ : ι → α → ℝ} (hμ : ∀ f, IsProbDist (μ f))
    {ν : α → ℝ} (hν : IsProbDist ν) (bad : ι → Prop) [DecidablePred bad]
    (hgood : ∀ f, ¬ bad f → μ f = ν) :
    tvDist (fun x => ∑ f, w f * μ f x) ν ≤ ∑ f with bad f, w f :=
  statDist_mixture_le hw0 hw1 hμ hν bad hgood

/-- **Mixture Coupling Lemma (`Finset` form)**: if `μ = ∑ f, w f • μ_f` is a mixture of
probability distributions agreeing with `ν` for every `f ∉ B`, then
`tvDist μ ν ≤ ∑ f ∈ B, w f`. -/
theorem tvDist_mixture_le [Fintype ι] {w : ι → ℝ} (hw0 : ∀ f, 0 ≤ w f)
    (hw1 : ∑ f, w f = 1) {μ : ι → α → ℝ} (hμ : ∀ f, IsProbDist (μ f))
    {ν : α → ℝ} (hν : IsProbDist ν) (B : Finset ι)
    (hgood : ∀ f, f ∉ B → μ f = ν) :
    tvDist (fun x => ∑ f, w f * μ f x) ν ≤ ∑ f ∈ B, w f := by
  classical
  have h := tvDist_mixture_le_pred hw0 hw1 hμ hν (fun f => f ∈ B) hgood
  have hfilt : (univ.filter fun f : ι => f ∈ B) = B := by
    ext f
    simp
  rwa [hfilt] at h

end TVDist

/-! ### Heralded-abort output laws (`OptionOutLaw`) and point masses (`delta`) -/

section OptionLaws

variable {Out : Type*}

/-- Output probability distribution on `Option Out`, where `none` represents a heralded abort or
decoding failure and `some o` represents accepted output `o` (`docs/definitions.md` §3.9). -/
abbrev OptionOutLaw (Out : Type*) := Option Out → ℝ

/-- Lift an ideal output distribution on `Out` to `Option Out` with zero abort probability. -/
def liftIdeal (ideal : Out → ℝ) : OptionOutLaw Out
  | none => 0
  | some o => ideal o

@[simp]
theorem liftIdeal_none (ideal : Out → ℝ) : liftIdeal ideal none = 0 :=
  rfl

@[simp]
theorem liftIdeal_some (ideal : Out → ℝ) (o : Out) : liftIdeal ideal (some o) = ideal o :=
  rfl

/-- Lifting a probability distribution on `Out` yields a probability distribution on
`Option Out`. -/
theorem isProbDist_liftIdeal [Fintype Out] {ideal : Out → ℝ} (h : IsProbDist ideal) :
    IsProbDist (liftIdeal ideal) where
  nonneg
    | none => le_rfl
    | some o => h.nonneg o
  sum_eq_one := by
    rw [Fintype.sum_option, liftIdeal_none, zero_add]
    exact h.sum_eq_one

/-- Heralded abort probability of an `OptionOutLaw`: the probability mass placed on `none`. -/
def abortProb (law : OptionOutLaw Out) : ℝ :=
  law none

@[simp]
theorem abortProb_liftIdeal (ideal : Out → ℝ) : abortProb (liftIdeal ideal) = 0 :=
  rfl

/-- **Abort probability is bounded by total variation distance**: for any valid probability
distributions `law` on `Option Out` and `ideal` on `Out`,
`law none ≤ tvDist law (liftIdeal ideal)`. -/
theorem abortProb_le_tvDist [Fintype Out] {law : OptionOutLaw Out} {ideal : Out → ℝ}
    (hlaw : IsProbDist law) (hideal : IsProbDist ideal) :
    abortProb law ≤ tvDist law (liftIdeal ideal) := by
  have hmass : ∑ x : Option Out, law x = ∑ x : Option Out, liftIdeal ideal x := by
    rw [hlaw.sum_eq_one, (isProbDist_liftIdeal hideal).sum_eq_one]
  have habs := abs_sum_sub_le_statDist hmass ({none} : Finset (Option Out))
  simp only [sum_singleton, liftIdeal_none, sub_zero, abs_of_nonneg (hlaw.nonneg none)] at habs
  exact habs

/-- Point-mass (Dirac delta) probability distribution at `a : α`. -/
def delta {α : Type*} [DecidableEq α] (a : α) : α → ℝ :=
  fun x => if x = a then 1 else 0

@[simp]
theorem delta_self {α : Type*} [DecidableEq α] (a : α) : delta a a = 1 :=
  ite_eq_left rfl

theorem delta_of_ne {α : Type*} [DecidableEq α] {a x : α} (h : x ≠ a) : delta a x = 0 :=
  ite_eq_right h

theorem isProbDist_delta {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    IsProbDist (delta a) where
  nonneg x := by
    unfold delta
    split_ifs <;> norm_num
  sum_eq_one := by
    unfold delta
    simp

/-- Lifting `delta o` on `Out` equals `delta (some o)` on `Option Out`. -/
theorem liftIdeal_delta [DecidableEq Out] (o : Out) :
    liftIdeal (delta o) = delta (some o) := by
  funext x
  cases x with
  | none => simp [delta]
  | some o' => simp [delta]

end OptionLaws

/-! ### Composable HNP fault tolerance (`FaultTolerant`, Props. 5.1, 5.2, 4.9, 2.8) -/

section HNPFaultTolerance

/-- Mixed output distribution on `Option Out` obtained by averaging conditional outcome laws
`runWith E` over a fault-support distribution `w : Finset Ω → ℝ`. -/
def mixedLaw {Ω Out : Type*} [Fintype Ω] (w : Finset Ω → ℝ)
    (runWith : Finset Ω → OptionOutLaw Out) (x : Option Out) : ℝ :=
  ∑ E : Finset Ω, w E * runWith E x

/-- A convex mixture of probability distributions on `Option Out` is a probability distribution. -/
theorem isProbDist_mixedLaw {Ω Out : Type*} [Fintype Ω] [Fintype Out]
    {w : Finset Ω → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1)
    {runWith : Finset Ω → OptionOutLaw Out} (hrun : ∀ E, IsProbDist (runWith E)) :
    IsProbDist (mixedLaw w runWith) where
  nonneg x := sum_nonneg fun E _ => mul_nonneg (hw0 E) ((hrun E).nonneg x)
  sum_eq_one := by
    unfold mixedLaw
    rw [sum_comm]
    simp_rw [← mul_sum, (hrun _).sum_eq_one, mul_one, hw1]

/-- **Composable fault tolerance** (He–Nguyen–Pattison `2508.08246v2`, Proposition 5.1;
`docs/definitions.md` §3.9): a protocol with conditional output laws `runWith` is fault-tolerant
with respect to a bad family `F` and ideal distribution `ideal` if every fault support `E`
avoiding `F` produces the exact lifted ideal output distribution (exact outcomes and zero abort
probability). -/
structure FaultTolerant {Ω Out : Type*} (runWith : Finset Ω → OptionOutLaw Out)
    (ideal : Out → ℝ) (F : BadFamily Ω) : Prop where
  /-- Every fault support avoiding `F` yields `liftIdeal ideal`. -/
  correct : ∀ E : Finset Ω, F.Avoiding E → runWith E = liftIdeal ideal

namespace FaultTolerant

/-- Avoiding `F` guarantees zero abort probability. -/
theorem abortProb_eq_zero {Ω Out : Type*} {runWith : Finset Ω → OptionOutLaw Out}
    {ideal : Out → ℝ} {F : BadFamily Ω} (h : FaultTolerant runWith ideal F)
    {E : Finset Ω} (hE : F.Avoiding E) :
    abortProb (runWith E) = 0 := by
  rw [h.correct E hE, abortProb_liftIdeal]

/-- Avoiding `F` guarantees exact agreement with `ideal` on every accepted output `some o`. -/
theorem apply_some_eq {Ω Out : Type*} {runWith : Finset Ω → OptionOutLaw Out}
    {ideal : Out → ℝ} {F : BadFamily Ω} (h : FaultTolerant runWith ideal F)
    {E : Finset Ω} (hE : F.Avoiding E) (o : Out) :
    runWith E (some o) = ideal o := by
  rw [h.correct E hE, liftIdeal_some]

/-- **Monotonicity under bad-family dominance**: if `runWith` is fault-tolerant with respect to
`F₁` and `F₁.LE F₂` (every path avoiding `F₂` avoids `F₁`), then `runWith` is fault-tolerant with
respect to `F₂`. -/
theorem mono {Ω Out : Type*} {runWith : Finset Ω → OptionOutLaw Out}
    {ideal : Out → ℝ} {F₁ F₂ : BadFamily Ω}
    (h : FaultTolerant runWith ideal F₁) (hLE : F₁.LE F₂) :
    FaultTolerant runWith ideal F₂ where
  correct E hE := h.correct E (hLE E hE)

/-- **HNP Proposition 5.2 (`FaultTolerant.tv_le`, `docs/definitions.md` §3.9)**:
under any local stochastic fault distribution `w` with rates `p`, the total variation distance
between the mixed output distribution on `Option Out` and `liftIdeal ideal` is at most the weight
enumerator `F.enumerator p`. -/
theorem tv_le {Ω Out : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Out]
    {runWith : Finset Ω → OptionOutLaw Out} {ideal : Out → ℝ} {F : BadFamily Ω}
    (h : FaultTolerant runWith ideal F)
    (hrun : ∀ E, IsProbDist (runWith E)) (hideal : IsProbDist ideal)
    {w : Finset Ω → ℝ} {p : Ω → ℝ} (hw : IsLocalStochastic w p) :
    tvDist (mixedLaw w runWith) (liftIdeal ideal) ≤ F.enumerator p :=
  calc tvDist (mixedLaw w runWith) (liftIdeal ideal)
      ≤ ∑ E with ¬ F.Avoiding E, w E :=
        tvDist_mixture_le_pred hw.nonneg hw.sum_eq_one hrun (isProbDist_liftIdeal hideal)
          (fun E => ¬ F.Avoiding E) fun E hE => h.correct E (not_not.mp hE)
    _ ≤ F.enumerator p := BadFamily.prob_not_avoiding_le hw F

/-- **HNP Proposition 5.2 (Dominance Corollary)**: if `FaultTolerant runWith ideal F₁` and
`F₁.LE F₂`, then the TV distance is at most `F₂.enumerator p`. -/
theorem tv_le_of_le {Ω Out : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Out]
    {runWith : Finset Ω → OptionOutLaw Out} {ideal : Out → ℝ} {F₁ F₂ : BadFamily Ω}
    (h : FaultTolerant runWith ideal F₁) (hLE : F₁.LE F₂)
    (hrun : ∀ E, IsProbDist (runWith E)) (hideal : IsProbDist ideal)
    {w : Finset Ω → ℝ} {p : Ω → ℝ} (hw : IsLocalStochastic w p) :
    tvDist (mixedLaw w runWith) (liftIdeal ideal) ≤ F₂.enumerator p :=
  (h.mono hLE).tv_le hrun hideal hw

/-- **Abort-probability corollary (`FaultTolerant.abortProb_le`, `docs/definitions.md` §3.9)**:
under local stochastic noise with rates `p`, the heralded abort probability is at most
`F.enumerator p`. -/
theorem abortProb_le {Ω Out : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Out]
    {runWith : Finset Ω → OptionOutLaw Out} {ideal : Out → ℝ} {F : BadFamily Ω}
    (h : FaultTolerant runWith ideal F)
    (hrun : ∀ E, IsProbDist (runWith E)) (hideal : IsProbDist ideal)
    {w : Finset Ω → ℝ} {p : Ω → ℝ} (hw : IsLocalStochastic w p) :
    abortProb (mixedLaw w runWith) ≤ F.enumerator p :=
  (abortProb_le_tvDist (isProbDist_mixedLaw hw.nonneg hw.sum_eq_one hrun) hideal).trans
    (h.tv_le hrun hideal hw)

end FaultTolerant

/-! ### Sequential `T`-stage composition (HNP Proposition 4.9) & substitution (Proposition 2.8) -/

section SequentialComposition

variable {T : ℕ} {Ω : Fin T → Type*}

/-- Canonical embedding of stage-`k` fault locations `Ω k` into the disjoint union `Sigma Ω`. -/
def stageEmb (k : Fin T) : Ω k ↪ Sigma Ω :=
  ⟨Sigma.mk k, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

/-- Lift a stage-`k` bad family `F : BadFamily (Ω k)` to the total `T`-stage location space
`Sigma Ω`. -/
def liftStageBad [∀ k, DecidableEq (Ω k)] (k : Fin T) (F : BadFamily (Ω k)) :
    BadFamily (Sigma Ω) :=
  F.image (Finset.map (stageEmb k))

/-- Union bad family across all `T` stages on the disjoint-union location space `Sigma Ω`. -/
def unionStageBad [∀ k, DecidableEq (Ω k)] (F : ∀ k : Fin T, BadFamily (Ω k)) :
    BadFamily (Sigma Ω) :=
  univ.biUnion fun k => liftStageBad k (F k)

/-- Restriction of a global fault support `E : Finset (Sigma Ω)` to stage `k`. -/
noncomputable def restrictStage [∀ k, DecidableEq (Ω k)] (k : Fin T) (E : Finset (Sigma Ω)) :
    Finset (Ω k) :=
  E.preimage (stageEmb k) (stageEmb k).injective.injOn

@[simp]
theorem mem_restrictStage [∀ k, DecidableEq (Ω k)] {k : Fin T} {E : Finset (Sigma Ω)} {l : Ω k} :
    l ∈ restrictStage k E ↔ (⟨k, l⟩ : Sigma Ω) ∈ E := by
  simp only [restrictStage, mem_preimage]
  rfl

/-- A global fault support `E` avoids `liftStageBad k F` if and only if its restriction to stage
`k` avoids `F`. -/
theorem avoiding_liftStageBad_iff [∀ k, DecidableEq (Ω k)] (k : Fin T) (F : BadFamily (Ω k))
    (E : Finset (Sigma Ω)) :
    (liftStageBad k F).Avoiding E ↔ F.Avoiding (restrictStage k E) := by
  simp only [BadFamily.Avoiding, liftStageBad, mem_image]
  constructor
  · intro h f hf hsub
    refine h (f.map (stageEmb k)) ⟨f, hf, rfl⟩ ?_
    intro x hx
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hx
    exact mem_restrictStage.mp (hsub hl)
  · rintro h _ ⟨f, hf, rfl⟩ hsub
    refine h f hf fun l hl => ?_
    exact mem_restrictStage.mpr (hsub (mem_map_of_mem (stageEmb k) hl))

/-- A global fault support `E` avoids `unionStageBad F` if and only if for every stage `k : Fin T`,
its stage-`k` restriction avoids `F k`. -/
theorem avoiding_unionStageBad_iff [∀ k, DecidableEq (Ω k)]
    (F : ∀ k : Fin T, BadFamily (Ω k)) (E : Finset (Sigma Ω)) :
    (unionStageBad F).Avoiding E ↔ ∀ k : Fin T, (F k).Avoiding (restrictStage k E) := by
  constructor
  · intro h k
    rw [← avoiding_liftStageBad_iff]
    intro f hf
    exact h f (mem_biUnion.mpr ⟨k, mem_univ k, hf⟩)
  · intro h f hf
    obtain ⟨k, _, hfk⟩ := mem_biUnion.mp hf
    exact (avoiding_liftStageBad_iff k (F k) E).mpr (h k) f hfk

/-- Exact weight enumerator of a lifted stage bad family. -/
theorem enumerator_liftStageBad [∀ k, DecidableEq (Ω k)] (k : Fin T) (F : BadFamily (Ω k))
    (p : Sigma Ω → ℝ) :
    (liftStageBad k F).enumerator p = (F).enumerator (fun l => p ⟨k, l⟩) := by
  unfold BadFamily.enumerator liftStageBad
  rw [sum_image]
  · refine sum_congr rfl fun f _ => ?_
    rw [prod_map]
    rfl
  · intro f₁ _ f₂ _ h
    exact Finset.map_injective (stageEmb k) h

/-- Subadditivity of the weight enumerator of `unionStageBad F`. -/
theorem enumerator_unionStageBad_le [∀ k, DecidableEq (Ω k)]
    (F : ∀ k : Fin T, BadFamily (Ω k)) {p : Sigma Ω → ℝ} (hp : ∀ x, 0 ≤ p x) :
    (unionStageBad F).enumerator p ≤ ∑ k : Fin T, (F k).enumerator (fun l => p ⟨k, l⟩) := by
  calc (unionStageBad F).enumerator p
      ≤ ∑ k : Fin T, (liftStageBad k (F k)).enumerator p :=
        BadFamily.enumerator_biUnion_le univ (fun k => liftStageBad k (F k)) hp
    _ = ∑ k : Fin T, (F k).enumerator (fun l => p ⟨k, l⟩) :=
        sum_congr rfl fun k _ => enumerator_liftStageBad k (F k) p

/-- **HNP Proposition 4.9 (Sequential Composition via Union Bad Family)**:
if a `T`-stage protocol `runComposed` on `Sigma Ω` produces `liftIdeal ideal` whenever every stage
`k : Fin T` avoids its bad family `F k`, then `runComposed` is `FaultTolerant` with respect to
`unionStageBad F`, and under any local stochastic noise `w` with rates `p`, its total variation
distance to `liftIdeal ideal` is at most `∑ k : Fin T, (F k).enumerator (fun l => p ⟨k, l⟩)`. -/
theorem FaultTolerant.comp_union [∀ k, Fintype (Ω k)] [∀ k, DecidableEq (Ω k)]
    {Out : Type*} [Fintype Out]
    (F : ∀ k : Fin T, BadFamily (Ω k))
    {runComposed : Finset (Sigma Ω) → OptionOutLaw Out} {ideal : Out → ℝ}
    (hstages : ∀ E : Finset (Sigma Ω),
      (∀ k : Fin T, (F k).Avoiding (restrictStage k E)) → runComposed E = liftIdeal ideal)
    (hrun : ∀ E, IsProbDist (runComposed E)) (hideal : IsProbDist ideal)
    {w : Finset (Sigma Ω) → ℝ} {p : Sigma Ω → ℝ} (hw : IsLocalStochastic w p) :
    FaultTolerant runComposed ideal (unionStageBad F) ∧
      tvDist (mixedLaw w runComposed) (liftIdeal ideal) ≤
        ∑ k : Fin T, (F k).enumerator (fun l => p ⟨k, l⟩) := by
  have hFT : FaultTolerant runComposed ideal (unionStageBad F) :=
    ⟨fun E hE => hstages E ((avoiding_unionStageBad_iff F E).mp hE)⟩
  refine ⟨hFT, (hFT.tv_le hrun hideal hw).trans ?_⟩
  exact enumerator_unionStageBad_le F hw.rate_nonneg

/-! #### Explicit `T`-stage Markov-kernel composition of fault-tolerant gadgets -/

/-- Kleisli composition of an `OptionOutLaw A` with a stochastic transition kernel
`M : A → OptionOutLaw B`, propagating aborts (`none ↦ none`). -/
def bindOptionLaw {A B : Type*} [Fintype A] (μ : OptionOutLaw A) (M : A → OptionOutLaw B) :
    OptionOutLaw B
  | none => μ none + ∑ a : A, μ (some a) * M a none
  | some b => ∑ a : A, μ (some a) * M a (some b)

/-- Ideal Markov-kernel composition on `A → ℝ` and `A → B → ℝ`. -/
def bindLaw {A B : Type*} [Fintype A] (μ : A → ℝ) (M : A → B → ℝ) (b : B) : ℝ :=
  ∑ a : A, μ a * M a b

theorem bindOptionLaw_liftIdeal {A B : Type*} [Fintype A] (μ : A → ℝ) (M : A → B → ℝ) :
    bindOptionLaw (liftIdeal μ) (fun a => liftIdeal (M a)) = liftIdeal (bindLaw μ M) := by
  funext x
  cases x with
  | none => simp [bindOptionLaw]
  | some b => rfl

theorem isProbDist_bindOptionLaw {A B : Type*} [Fintype A] [Fintype B]
    {μ : OptionOutLaw A} {M : A → OptionOutLaw B}
    (hμ : IsProbDist μ) (hM : ∀ a, IsProbDist (M a)) :
    IsProbDist (bindOptionLaw μ M) where
  nonneg
    | none => add_nonneg (hμ.nonneg none)
        (sum_nonneg fun a _ => mul_nonneg (hμ.nonneg (some a)) ((hM a).nonneg none))
    | some b => sum_nonneg fun a _ => mul_nonneg (hμ.nonneg (some a)) ((hM a).nonneg (some b))
  sum_eq_one := by
    rw [Fintype.sum_option]
    simp only [bindOptionLaw]
    rw [sum_comm, add_assoc, ← sum_add_distrib]
    have hterm : ∀ a : A,
        μ (some a) * M a none + ∑ b : B, μ (some a) * M a (some b) = μ (some a) := fun a => by
      rw [← mul_sum, ← mul_add, ← Fintype.sum_option, (hM a).sum_eq_one, mul_one]
    simp_rw [hterm]
    rw [← Fintype.sum_option]
    exact hμ.sum_eq_one

theorem isProbDist_bindLaw {A B : Type*} [Fintype A] [Fintype B]
    {μ : A → ℝ} {M : A → B → ℝ} (hμ : IsProbDist μ) (hM : ∀ a, IsProbDist (M a)) :
    IsProbDist (bindLaw μ M) where
  nonneg b := sum_nonneg fun a _ => mul_nonneg (hμ.nonneg a) ((hM a).nonneg b)
  sum_eq_one := by
    unfold bindLaw
    rw [sum_comm]
    simp_rw [← mul_sum, (hM _).sum_eq_one, mul_one]
    exact hμ.sum_eq_one

private def castSuccSigmaEmb {T : ℕ} {Ω : Fin (T + 1) → Type*} :
    Sigma (fun k : Fin T => Ω k.castSucc) ↪ Sigma Ω where
  toFun p := ⟨p.1.castSucc, p.2⟩
  inj' := by
    rintro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
    have hk : k₁ = k₂ := Fin.castSucc_inj.mp (Sigma.mk.inj h).1
    subst hk
    exact Sigma.ext rfl (Sigma.mk.inj h).2

/-- Sequential `T`-stage noisy composition of stochastic kernels `K k` starting from `init`. -/
noncomputable def composeStages : ∀ {T : ℕ} {Ω : Fin T → Type*} [∀ k, DecidableEq (Ω k)]
    {S : Fin (T + 1) → Type*} [∀ i, Fintype (S i)],
    (∀ k : Fin T, Finset (Ω k) → S k.castSucc → OptionOutLaw (S k.succ)) →
    (S 0 → ℝ) → Finset (Sigma Ω) → OptionOutLaw (S (Fin.last T))
  | 0, _, _, _, _, _, init, _ => liftIdeal init
  | T + 1, Ω, _, S, _, K, init, E =>
      let E_init : Finset (Sigma fun k : Fin T => Ω k.castSucc) :=
        E.preimage (castSuccSigmaEmb (Ω := Ω)) (castSuccSigmaEmb (Ω := Ω)).injective.injOn
      let prev := composeStages (T := T)
        (Ω := fun k : Fin T => Ω k.castSucc)
        (S := fun i : Fin (T + 1) => S i.castSucc)
        (fun k => K k.castSucc) init E_init
      bindOptionLaw prev (K (Fin.last T) (restrictStage (Fin.last T) E))

/-- Sequential `T`-stage ideal composition of stochastic kernels `K_id k` starting from `init`. -/
def composeIdeal : ∀ {T : ℕ} {S : Fin (T + 1) → Type*} [∀ i, Fintype (S i)],
    (∀ k : Fin T, S k.castSucc → S k.succ → ℝ) →
    (S 0 → ℝ) → (S (Fin.last T) → ℝ)
  | 0, _, _, _, init => init
  | T + 1, S, _, K_id, init =>
      bindLaw (composeIdeal (T := T) (S := fun i : Fin (T + 1) => S i.castSucc)
        (fun k => K_id k.castSucc) init) (K_id (Fin.last T))

theorem isProbDist_composeStages : ∀ {T : ℕ} {Ω : Fin T → Type*} [∀ k, DecidableEq (Ω k)]
    {S : Fin (T + 1) → Type*} [∀ i, Fintype (S i)]
    {K : ∀ k : Fin T, Finset (Ω k) → S k.castSucc → OptionOutLaw (S k.succ)}
    {init : S 0 → ℝ}, IsProbDist init →
    (∀ k E s, IsProbDist (K k E s)) → ∀ E : Finset (Sigma Ω),
    IsProbDist (composeStages K init E)
  | 0, _, _, _, _, _, _, hinit, _, _ => isProbDist_liftIdeal hinit
  | T + 1, _, _, _, _, _, _, hinit, hK, E =>
      isProbDist_bindOptionLaw
        (isProbDist_composeStages (T := T) hinit (fun k => hK k.castSucc) _)
        (hK (Fin.last T) (restrictStage (Fin.last T) E))

theorem isProbDist_composeIdeal : ∀ {T : ℕ} {S : Fin (T + 1) → Type*} [∀ i, Fintype (S i)]
    {K_id : ∀ k : Fin T, S k.castSucc → S k.succ → ℝ}
    {init : S 0 → ℝ}, IsProbDist init → (∀ k s, IsProbDist (K_id k s)) →
    IsProbDist (composeIdeal K_id init)
  | 0, _, _, _, _, hinit, _ => hinit
  | T + 1, _, _, _, _, hinit, hK =>
      isProbDist_bindLaw (isProbDist_composeIdeal (T := T) hinit fun k => hK k.castSucc)
        (hK (Fin.last T))

/-- If every stage `k` is fault-tolerant with bad family `F k` on every input state, then
`composeStages K init` is exact whenever every stage avoids `F k`. -/
theorem composeStages_eq_liftIdeal : ∀ {T : ℕ} {Ω : Fin T → Type*} [∀ k, DecidableEq (Ω k)]
    {S : Fin (T + 1) → Type*} [∀ i, Fintype (S i)]
    {K : ∀ k : Fin T, Finset (Ω k) → S k.castSucc → OptionOutLaw (S k.succ)}
    {K_id : ∀ k : Fin T, S k.castSucc → S k.succ → ℝ}
    {F : ∀ k : Fin T, BadFamily (Ω k)}
    {init : S 0 → ℝ},
    (∀ k s, FaultTolerant (fun E_k => K k E_k s) (K_id k s) (F k)) →
    ∀ E : Finset (Sigma Ω),
    (∀ k : Fin T, (F k).Avoiding (restrictStage k E)) →
    composeStages K init E = liftIdeal (composeIdeal K_id init)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | T + 1, Ω, _, S, _, K, K_id, F, init, hFT, E, havoid => by
      have hprev :
          composeStages (T := T) (Ω := fun k : Fin T => Ω k.castSucc)
            (S := fun i : Fin (T + 1) => S i.castSucc) (fun k => K k.castSucc) init
            (E.preimage (castSuccSigmaEmb (Ω := Ω)) (castSuccSigmaEmb (Ω := Ω)).injective.injOn) =
            liftIdeal (composeIdeal (T := T) (S := fun i : Fin (T + 1) => S i.castSucc)
              (fun k => K_id k.castSucc) init) := by
        refine composeStages_eq_liftIdeal (T := T) (fun k => hFT k.castSucc) _ fun k => ?_
        have hrestr :
            restrictStage k (E.preimage (castSuccSigmaEmb (Ω := Ω))
                (castSuccSigmaEmb (Ω := Ω)).injective.injOn) =
              restrictStage k.castSucc E := by
          ext l
          rw [mem_restrictStage, mem_preimage, mem_restrictStage]
          rfl
        rw [hrestr]
        exact havoid k.castSucc
      have hlast :
          K (Fin.last T) (restrictStage (Fin.last T) E) =
            fun s => liftIdeal (K_id (Fin.last T) s) := by
        funext s
        exact (hFT (Fin.last T) s).correct _ (havoid (Fin.last T))
      change bindOptionLaw _ (K (Fin.last T) (restrictStage (Fin.last T) E)) =
        liftIdeal (bindLaw _ (K_id (Fin.last T)))
      rw [hprev, hlast, bindOptionLaw_liftIdeal]

/-- **Explicit `T`-stage Markov-kernel HNP Sequential Composition Theorem (Proposition 4.9)**:
composing `T` fault-tolerant gadgets with bad families `F k` yields a protocol fault-tolerant with
respect to `unionStageBad F` whose TV distance to `composeIdeal` is at most
`∑ k : Fin T, (F k).enumerator (fun l => p ⟨k, l⟩)`. -/
theorem composeStages_tv_le {T : ℕ} {Ω : Fin T → Type*} [∀ k, Fintype (Ω k)]
    [∀ k, DecidableEq (Ω k)] {S : Fin (T + 1) → Type*} [∀ i, Fintype (S i)]
    {K : ∀ k : Fin T, Finset (Ω k) → S k.castSucc → OptionOutLaw (S k.succ)}
    {K_id : ∀ k : Fin T, S k.castSucc → S k.succ → ℝ}
    {F : ∀ k : Fin T, BadFamily (Ω k)} {init : S 0 → ℝ}
    (hinit : IsProbDist init)
    (hK : ∀ k E s, IsProbDist (K k E s)) (hKid : ∀ k s, IsProbDist (K_id k s))
    (hFT : ∀ k s, FaultTolerant (fun E_k => K k E_k s) (K_id k s) (F k))
    {w : Finset (Sigma Ω) → ℝ} {p : Sigma Ω → ℝ} (hw : IsLocalStochastic w p) :
    FaultTolerant (composeStages K init) (composeIdeal K_id init) (unionStageBad F) ∧
      tvDist (mixedLaw w (composeStages K init)) (liftIdeal (composeIdeal K_id init)) ≤
        ∑ k : Fin T, (F k).enumerator (fun l => p ⟨k, l⟩) :=
  FaultTolerant.comp_union F (composeStages_eq_liftIdeal hFT)
    (isProbDist_composeStages hinit hK) (isProbDist_composeIdeal hinit hKid) hw

/-- **HNP Proposition 2.8 (Substitution / Concatenation Composition)**:
if a protocol is exact whenever the set of outer gadgets failing their inner bad family `G i`
avoids the outer bad family `F_out`, and the inner bad families have pairwise disjoint members,
then the protocol is `FaultTolerant` with respect to `F_out.comp G` and its TV distance is at most
`F_out.enumerator (fun i => (G i).enumerator p)`. -/
theorem FaultTolerant.comp_sub {Ω₁ Ω₂ Out : Type*}
    [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂] [Fintype Out]
    (F_out : BadFamily Ω₁) (G : Ω₁ → BadFamily Ω₂)
    {runWith : Finset Ω₂ → OptionOutLaw Out} {ideal : Out → ℝ}
    (hsub : ∀ E : Finset Ω₂,
      F_out.Avoiding (univ.filter fun i => ¬ (G i).Avoiding E) → runWith E = liftIdeal ideal)
    (hrun : ∀ E, IsProbDist (runWith E)) (hideal : IsProbDist ideal)
    {w : Finset Ω₂ → ℝ} {p : Ω₂ → ℝ} (hw : IsLocalStochastic w p)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ g₁ ∈ G i₁, ∀ g₂ ∈ G i₂, Disjoint g₁ g₂) :
    FaultTolerant runWith ideal (F_out.comp G) ∧
      tvDist (mixedLaw w runWith) (liftIdeal ideal) ≤
        F_out.enumerator (fun i => (G i).enumerator p) := by
  have hFT : FaultTolerant runWith ideal (F_out.comp G) :=
    ⟨fun E hE => hsub E ((BadFamily.avoiding_comp_iff F_out G E).mp hE)⟩
  refine ⟨hFT, (hFT.tv_le hrun hideal hw).trans ?_⟩
  exact BadFamily.enumerator_comp_le F_out G hw.rate_nonneg hdisj

end SequentialComposition

end HNPFaultTolerance

/-! ## Part 3: End-to-End `QICLean.Circuit` Fault-Tolerant Memory TV Threshold -/

section QICCircuitThreshold

open FTQCLean.Semantics ManyBody Matrix QuantumCircuit

/-! ### Classical post-processing of `QICLean.Circuit.outcomeProb` and decoded output laws -/

/-- General pushforward identity for `QICLean`'s `QuantumCircuit.Circuit.outcomeProb`: composing
any readout `h` with a deterministic post-processing function `g` produces the exact pushforward
distribution `pushforward g (c.outcomeProb ev h ρ)`. -/
theorem outcomeProb_comp_eq_pushforward {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)]
    (ev : Interpretation G) (c : Circuit Γ G X Z)
    {Ω₁ Ω₂ : Type} [Fintype Ω₁] [DecidableEq Ω₁] [DecidableEq Ω₂]
    (h : c.Index → Ω₁) (g : Ω₁ → Ω₂)
    (ρ : Matrix (Config X) (Config X) ℂ) (y : Ω₂) :
    c.outcomeProb ev (g ∘ h) ρ y = pushforward g (c.outcomeProb ev h ρ) y := by
  unfold Circuit.outcomeProb pushforward
  simp only [Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun p : c.Index => g (h p) = y)
    (t := univ.filter fun x : Ω₁ => g x = y) (g := h)]
  · refine sum_congr rfl fun x hx => ?_
    have hgx : g x = y := (mem_filter.mp hx).2
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun hp => hp.2
    · intro hp
      exact ⟨by rw [hp, hgx], hp⟩
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩

/-- Classical DEM decoding post-processing map: given observed `(d, o)` and reference detector
syndrome `d₀`, compute `corr = dec.decode (d + d₀)`. If `P.H *ᵥ corr = d + d₀` (consistent
syndrome), return `some (o + P.L *ᵥ corr)`; otherwise herald a decoding abort (`none`). -/
def decodeDetObs {D O ι : Type*} [Fintype D] [Fintype O] [Fintype ι] [DecidableEq D]
    (P : DistProblem D O ι) (dec : Decoder P) (d₀ : D → F2) (x : (D → F2) × (O → F2)) :
    Option (O → F2) :=
  let s := x.1 + d₀
  let corr := dec.decode s
  if P.H *ᵥ corr = s then
    some (x.2 + P.L *ᵥ corr)
  else
    none

/-- Decoded `Option (O → F2)` readout of a fault-injected `QICLean` circuit
`FlatCircuit.toNoisyQICCircuit c Λ f`. -/
def noisyDecodedReadout {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (d₀ : D → F2) (f : Λ.Mech → F2) :
    (FlatCircuit.toNoisyQICCircuit c Λ f).Index → Option (O → F2) :=
  decodeDetObs (dem c δ Λ) dec d₀ ∘ FlatCircuit.noisyDetObsReadout c δ Λ f

/-- The decoded `Option (O → F2)` output probability law of the actual noisy `QICLean.Circuit`
`FlatCircuit.toNoisyQICCircuit c Λ f` on input state `ρ`. -/
noncomputable def decodedOutLaw {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (d₀ : D → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (f : Λ.Mech → F2) : OptionOutLaw (O → F2) :=
  (FlatCircuit.toNoisyQICCircuit c Λ f).outcomeProb
    StabGate.ev (noisyDecodedReadout c δ Λ dec d₀ f) ρ

/-- Mixed decoded `Option (O → F2)` output law of the noisy `QICLean.Circuit` averaged over a
fault-support distribution `w : Finset Λ.Mech → ℝ`. -/
noncomputable def mixedDecodedOutLaw {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (d₀ : D → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (w : Finset Λ.Mech → ℝ) : OptionOutLaw (O → F2) :=
  mixedLaw w fun E => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E)

/-- Equivalence between `Finset Λ.Mech` fault-support averaging (`mixedDecodedOutLaw`) and
binary fault-vector averaging over `Λ.Mech → F2`. -/
theorem mixedDecodedOutLaw_eq_sum_vec {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (d₀ : D → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (w : Finset Λ.Mech → ℝ) (y : Option (O → F2)) :
    mixedDecodedOutLaw c δ Λ dec d₀ ρ w y =
      ∑ f : Λ.Mech → F2, w (F2.support f) * decodedOutLaw c δ Λ dec d₀ ρ f y := by
  unfold mixedDecodedOutLaw mixedLaw
  let e : (Λ.Mech → F2) ≃ Finset Λ.Mech :=
    { toFun := F2.support
      invFun := F2.indicator
      left_inv := F2.indicator_support
      right_inv := F2.support_indicator }
  symm
  refine Fintype.sum_equiv e _ _ fun f => ?_
  simp [e]

/-- Exact evaluation of `decodedOutLaw` via **`FlatCircuit.dem_sound_law`**: whenever the clean
circuit has deterministic `(det, obs)` outcome `(d₀, o₀)` on input `ρ`, for EVERY fault vector `f`
the decoded `QICLean.Circuit` output law is the exact point mass at
`decodeDetObs (dem c δ Λ) dec d₀ (d₀ + H *ᵥ f, o₀ + L *ᵥ f)`. -/
theorem decodedOutLaw_eq_delta_of_det {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    (f : Λ.Mech → F2) :
    decodedOutLaw c δ Λ dec d₀ ρ f =
      delta (decodeDetObs (dem c δ Λ) dec d₀
        (d₀ + (dem c δ Λ).H *ᵥ f, o₀ + (dem c δ Λ).L *ᵥ f)) := by
  funext y
  rw [decodedOutLaw, noisyDecodedReadout, outcomeProb_comp_eq_pushforward]
  unfold pushforward
  have hsingle : ∀ x : (D → F2) × (O → F2),
      (FlatCircuit.toNoisyQICCircuit c Λ f).outcomeProb
          StabGate.ev (FlatCircuit.noisyDetObsReadout c δ Λ f) ρ x =
        if (d₀ + (dem c δ Λ).H *ᵥ f, o₀ + (dem c δ Λ).L *ᵥ f) = x then 1 else 0 := by
    rintro ⟨d, o⟩
    have hlaw := FlatCircuit.dem_sound_law c δ Λ (delta f) ρ d₀ o₀ hdet d o
    have hlhs :
        FlatCircuit.noisyDetObsProb c δ Λ (delta f) ρ (d, o) =
          (FlatCircuit.toNoisyQICCircuit c Λ f).outcomeProb
            StabGate.ev (FlatCircuit.noisyDetObsReadout c δ Λ f) ρ (d, o) := by
      unfold FlatCircuit.noisyDetObsProb
      rw [Finset.sum_eq_single f]
      · simp [delta]
      · intro f' _ hf'
        simp [delta, hf']
      · intro hnot
        exact absurd (mem_univ f) hnot
    have hrhs :
        (∑ f' ∈ univ.filter
            (fun f' => (d₀ + (dem c δ Λ).H *ᵥ f', o₀ + (dem c δ Λ).L *ᵥ f') = (d, o)),
            delta f f') =
          if (d₀ + (dem c δ Λ).H *ᵥ f, o₀ + (dem c δ Λ).L *ᵥ f) = (d, o) then 1 else 0 := by
      rw [sum_filter]
      rw [Finset.sum_eq_single f]
      · simp [delta]
      · intro f' _ hf'
        simp [delta, hf']
      · intro hnot
        exact absurd (mem_univ f) hnot
    rw [← hlhs, hlaw, hrhs]
  simp_rw [hsingle]
  set x₀ : (D → F2) × (O → F2) := (d₀ + (dem c δ Λ).H *ᵥ f, o₀ + (dem c δ Λ).L *ᵥ f)
  by_cases hy : decodeDetObs (dem c δ Λ) dec d₀ x₀ = y
  · rw [Finset.sum_eq_single x₀]
    · simp [delta, hy.symm]
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_univ x₀, hy⟩) hnot
  · rw [delta_of_ne (Ne.symm hy)]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x₀ ≠ x := fun h => hy (h ▸ (mem_filter.mp hx).2)
    simp [hne]

/-- Whenever the clean circuit is deterministic on `ρ`, `decodedOutLaw c δ Λ dec d₀ ρ f` is a valid
probability distribution on `Option (O → F2)` for every fault vector `f`. -/
theorem isProbDist_decodedOutLaw {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    (f : Λ.Mech → F2) :
    IsProbDist (decodedOutLaw c δ Λ dec d₀ ρ f) := by
  rw [decodedOutLaw_eq_delta_of_det c δ Λ dec ρ d₀ o₀ hdet f]
  exact isProbDist_delta _

/-- **Composable Fault Tolerance of Cluster-Halving DEM Decoders on `QICLean.Circuit`**:
for any cluster-halving (in particular minimum-weight) decoder `dec` on a DEM of distance `≥ d`,
whenever the fault support `E` avoids
`BadFamily.halfBad ((dem c δ Λ).adjGraph.connectedClustersGE d)`,
the decoded `QICLean.Circuit` output law equals `liftIdeal (delta o₀)` exactly (zero abort
probability and exact ideal logical observable `o₀`). -/
theorem decodedOutLaw_faultTolerant {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {d : ℕ} (hd : (dem c δ Λ).DistGE d)
    [DecidablePred (dem c δ Λ).adjGraph.IsConnectedFinset]
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0) :
    FaultTolerant
      (fun E => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E))
      (delta o₀)
      (BadFamily.halfBad ((dem c δ Λ).adjGraph.connectedClustersGE d)) := by
  refine ⟨fun E hE => ?_⟩
  rw [decodedOutLaw_eq_delta_of_det c δ Λ dec ρ d₀ o₀ hdet (F2.indicator E), liftIdeal_delta]
  congr 1
  let f : Λ.Mech → F2 := F2.indicator E
  have hs : (d₀ + (dem c δ Λ).H *ᵥ f) + d₀ = (dem c δ Λ).H *ᵥ f := by
    rw [add_comm d₀ ((dem c δ Λ).H *ᵥ f), add_assoc, F2.vec_add_self, add_zero]
  have hcons : (dem c δ Λ).H *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f) = (dem c δ Λ).H *ᵥ f := hdec.1 f
  have hlog_zero : (dem c δ Λ).L *ᵥ (f + dec.decode ((dem c δ Λ).H *ᵥ f)) = 0 := by
    by_contra hfail
    obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hd hfail
    rw [F2.support_indicator] at hhalf
    have hnot :
        ¬ (BadFamily.halfBad ((dem c δ Λ).adjGraph.connectedClustersGE d)).Avoiding E := by
      rw [BadFamily.not_avoiding_halfBad_iff]
      exact ⟨C, (dem c δ Λ).adjGraph.mem_connectedClustersGE.mpr ⟨hdC, hconn⟩, hhalf⟩
    exact hnot hE
  have hobs :
      (o₀ + (dem c δ Λ).L *ᵥ f) + (dem c δ Λ).L *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f) = o₀ := by
    rw [add_assoc, ← Matrix.mulVec_add, hlog_zero, add_zero]
  change (if (dem c δ Λ).H *ᵥ dec.decode ((d₀ + (dem c δ Λ).H *ᵥ f) + d₀) =
      (d₀ + (dem c δ Λ).H *ᵥ f) + d₀ then
      some ((o₀ + (dem c δ Λ).L *ᵥ f) +
        (dem c δ Λ).L *ᵥ dec.decode ((d₀ + (dem c δ Λ).H *ᵥ f) + d₀))
    else none) = some o₀
  rw [hs, hcons, ite_eq_left rfl, hobs]

/-- Weight-enumerator Peierls percolation bound for `BadFamily.halfBad (G.connectedClustersGE d)`
on any graph `G` of maximum degree at most `Δ ≥ 1` (`d ≥ 1`, `0 ≤ p < (2 * e * Δ)⁻²`). -/
theorem enumerator_halfBad_connectedClustersGE_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset]
    {Δ d : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    (BadFamily.halfBad (G.connectedClustersGE d)).enumerator (fun _ => p) ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  have hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1 :=
    two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq hΔ1 hp0 hp
  have hp1 : p ≤ 1 := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    have hcoef : (1 : ℝ) ≤ 2 * Real.exp 1 * (Δ : ℝ) := by nlinarith
    have hsqrt_le : Real.sqrt p ≤ 1 := by nlinarith [Real.sqrt_nonneg p]
    have hsq : (Real.sqrt p) ^ 2 ≤ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg p]
    rwa [Real.sq_sqrt hp0, one_pow] at hsq
  have hlam_pos : 0 < Real.exp 1 * (Δ : ℝ) := by
    have : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcount : ∀ s, d ≤ s →
      (#((G.connectedClustersGE d).filter fun C => C.card = s) : ℝ) ≤
        (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
    intro s hds
    have hfilt :
        ((G.connectedClustersGE d).filter fun C => C.card = s) =
          univ.filter fun C : Finset V => C.card = s ∧ G.IsConnectedFinset C := by
      ext C
      simp only [mem_filter, SimpleGraph.mem_connectedClustersGE, mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hconn⟩, hcard⟩ => ⟨hcard, hconn⟩,
        fun ⟨hcard, hconn⟩ => ⟨⟨hcard.symm ▸ hds, hconn⟩, hcard⟩⟩
    rw [hfilt]
    have hs1 : 1 ≤ s := le_trans hd1 hds
    have hpow :
        (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s =
          (Fintype.card V : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
      field_simp [hlam_pos.ne']
    rw [hpow]
    exact G.card_connectedFinset_le hΔ s
  have hmul :
      2 * (Real.exp 1 * (Δ : ℝ)) * Real.sqrt p = 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by
    ring
  rw [← hmul]
  exact BadFamily.enumerator_halfBad_le (G.connectedClustersGE d) hp0 hp1
    (by positivity) hlam_pos.le (hmul.symm ▸ hr) hcount
    (fun C hC => (G.mem_connectedClustersGE.mp hC).1)

/-- **End-to-End `QICLean.Circuit` qLDPC Memory TV Threshold** (connecting `dem_sound_law` +
`Peierls` + HNP `FaultTolerant.tv_le`):
given any flat stabilizer circuit `c`, detector data `δ`, fault model `Λ`, cluster-halving (in
particular minimum-weight) DEM decoder `dec`, DEM adjacency-graph degree bound `Δ ≥ 1`, fault
distance `d ≥ 1`, input state `ρ` with deterministic clean `(d₀, o₀)`, and local stochastic noise
`w` of uniform rate `0 ≤ p < (2 * e * Δ)⁻²`, the total variation distance between the mixed decoded
`QICLean.Circuit` output law on `Option (O → F2)` and `liftIdeal (delta o₀)` is exponentially
suppressed in `d`. -/
theorem qicCircuit_decoded_tv_le_of_ldpc {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hd : (dem c δ Λ).DistGE d) (hd1 : 1 ≤ d)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (delta o₀)) ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  let _ := Classical.decPred (dem c δ Λ).adjGraph.IsConnectedFinset
  have hFT := decodedOutLaw_faultTolerant c δ Λ hdec hd ρ d₀ o₀ hdet
  exact (hFT.tv_le (fun E => isProbDist_decodedOutLaw c δ Λ dec ρ d₀ o₀ hdet (F2.indicator E))
    (isProbDist_delta o₀) hw).trans
    (enumerator_halfBad_connectedClustersGE_le (dem c δ Λ).adjGraph hΔ hΔ1 hd1 hp0 hp)

/-- Abort-probability corollary of `qicCircuit_decoded_tv_le_of_ldpc`: the heralded decoding-abort
probability of the noisy `QICLean.Circuit` satisfies the same exponential Peierls upper bound. -/
theorem qicCircuit_decoded_abortProb_le_of_ldpc {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hd : (dem c δ Λ).DistGE d) (hd1 : 1 ≤ d)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    abortProb (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) :=
  (abortProb_le_tvDist
    (isProbDist_mixedLaw hw.nonneg hw.sum_eq_one
      fun E => isProbDist_decodedOutLaw c δ Λ dec ρ d₀ o₀ hdet (F2.indicator E))
    (isProbDist_delta o₀)).trans
    (qicCircuit_decoded_tv_le_of_ldpc c δ Λ hdec hΔ hΔ1 hd hd1 ρ d₀ o₀ hdet hw hp0 hp)

/-- `(r, c_w)`-LDPC row/column-weight specialization of `qicCircuit_decoded_tv_le_of_ldpc`. -/
theorem qicCircuit_decoded_tv_le_of_rowCol {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {r c_w d : ℕ}
    (hrow : ∀ k, hammingNorm ((dem c δ Λ).H.row k) ≤ r)
    (hcol : ∀ μ, hammingNorm ((dem c δ Λ).H.col μ) ≤ c_w)
    (hrc : 1 ≤ (r - 1) * c_w) (hd : (dem c δ Λ).DistGE d) (hd1 : 1 ≤ d)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ)) ^ 2)⁻¹) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (delta o₀)) ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ) * Real.sqrt p) :=
  qicCircuit_decoded_tv_le_of_ldpc c δ Λ hdec
    ((dem c δ Λ).degree_adjGraph_le hrow hcol) hrc hd hd1 ρ d₀ o₀ hdet hw hp0 hp

/-- Stabilizer-state specialization of `qicCircuit_decoded_tv_le_of_ldpc`: combining
`FlatCircuit.cleanDetObsProb_deterministic_of_isStateDeterministic` with the qLDPC Peierls TV
threshold directly for any normalized stabilizer code state `ψ ∈ S.codeSpace`. -/
theorem qicCircuit_decoded_tv_le_of_isStateDeterministic {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (hc : FlatCircuit.MeasHermitian c)
    (δ : DetectorData c D O) (Λ : FaultModel c) (S : StabCode Q)
    (hdetS : δ.IsStateDeterministic S)
    (hcommD : ∀ k : D, FlatCircuit.IsCommutingCheck c (δ.det.row k))
    (hcommO : ∀ o : O, FlatCircuit.IsCommutingCheck c (δ.obs.row o))
    {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hd : (dem c δ Λ).DistGE d) (hd1 : 1 ≤ d) :
    ∃ (d₀ : D → F2) (o₀ : O → F2),
      ∀ {ψ : (Q → F2) → ℂ}, ψ ∈ S.codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset Λ.Mech → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw c δ Λ dec d₀ (Matrix.vecMulVec ψ (star ψ)) w)
              (liftIdeal (delta o₀)) ≤
            (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
              (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, o₀, hclean⟩ :=
    FlatCircuit.cleanDetObsProb_deterministic_of_isStateDeterministic c hc δ S hdetS hcommD hcommO
  exact ⟨d₀, o₀, fun {_} hψ hnorm {_ _} hw hp0 hp =>
    qicCircuit_decoded_tv_le_of_ldpc c δ Λ hdec hΔ hΔ1 hd hd1 _ d₀ o₀
      (hclean hψ hnorm) hw hp0 hp⟩

/-! ### Concrete instantiation on the unrotated surface code `QICLean.Circuit` memory experiment -/

/-- Normalized logical `|0̄⟩_C` stabilizer state of an arbitrary CSS code `C`:
`(|C_X|)^(-1/2) ∑_{x ∈ C_X} |x⟩`. -/
noncomputable def cssZeroState {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) :
    (ι → F2) → ℂ :=
  open Classical in
  ((Real.sqrt ((univ.filter fun y : ι → F2 => y ∈ C.C_X).card : ℝ) : ℂ)⁻¹) •
    Gadget.steaneZeroState C

/-- `cssZeroState C` lies in the code space of `Gadget.steaneZeroCSS C`. -/
theorem cssZeroState_mem_zeroCodeSpace {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) :
    cssZeroState C ∈ (Gadget.steaneZeroCSS C).toStabCode.codeSpace :=
  Submodule.smul_mem _ _ (Gadget.steaneZeroState_mem_zeroCodeSpace C)

/-- `cssZeroState C` has unit Euclidean norm (`star ψ ⬝ᵥ ψ = 1`). -/
theorem cssZeroState_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) :
    star (cssZeroState C) ⬝ᵥ cssZeroState C = 1 := by
  classical
  set n : ℕ := (univ.filter fun y : ι → F2 => y ∈ C.C_X).card
  have hn_pos : 0 < n :=
    card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, C.C_X.zero_mem⟩⟩
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_complex_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hraw :
      star (Gadget.steaneZeroState C) ⬝ᵥ Gadget.steaneZeroState C = (n : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Gadget.steaneZeroState, CSSCode.cosetState, sub_zero]
    have hterm : ∀ y : ι → F2,
        star (if y ∈ C.C_X then (1 : ℂ) else 0) * (if y ∈ C.C_X then (1 : ℂ) else 0) =
          if y ∈ C.C_X then 1 else 0 := fun y => by
      by_cases hy : y ∈ C.C_X <;> simp [hy]
    simp_rw [hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
  have hconj : star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (Real.sqrt (n : ℝ) : ℂ)⁻¹ := by
    simp
  have hsq : ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * (Real.sqrt (n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hn_real_pos.le, Complex.ofReal_natCast]
  calc star (cssZeroState C) ⬝ᵥ cssZeroState C
      = star ((Real.sqrt (n : ℝ) : ℂ)⁻¹ • Gadget.steaneZeroState C) ⬝ᵥ
          ((Real.sqrt (n : ℝ) : ℂ)⁻¹ • Gadget.steaneZeroState C) := by
          simp only [cssZeroState]
          congr 2
    _ = (star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (Real.sqrt (n : ℝ) : ℂ)⁻¹) *
          (star (Gadget.steaneZeroState C) ⬝ᵥ Gadget.steaneZeroState C) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            Finset.mul_sum]
          refine sum_congr rfl fun y _ => ?_
          ring
    _ = 1 := by
          rw [hconj, hsq, hraw, inv_mul_cancel₀ hn_complex_ne]

/-- Normalized logical `|0̄⟩` stabilizer state of the unrotated surface code `surfaceCode m`. -/
noncomputable def surfaceCodeZeroState (m : ℕ) : (AFT.SurfaceQubit m → F2) → ℂ :=
  cssZeroState (surfaceCode m)

theorem surfaceCodeZeroState_mem_zeroCodeSpace (m : ℕ) :
    surfaceCodeZeroState m ∈ (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode.codeSpace :=
  cssZeroState_mem_zeroCodeSpace (surfaceCode m)

theorem surfaceCodeZeroState_norm (m : ℕ) :
    star (surfaceCodeZeroState m) ⬝ᵥ surfaceCodeZeroState m = 1 :=
  cssZeroState_norm (surfaceCode m)

/-- Every Pauli operator measured by `AFT.surfaceCodeMemoryCircuit m T` belongs to the logical
`|0̄⟩` stabilizer `(Gadget.steaneZeroCSS (surfaceCode m)).toStabCode`. -/
theorem mem_steaneZeroCSS_of_mem_surfaceCodeMemoryPaulis (m T : ℕ)
    {P : Pauli (AFT.SurfaceQubit m)} (hP : P ∈ AFT.surfaceCodeMemoryPaulis m T) :
    P ∈ (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode := by
  simp only [AFT.surfaceCodeMemoryPaulis, List.mem_append, List.mem_ofFn, List.mem_singleton] at hP
  rcases hP with ⟨k, rfl⟩ | rfl
  · exact Gadget.toStabCode_le_steaneZeroCSS (surfaceCode m)
      (AFT.surfaceCodeChecks_mem_toStabCode m _)
  · rw [CSSCode.mem_toStabCode]
    exact ⟨(surfaceCode m).C_X.zero_mem, AFT.surfaceCodeZLog_mem_C_X_dual m, rfl⟩

/-- Every Pauli measurement in `AFT.surfaceCodeMemoryCircuit m T` is Hermitian. -/
theorem measHermitian_surfaceCodeMemoryCircuit (m T : ℕ) :
    FlatCircuit.MeasHermitian (AFT.surfaceCodeMemoryCircuit m T) := by
  rw [FlatCircuit.measHermitian_iff]
  intro idx
  have h := FlatCircuit.measPauli_map_mpp (AFT.surfaceCodeMemoryPaulis m T) idx
  change (FlatCircuit.measPauli ((AFT.surfaceCodeMemoryPaulis m T).map CircuitInstr.mpp)
    idx).IsHermitian
  rw [h]
  exact (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode.isHermitian
    (mem_steaneZeroCSS_of_mem_surfaceCodeMemoryPaulis m T (List.getElem_mem _))

/-- Every parity mask on `AFT.surfaceCodeMemoryCircuit m T` is a commuting check. -/
theorem isCommutingCheck_surfaceCodeMemoryCircuit (m T : ℕ)
    (w : Fin (FlatCircuit.numMeas (AFT.surfaceCodeMemoryCircuit m T)) → F2) :
    FlatCircuit.IsCommutingCheck (AFT.surfaceCodeMemoryCircuit m T) w := by
  refine FlatCircuit.isCommutingCheck_map_mpp (AFT.surfaceCodeMemoryPaulis m T) ?_ w
  intro P hP P' hP'
  exact (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode.commute
    (mem_steaneZeroCSS_of_mem_surfaceCodeMemoryPaulis m T hP)
    (mem_steaneZeroCSS_of_mem_surfaceCodeMemoryPaulis m T hP')

/-- Every detector and observable of `AFT.surfaceCodeMemoryDetectors m T` is state-deterministic
for the logical `|0̄⟩` stabilizer `(Gadget.steaneZeroCSS (surfaceCode m)).toStabCode`. -/
theorem surfaceCodeMemoryDetectors_isStateDeterministic (m T : ℕ) :
    (AFT.surfaceCodeMemoryDetectors m T).IsStateDeterministic
      (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode := by
  refine ⟨fun d => ?_, fun _ => ?_⟩
  · have hsub : (surfaceCode m).toStabCode.hat ≤
        (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode.hat := by
      rintro v ⟨P, hP, rfl⟩
      exact ⟨P, Gadget.toStabCode_le_steaneZeroCSS (surfaceCode m) hP, rfl⟩
    exact hsub (AFT.surfaceCodeMemoryDetectors_isDeterministic m T d)
  · rw [DeterministicCheck]
    have hbp :
        (AFT.surfaceCodeMemoryCircuit m T).backPropSymp
          ((AFT.surfaceCodeMemoryDetectors m T).obs.row ()) =
          (Pauli.ofZ (AFT.surfaceCodeZLog m) : Pauli (AFT.SurfaceQubit m)).toSymp := by
      simp [FlatCircuit.backPropSymp, AFT.surfaceCodeMemoryDetectors, Matrix.row]
    rw [hbp]
    have hmem : (Pauli.ofZ (AFT.surfaceCodeZLog m) : Pauli (AFT.SurfaceQubit m)) ∈
        (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode := by
      rw [CSSCode.mem_toStabCode]
      exact ⟨(surfaceCode m).C_X.zero_mem, AFT.surfaceCodeZLog_mem_C_X_dual m, rfl⟩
    exact StabCode.toSymp_mem_hat hmem

private lemma branchOp_map_mpp_zero_mulVec {Q : Type} [Fintype Q] [DecidableEq Q]
    (l : List (Pauli Q)) (S : StabCode Q) (hl : ∀ P ∈ l, P ∈ S)
    {ψ : (Q → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    FlatCircuit.branchOp (l.map CircuitInstr.mpp) 0 *ᵥ ψ = ψ := by
  induction l with
  | nil => exact Matrix.one_mulVec ψ
  | cons P l ih =>
    have hP : P ∈ S := hl P List.mem_cons_self
    have hl' : ∀ P' ∈ l, P' ∈ S := fun P' hP' => hl P' (List.mem_cons_of_mem P hP')
    change (FlatCircuit.branchOp (l.map CircuitInstr.mpp) 0 * Pauli.measProj P 0) *ᵥ ψ = ψ
    rw [← Matrix.mulVec_mulVec]
    have hproj : Pauli.measProj P 0 *ᵥ ψ = ψ := by
      simp only [Pauli.measProj, Pauli.signed_zero, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec, hψ P hP, ← two_smul ℂ ψ, smul_smul]
      norm_num
    rw [hproj]
    exact ih hl'

/-- **Exact clean determinism at `(0, 0)` on `|0̄⟩`**: running the clean `QICLean.Circuit` of
`AFT.surfaceCodeMemoryCircuit m T` on the normalized surface-code `|0̄⟩` state produces detector
syndrome `0` and logical `Z̄` outcome `0` with probability `1`. -/
theorem cleanDetObsProb_surfaceCodeMemoryCircuit_zero (m T : ℕ)
    (x : (Fin (T + 1) × Fin (AFT.surfaceNumChecks m) → F2) × (Unit → F2)) :
    FlatCircuit.cleanDetObsProb (AFT.surfaceCodeMemoryCircuit m T)
        (AFT.surfaceCodeMemoryDetectors m T)
        (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) x =
      if x = (0, 0) then 1 else 0 := by
  obtain ⟨d₀, o₀, hclean⟩ :=
    FlatCircuit.cleanDetObsProb_deterministic_of_isStateDeterministic
      (AFT.surfaceCodeMemoryCircuit m T) (measHermitian_surfaceCodeMemoryCircuit m T)
      (AFT.surfaceCodeMemoryDetectors m T) (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode
      (surfaceCodeMemoryDetectors_isStateDeterministic m T)
      (fun d => isCommutingCheck_surfaceCodeMemoryCircuit m T _)
      (fun o => isCommutingCheck_surfaceCodeMemoryCircuit m T _)
  have hdet := hclean (surfaceCodeZeroState_mem_zeroCodeSpace m) (surfaceCodeZeroState_norm m)
  have hzero_eq : (d₀, o₀) = (0, 0) := by
    by_contra hne
    have h0 :
        FlatCircuit.cleanDetObsProb (AFT.surfaceCodeMemoryCircuit m T)
            (AFT.surfaceCodeMemoryDetectors m T)
            (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) (0, 0) =
          0 := by
      rw [hdet (0, 0), ite_eq_right (Ne.symm hne)]
    set c := AFT.surfaceCodeMemoryCircuit m T
    set p₀ : (FlatCircuit.toQICCircuit c).Index := (FlatCircuit.readoutEquiv c).symm 0
    have hrp0 : FlatCircuit.readout c p₀ = 0 := by
      rw [← FlatCircuit.readoutEquiv_apply]
      exact (FlatCircuit.readoutEquiv c).apply_symm_apply 0
    have hmem : p₀ ∈ univ.filter
        (fun p => FlatCircuit.cleanDetObsReadout c
          (AFT.surfaceCodeMemoryDetectors m T) p = (0, 0)) := by
      refine mem_filter.mpr ⟨mem_univ p₀, ?_⟩
      simp [FlatCircuit.cleanDetObsReadout, hrp0]
    have hprob_nonneg : ∀ p : (FlatCircuit.toQICCircuit c).Index,
        0 ≤ (FlatCircuit.toQICCircuit c).prob StabGate.ev
          (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) p := by
      intro p
      rw [Circuit.prob_vecMulVec]
      exact sum_nonneg fun _ _ => sq_nonneg _
    have hp0_eq_one :
        (FlatCircuit.toQICCircuit c).prob StabGate.ev
          (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) p₀ = 1 := by
      rw [Circuit.prob_vecMulVec, FlatCircuit.toQICCircuit_kraus_eq_branchOp c p₀, hrp0]
      have hact : FlatCircuit.branchOp c 0 *ᵥ surfaceCodeZeroState m = surfaceCodeZeroState m :=
        branchOp_map_mpp_zero_mulVec (AFT.surfaceCodeMemoryPaulis m T)
          (Gadget.steaneZeroCSS (surfaceCode m)).toStabCode
          (fun _ hP => mem_steaneZeroCSS_of_mem_surfaceCodeMemoryPaulis m T hP)
          (surfaceCodeZeroState_mem_zeroCodeSpace m)
      rw [hact]
      have hnorm :
          (∑ σ : AFT.SurfaceQubit m → F2, ‖surfaceCodeZeroState m σ‖ ^ 2) =
            (star (surfaceCodeZeroState m) ⬝ᵥ surfaceCodeZeroState m).re := by
        rw [dotProduct, Complex.re_sum]
        refine sum_congr rfl fun σ _ => ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hnorm, surfaceCodeZeroState_norm m, Complex.one_re]
    have hge : (1 : ℝ) ≤ FlatCircuit.cleanDetObsProb c (AFT.surfaceCodeMemoryDetectors m T)
        (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) (0, 0) := by
      rw [FlatCircuit.cleanDetObsProb, Circuit.outcomeProb, ← hp0_eq_one]
      exact single_le_sum (fun p _ => hprob_nonneg p) hmem
    linarith
  rw [hdet x, hzero_eq]

/-- **Certified End-to-End `QICLean.Circuit` TV Threshold on the Unrotated Surface Code**:
for any distance parameter `m`, any number of noisy syndrome rounds `T`, any cluster-halving (in
particular minimum-weight) decoder `dec` on `AFT.surfaceCodeAFTDem m T`, and any local stochastic
fault distribution `w` of uniform rate `0 ≤ p < (104 * e)⁻²`, the total variation distance between
the actual decoded noisy `QICLean.Circuit` output law on `|0̄⟩` and `liftIdeal (delta 0)` decays
exponentially in `m + 1`. -/
theorem surfaceCode_qicCircuit_decoded_tv_le (m T : ℕ)
    {dec : Decoder (AFT.surfaceCodeAFTDem m T)} (hdec : dec.IsClusterHalving)
    {w : Finset (AFT.surfaceCodePhenomFaultModel m T).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < ((104 * Real.exp 1) ^ 2)⁻¹) :
    tvDist
      (mixedDecodedOutLaw (AFT.surfaceCodeMemoryCircuit m T)
        (AFT.surfaceCodeMemoryDetectors m T)
        (AFT.surfaceCodePhenomFaultModel m T) dec 0
        (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) w)
      (liftIdeal (delta (0 : Unit → F2))) ≤
      (((T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ) / (52 * Real.exp 1) *
        (104 * Real.exp 1 * Real.sqrt p) ^ (m + 1) /
        (1 - 104 * Real.exp 1 * Real.sqrt p) := by
  have hp52 : p < ((2 * Real.exp 1 * ((52 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    have heq : (2 * Real.exp 1 * ((52 : ℕ) : ℝ)) ^ 2 = (104 * Real.exp 1) ^ 2 := by
      push_cast; ring
    rwa [heq]
  have hmain := qicCircuit_decoded_tv_le_of_ldpc
    (AFT.surfaceCodeMemoryCircuit m T) (AFT.surfaceCodeMemoryDetectors m T)
    (AFT.surfaceCodePhenomFaultModel m T) hdec
    (AFT.degree_surfaceCodeAFTDem_le m T) (by decide)
    (AFT.distGE_surfaceCodeAFTDem m T) (Nat.succ_pos m)
    (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) 0 0
    (cleanDetObsProb_surfaceCodeMemoryCircuit_zero m T) hw hp0 hp52
  have h52 : Real.exp 1 * ((52 : ℕ) : ℝ) = 52 * Real.exp 1 := by push_cast; ring
  have h104 : 2 * Real.exp 1 * ((52 : ℕ) : ℝ) * Real.sqrt p = 104 * Real.exp 1 * Real.sqrt p := by
    push_cast; ring
  rw [h52, h104] at hmain
  have hden_pos : 0 < 52 * Real.exp 1 := by positivity
  have hr1 : 104 * Real.exp 1 * Real.sqrt p < 1 := by
    rw [← h104]
    exact two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (by decide) hp0 hp52
  have hcard :
      (Fintype.card (AFT.surfaceCodePhenomFaultModel m T).Mech : ℝ) ≤
        (((T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ) := by
    exact_mod_cast AFT.card_surfaceCodePhenomFaultModel_le m T
  have hfac_nonneg :
      0 ≤ (104 * Real.exp 1 * Real.sqrt p) ^ (m + 1) / (1 - 104 * Real.exp 1 * Real.sqrt p) :=
    div_nonneg (pow_nonneg (by positivity) _) (sub_pos.mpr hr1).le
  refine hmain.trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcard hden_pos.le) hfac_nonneg

/-- **Asymptotic Exponential Decay of the Actual `QICLean.Circuit` TV Distance on the Unrotated
Surface Code**: for any polynomially growing circuit depth `T(m) + 1 ≤ C_T * (m + 1) ^ b`, any
family of cluster-halving (in particular minimum-weight) decoders `dec m`, and any family of local
stochastic fault distributions `w m` of fixed physical rate `0 ≤ p < (104 * e)⁻²`, the actual
`QICLean.Circuit` total variation distance to `liftIdeal (delta 0)` tends to `0` as `m → ∞`. -/
theorem surfaceCode_qicCircuit_decoded_tv_tendsto_zero {C_T : ℝ} {b : ℕ}
    {T : ℕ → ℕ} {p : ℝ}
    (dec : ∀ m, Decoder (AFT.surfaceCodeAFTDem m (T m)))
    (hdec : ∀ m, (dec m).IsClusterHalving)
    (w : ∀ m, Finset (AFT.surfaceCodePhenomFaultModel m (T m)).Mech → ℝ)
    (hw : ∀ m, IsLocalStochastic (w m) (fun _ => p))
    (hCT : 0 ≤ C_T) (hT : ∀ m, ((T m + 1 : ℕ) : ℝ) ≤ C_T * ((m + 1 : ℕ) : ℝ) ^ b)
    (hp0 : 0 ≤ p) (hp : p < ((104 * Real.exp 1) ^ 2)⁻¹) :
    Filter.Tendsto
      (fun m : ℕ =>
        tvDist
          (mixedDecodedOutLaw (AFT.surfaceCodeMemoryCircuit m (T m))
            (AFT.surfaceCodeMemoryDetectors m (T m))
            (AFT.surfaceCodePhenomFaultModel m (T m)) (dec m) 0
            (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) (w m))
          (liftIdeal (delta (0 : Unit → F2))))
      Filter.atTop (nhds 0) :=
  squeeze_zero
    (fun _ => tvDist_nonneg _ _)
    (fun m => surfaceCode_qicCircuit_decoded_tv_le m (T m) (hdec m) (hw m) hp0 hp)
    (AFT.surfaceCode_aft_tendsto_zero hCT hT hp0 hp)

/-- **Self-contained minimum-weight decoder instantiation on `surfaceCode m`**: with the canonical
minimum-weight decoder `(AFT.surfaceCodeAFTDem m (T m)).minWeightDecoder`, the actual
`QICLean.Circuit` TV distance on `|0̄⟩` tends to `0` as `m → ∞` for every fixed `0 ≤ p < (104*e)⁻²`
and polynomially growing depth `T(m)`. -/
theorem surfaceCode_qicCircuit_decoded_tv_tendsto_zero_minWeight {C_T : ℝ} {b : ℕ}
    {T : ℕ → ℕ} {p : ℝ}
    (w : ∀ m, Finset (AFT.surfaceCodePhenomFaultModel m (T m)).Mech → ℝ)
    (hw : ∀ m, IsLocalStochastic (w m) (fun _ => p))
    (hCT : 0 ≤ C_T) (hT : ∀ m, ((T m + 1 : ℕ) : ℝ) ≤ C_T * ((m + 1 : ℕ) : ℝ) ^ b)
    (hp0 : 0 ≤ p) (hp : p < ((104 * Real.exp 1) ^ 2)⁻¹) :
    Filter.Tendsto
      (fun m : ℕ =>
        tvDist
          (mixedDecodedOutLaw (AFT.surfaceCodeMemoryCircuit m (T m))
            (AFT.surfaceCodeMemoryDetectors m (T m))
            (AFT.surfaceCodePhenomFaultModel m (T m))
            (AFT.surfaceCodeAFTDem m (T m)).minWeightDecoder 0
            (Matrix.vecMulVec (surfaceCodeZeroState m) (star (surfaceCodeZeroState m))) (w m))
          (liftIdeal (delta (0 : Unit → F2))))
      Filter.atTop (nhds 0) :=
  surfaceCode_qicCircuit_decoded_tv_tendsto_zero
    (fun m => (AFT.surfaceCodeAFTDem m (T m)).minWeightDecoder)
    (fun m => ((AFT.surfaceCodeAFTDem m (T m)).isMinWeight_minWeightDecoder).isClusterHalving)
    w hw hCT hT hp0 hp

end QICCircuitThreshold

end ComposableFT
