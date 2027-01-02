/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.MemoryError
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FTQCLean.FT.Counting.Peierls

/-!
# A circuit-level threshold for every LDPC code family

A family of CSS codes with checks of bounded weight, qubits in boundedly many checks and distance
`D m`, whose number of fault mechanisms grows more slowly than every exponential in `D m`, has a
circuit-level memory threshold with any fixed order of the `CNOT` gates. For `W` slots per check the
circuit distance is at least `N = ⌊(D - 1)/c⌋ + 1` with `c = max(1, ⌊W/2⌋)` (`distGE_ofSched`), so
`D ≤ c N`. The cluster bound is at most a constant times `M ρ^N ≤ M σ^D`, for the number `M` of
fault mechanisms, `ρ = 2 e Δ √p < 1` and `σ = ρ^(1/c)`.

## Main results

* `ComposableFT.eventually_clusterBound_le`: the cluster bound tends to zero along such a family.
* `TVExtraction.ofSched_family_threshold`: **the threshold**, in both bases.
* `TVExtraction.ofSched_forgets`: conversely, at fixed distance and `0 < p < 1`, the decoded error
  of every decoder tends to `1/2` as the number of rounds grows.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction Filter Topology

/-- Let the numbers `M m` of fault mechanisms satisfy `M m σ^(D m) → 0` for every `σ ∈ [0, 1)`, and
let `D m ≤ c N m`. Then for every `p` below the threshold `(2 e Δ)⁻²` the cluster bound at distance
`N m` tends to zero. -/
theorem ComposableFT.eventually_clusterBound_le {D N : ℕ → ℕ} {M : ℕ → ℝ} {Δ c : ℕ} (hΔ : 1 ≤ Δ)
    (hc : 1 ≤ c) (hDN : ∀ m, D m ≤ c * N m) (hM : ∀ m, 0 ≤ M m)
    (hgrowth : ∀ σ : ℝ, 0 ≤ σ → σ < 1 → Tendsto (fun m => M m * σ ^ D m) atTop (𝓝 0)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, clusterBound (M m) Δ (N m) p ≤ ε := by
  have hρ1 := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq hΔ hp0 hp
  set ρ : ℝ := 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set σ : ℝ := ρ ^ ((c : ℝ)⁻¹) with hσ
  have hσ0 : 0 ≤ σ := Real.rpow_nonneg hρ0 _
  have hσ1 : σ < 1 := Real.rpow_lt_one hρ0 hρ1 (by positivity)
  set K : ℝ := (Real.exp 1 * (Δ : ℝ))⁻¹ / (1 - ρ)
  have hK : 0 ≤ K := div_nonneg (by positivity) (by linarith)
  have hlim := (hgrowth σ hσ0 hσ1).const_mul K
  rw [mul_zero] at hlim
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with m hm
  refine (clusterBound_le_sqrt (hM m) hΔ (N m) hp0 hp).trans (le_trans ?_ hm.le)
  have hpow : ρ ^ N m ≤ σ ^ D m :=
    calc ρ ^ N m = σ ^ (c * N m) := by rw [pow_mul, hσ, Real.rpow_inv_natCast_pow hρ0 (by omega)]
      _ ≤ σ ^ D m := pow_le_pow_of_le_one hσ0 hσ1.le (hDN m)
  calc M m / (Real.exp 1 * (Δ : ℝ)) * ρ ^ N m / (1 - ρ) = K * (M m * ρ ^ N m) := by
        simp only [K]; ring
    _ ≤ K * (M m * σ ^ D m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (hM m)) hK

/-- If `M m` grows at most polynomially, then `M m σ^(m + 1) → 0` for every `σ ∈ [0, 1)`. -/
theorem ComposableFT.tendsto_mul_pow_succ {M : ℕ → ℝ} {K : ℝ} {j : ℕ} (hM0 : ∀ m, 0 ≤ M m)
    (hM : ∀ m, M m ≤ K * ((m : ℝ) + 1) ^ j) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    Tendsto (fun m => M m * σ ^ (m + 1)) atTop (𝓝 0) := by
  have hlim := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one j
    (abs_lt.2 ⟨by linarith, hσ1⟩)).comp (tendsto_add_atTop_nat 1)).const_mul K
  rw [mul_zero] at hlim
  refine squeeze_zero (fun m => mul_nonneg (hM0 m) (pow_nonneg hσ0 _)) (fun m => ?_) hlim
  simp only [Function.comp, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM m) (pow_nonneg hσ0 _)

namespace TVExtraction

/-- **A circuit-level threshold for every LDPC code family.** Let `sh m` be a family of fixed check
schedules with orthogonal checks, `W` slots per check and every qubit in at most `cX` `X`-check
slots and `cZ` `Z`-check slots, and let `zL m` be a `Z`-logical commuting with the `X`-checks such
that every `x` commuting with the `Z`-checks and with odd overlap with `zL m` has weight at least
`D m ≥ 1`. If the number of fault mechanisms of the memory with `T m + 1` rounds times `σ^(D m)`
tends to zero for every `σ ∈ [0, 1)`, then for every `p` below the threshold `(2 e Δ)⁻²` and every
`ε > 0`, for all large `m`, the minimum-weight decoder reaches the Born law within `ε` on every
input stabilized by the checks under every local-stochastic noise of strength `p`. This holds for
the memories in both bases. -/
theorem ofSched_family_threshold (b : CheckBasis) {V : ℕ → Type} [∀ m, DecidableEq (V m)]
    [∀ m, Fintype (V m)] (sh : ∀ m, Sched (V m)) (T : ℕ → ℕ) (zL : ∀ m, V m → F2) {W cX cZ : ℕ}
    (hsh : ∀ m, IsMemory (sh m) (fun _ : Unit => zL m) cX cZ) (hW : ∀ m, (sh m).W = W)
    (D : ℕ → ℕ) (hD1 : ∀ m, 1 ≤ D m)
    (hD : ∀ m, ∀ x : V m → F2, (∀ b, (sh m).hZ b ⬝ᵥ x = 0) → zL m ⬝ᵥ x ≠ 0 →
      D m ≤ hammingNorm x)
    (hgrowth : ∀ σ : ℝ, 0 ≤ σ → σ < 1 → Tendsto (fun m =>
      (Fintype.card (Mech (V m) (sh m).nX (sh m).nZ (sh m).W (T m)) : ℝ) * σ ^ D m)
      atTop (𝓝 0)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta W cX cZ : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ {ψ : (Qb (V m) (sh m) (T m) → F2) → ℂ},
      ψ ∈ (inputCode (sh m) (T m) b (zSpan (sh m))).codeSpace → star ψ ⬝ᵥ ψ = 1 →
      ∀ {wt : Finset (Mech (V m) (sh m).nX (sh m).nZ (sh m).W (T m)) → ℝ},
        IsLocalStochastic wt (fun _ => p) →
        memErr b (sh m) (T m) (fun _ : Unit => zL m) (DistProblem.minWeightDecoder _) ψ wt ≤ ε := by
  set c : ℕ := max 1 (W / 2) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hdiv : ∀ m, (D m - 1) / c * c ≤ D m - 1 ∧ D m - 1 < (D m - 1) / c * c + c := fun m =>
    ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hc1⟩
  filter_upwards [eventually_clusterBound_le (N := fun m => (D m - 1) / c + 1)
    (one_le_memDelta W cX cZ) hc1 (fun m => by
      have := hdiv m
      rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
      omega) (fun _ => Nat.cast_nonneg _) hgrowth hp0 hp hε] with m hm
  intro ψ hψ hnorm wt hw
  refine le_trans ?_ hm
  have h := (hsh m).memErr_le_clusterBound b (T := T m) (Nat.le_add_left 1 ((D m - 1) / c))
    (distGE_ofSched (sh m) (T m) _ (hsh m).orth (hsh m).logical (fun _ => hD m) (by
      have := hdiv m
      have := hD1 m
      rw [hW m, ← hc, Nat.add_sub_cancel]
      omega))
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving hψ hnorm hw hp0
    (by rwa [hW m])
  rwa [show memDelta (sh m).W cX cZ = memDelta W cX cZ by rw [hW m]] at h

/-- **A fixed code forgets.** For every CSS code with a fixed check schedule and every noise
strength `0 < p < 1`, if `X` commutes with the `Z`-checks and has odd overlap with the `Z`-logical
`zL`, then for every `ε > 0` and all large numbers of rounds `T`, no decoder of the memory with
`T + 1` rounds is closer than `1/2 - ε` to the Born law on the product input under location-wise
depolarizing noise: idle faults on `X` flip the logical in some round with probability tending to
one, and the decoded outcome becomes a fair coin. This holds for the memories in both bases. -/
theorem ofSched_forgets (b : CheckBasis) {V : Type} [DecidableEq V] [Fintype V] {sh : Sched V}
    {zL : V → F2} {cX cZ : ℕ} (h : IsMemory sh (fun _ : Unit => zL) cX cZ) {X : Finset V}
    (hXZ : ∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0) (hXo : zL ⬝ᵥ F2.indicator X ≠ 0) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL),
      1 / 2 - ε ≤
        memErr b sh T (fun _ : Unit => zL) dec (basisInput sh T b) (depolWeight sh T p) := by
  set a : ℝ := depolTerm X.card X.card p with ha
  have ha0 : 0 < a := by
    have hs := choose_le_splitCount (N := X.card) (k := X.card) (by omega) le_rfl
    rw [Nat.choose_self, mul_one] at hs
    have hs' : 0 < splitCount X.card X.card := lt_of_lt_of_le (by split_ifs <;> norm_num) hs
    have : 0 < 1 - p := by linarith
    rw [ha, depolTerm]
    positivity
  have ha1 : a ≤ 1 := depolTerm_le_one _ _ hp0.le hp1.le
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - a) (by linarith)
    (by linarith)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [(tendsto_order.1 hlim).2 (2 * ε) (by linarith)] with T hT dec
  refine le_trans ?_ (h.rounds_le_memErr b dec ∅ X (by simpa [sHookVec_empty] using hXZ)
    (o₁ := ()) (by simpa [sHookVec_empty] using hXo) X.card hp0.le hp1.le)
  rw [card_empty, zero_add, ← ha]
  simp only [Function.comp_apply] at hT
  linarith

end TVExtraction
