/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.ChainError
import FTQCLean.FT.CircuitMemory.TimeVarying.GenericFamily
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Circuit-level thresholds of the rotated surface code

Memory and lattice surgery with rotated surface-code patches of distance `d`, polynomially many
rounds and merge windows of at least `d` rounds. The cluster bound of
`FT/CircuitMemory/TimeVarying/ChainError.lean` is exponentially small in `d` below the threshold
`(2 e Δ)⁻²`, `Δ = memDelta 4 4 4 = 141078`, which exceeds `10⁻¹²`. The memory is the case `k = 0` of
the chain surgery, with one patch and no seam.

## Main results

* `TVChain.chain_family`: **the threshold theorem for surface-code memory and lattice surgery**.
* `TVChain.surface_threshold_ge`: the threshold exceeds `10⁻¹²`.
* `TVChain.lifetime_le`, `TVChain.le_lifetime`: the number of rounds that a memory survives at
  distance `d` is of order `p^(-⌈d/2⌉)`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect Filter Topology

namespace TVChain

/-- **The threshold theorem for lattice surgery as a logical measurement.** For the chain surgery of
`k + 1` distance-`d` rotated surface-code patches with `T d + 1 ≤ C (d + 1)^j` rounds and merge
windows of at least `d` rounds, for example the simultaneous merge of all seams in the middle third
of `3d + 1` rounds (`windows_ghz`), for every `p` below the threshold `(2 e Δ)⁻²`, in particular
for `p ≤ 10⁻¹²` (`surface_threshold_ge`), and every `ε > 0`, for all large `d`: on every input of
the patches and under every local-stochastic noise of strength `p`, minimum-weight decoding outputs
the outcomes of all `Z_j ⊗ Z_{j+1}` and `Z_j` (`X_j ⊗ X_{j+1}` and `X_j` for `b = X`) with their
joint Born law up to `ε`. For `k = 0` this is the threshold of the memory. -/
theorem chain_family (b : CheckBasis) (k : ℕ) (T : ℕ → ℕ) (m0 m1 : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (hM : ∀ d, Windows k (T d) (m0 d) (m1 d) (M d)) (hMd : ∀ d, d ≤ M d) {C : ℝ} {j : ℕ}
    (hT : ∀ d, (T d : ℝ) + 1 ≤ C * ((d : ℝ) + 1) ^ j) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (T d) → F2) → ℂ},
      ψ ∈ (patchCode b d k (T d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
      ∀ {wt : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
        (rectSched (chainR d k) d).nZ 4 (T d)) → ℝ}, IsLocalStochastic wt (fun _ => p) →
        chainErr b d k (T d) (m0 d) (m1 d) (DistProblem.minWeightDecoder _) ψ wt ≤ ε := by
  have hgrowth := tendsto_mul_pow_succ (K := 140 * ((k : ℝ) + 1) * C) (j := j + 2)
    (M := fun d : ℕ => 140 * ((k : ℝ) + 1) * ((T d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2)
    (fun _ => by positivity) fun d => by
      calc _ ≤ 140 * ((k : ℝ) + 1) * (C * ((d : ℝ) + 1) ^ j) * ((d : ℝ) + 1) ^ 2 := by
            gcongr
            exact hT d
        _ = _ := by ring
  filter_upwards [eventually_ge_atTop 1, eventually_clusterBound_le (N := max 1)
    (one_le_memDelta 4 4 4) one_le_two (fun d => by omega) (fun _ => by positivity) hgrowth hp0 hp
    hε] with d hd hε' ψ hψ hnorm wt hw
  have h := chainErr_le_clusterBound b hd (hM d) (hd.trans (hMd d)) hψ hnorm hw hp0 hp
  rw [min_eq_left (hMd d)] at h
  exact h.trans (by rwa [max_eq_right hd] at hε')

/-- **The circuit threshold of the rotated surface code exceeds `10⁻¹²`.** With `Δ = 141078`,
`(2 e Δ)² < 10¹²`. -/
theorem surface_threshold_ge {p : ℝ} (hp : p ≤ 1 / 10 ^ 12) :
    p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ := by
  have he := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [show memDelta 4 4 4 = 141078 from rfl]
  have h1 : (2 * Real.exp 1 * ((141078 : ℕ) : ℝ)) ^ 2 < 10 ^ 12 := by
    push_cast
    nlinarith
  refine hp.trans_lt ?_
  rw [one_div]
  exact (inv_lt_inv₀ (by norm_num) (by positivity)).2 h1

section Lifetime

variable (b : CheckBasis) {d k T : ℕ} {m0 m1 : ℕ → ℕ} {M : ℕ} (hd : 1 ≤ d)
  (hM : Windows k T m0 m1 M) {p δ : ℝ} (hp0 : 0 ≤ p)
include hd hM hp0

/-- **The lifetime is at least of order `p^(-⌈d/2⌉)`**: as long as `T + 1` is at most `δ` over the
cluster bound of one round, minimum-weight decoding is within `δ` of the Born law. -/
theorem le_lifetime (hdM : d ≤ M) (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹)
    (hT : ((T : ℝ) + 1) * clusterBound (140 * ((k : ℝ) + 1) * ((d : ℝ) + 1) ^ 2)
      (memDelta 4 4 4) d p ≤ δ) {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ}
    (hψ : ψ ∈ (patchCode b d k T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    {wt : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
      (rectSched (chainR d k) d).nZ 4 T) → ℝ} (hw : IsLocalStochastic wt fun _ => p) :
    chainErr b d k T m0 m1 (DistProblem.minWeightDecoder _) ψ wt ≤ δ := by
  refine le_trans (le_of_le_of_eq (chainErr_le_clusterBound b hd hM (hd.trans hdM) hψ hnorm hw hp0
    hp) ?_) hT
  rw [mul_clusterBound, min_eq_left hdM]
  congr 1
  ring

/-- **The lifetime is at most of order `p^(-⌈d/2⌉)`**: once the number of free rounds is at least
`2 δ / (1 - 2 δ)` over `depolTerm d i p`, for some `i`, no decoder is within less than `δ < 1/2` of
the Born law on the product input. -/
theorem lifetime_le (hp1 : p ≤ 1) (hδ : δ < 1 / 2) (i : ℕ)
    (hT : 2 * δ / (1 - 2 * δ) ≤ freeRounds k T m1 * depolTerm d i p)
    (dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1))) :
    δ ≤ chainErr b d k T m0 m1 dec (basisInput (rectSched (chainR d k) d) T b)
      (depolWeight (rectSched (chainR d k) d) T p) := by
  refine le_trans ?_ (frac_le_chainErr b hd hM dec hp0 hp1 i)
  have h0 : 0 ≤ freeRounds k T m1 * depolTerm d i p :=
    mul_nonneg (Nat.cast_nonneg _) (depolTerm_nonneg _ _ hp0 hp1)
  rw [div_le_iff₀ (by linarith)] at hT
  rw [le_div_iff₀ (by positivity)]
  linarith

end Lifetime

end TVChain
