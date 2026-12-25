/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.HookLowerX

/-!
# The decoded error of a CSS memory is `Θ((T + 1) p^⌈D/2⌉)`

Let `D` be the circuit distance of a fixed check schedule, attained by a set of `D` hooks and idle
faults of one round. The generic threshold gives the upper bound `|faults| p^⌈D/2⌉`, and the same
faults in each round give the lower bound `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(D, k) (p/16)^k (1 - p)^k`. With `k = ⌈D/2⌉` for odd `D`, both are linear in the number of
rounds and of order `p^⌈D/2⌉`.

With at most three slots per check the circuit distance is the code distance (`distGE_ofSched`),
because a hook taken modulo its check flips at most one final readout.

## Main results

* `TVExtraction.ofSched_theta`: the `Z`-memory.
* `TVExtraction.ofSchedX_theta`: the `X`-memory.
* `TVExtraction.ofSched_theta_logical`, `TVExtraction.ofSchedX_theta_logical`: when the circuit
  distance is the weight of a logical operator.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The lower bound `(1 - (1 - a)^n) / 2` dominates `n a / (2 (1 + n a))`. -/
theorem frac_le_rounds_lower {D k : ℕ} (hk : D ≤ 2 * k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) :
    n * depolTerm D k p / (2 * (1 + n * depolTerm D k p)) ≤
      (1 - (1 - depolTerm D k p) ^ n) / 2 := by
  have ha0 : 0 ≤ depolTerm D k p :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) k))
  have h := TVChain.frac_le_one_sub_pow ha0 (TVChain.choose_mul_depol_le_one hk hp0 hp1) n
  rw [mul_comm 2, ← div_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- **The decoded error of every CSS `Z`-memory is `Θ((T + 1) p^⌈D/2⌉)`** if its circuit distance
`D ≥ 1` is attained by hooks and idle faults of one round. Let the checks of the schedule `sh` be
orthogonal, let every qubit lie in at most `cX` `X`-check slots and `cZ` `Z`-check slots, and let
`zL` be a `Z`-logical commuting with the `X`-checks. Let the hooks `H` and the idle faults on `Y`,
`|H| + |Y| = D`, add up to a logical bit flip. Under location-wise depolarizing noise of strength
`p` below threshold, there is one reference syndrome `d₀` for which, on the logical `|0⟩` input, no
decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(D, k) (p/16)^k (1 - p)^k` and `D ≤ 2k ≤ 2D`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^D p^⌈D/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem ofSched_theta (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hdist : (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE D)
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0)
    (hxo : zL ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0) (hcard : H.card + Y.card = D)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ (dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL))
        {k : ℕ}, D ≤ 2 * k → k ≤ D →
        (T + 1 : ℕ) * depolTerm D k p / (2 * (1 + (T + 1 : ℕ) * depolTerm D k p)) ≤
          memErr sh T (fun _ : Unit => zL) dec d₀ (zeroIn sh T) (depolWeight sh T p)) ∧
      memErr sh T (fun _ : Unit => zL) (DistProblem.minWeightDecoder _) d₀ (zeroIn sh T)
          (depolWeight sh T p) ≤
        clusterBound (Fintype.card (Mech V sh.nX sh.nZ sh.W T)) (memDelta sh.W cX cZ) D p := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  obtain ⟨d₀, hup, hlow⟩ := ofSched_rounds sh T (fun _ : Unit => zL) horth (fun _ => hzL) hX hZ hD1
    hdist (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec k hk hkD => ?_, hup (zeroInput_mem (S := sh) (T := T) _ _)
    (zeroInput_norm _ _) (isLocalStochastic_depolWeight (S := sh) (T := T) hp0 hp1) hp0 hp⟩
  have h := hlow dec H Y hxZ (o₁ := ()) hxo (hcard.trans_le hk) (hkD.trans_eq hcard.symm) hp0 hp1
  rw [hcard] at h
  exact (frac_le_rounds_lower hk hp0 hp1 (T + 1)).trans h

/-- `ofSched_theta` when the circuit distance is the weight of a logical bit flip `x`: idle
faults on `x`. -/
theorem ofSched_theta_logical (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hdist : (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE D)
    (x : V → F2) (hxZ : ∀ b, sh.hZ b ⬝ᵥ x = 0) (hxo : zL ⬝ᵥ x ≠ 0) (hx : hammingNorm x = D)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ (dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL))
        {k : ℕ}, D ≤ 2 * k → k ≤ D →
        (T + 1 : ℕ) * depolTerm D k p / (2 * (1 + (T + 1 : ℕ) * depolTerm D k p)) ≤
          memErr sh T (fun _ : Unit => zL) dec d₀ (zeroIn sh T) (depolWeight sh T p)) ∧
      memErr sh T (fun _ : Unit => zL) (DistProblem.minWeightDecoder _) d₀ (zeroIn sh T)
          (depolWeight sh T p) ≤
        clusterBound (Fintype.card (Mech V sh.nX sh.nZ sh.W T)) (memDelta sh.W cX cZ) D p :=
  ofSched_theta sh T zL horth hzL hX hZ hD1 hdist ∅ (F2.support x)
    (by simpa only [sHookVec_empty_add_support] using hxZ)
    (by simpa only [sHookVec_empty_add_support] using hxo)
    (by rw [card_empty, zero_add, F2.card_support, hx]) hp0 hp

/-- **The decoded error of every CSS `X`-memory is `Θ((T + 1) p^⌈D/2⌉)`** if its circuit distance
`D ≥ 1` is attained by hooks and idle faults of one round. Let the checks of the schedule `sh` be
orthogonal, let every qubit lie in at most `cX` `X`-check slots and `cZ` `Z`-check slots, and let
`zL` be a `Z`-logical commuting with the `X`-checks. Let the hooks `H` and the idle faults on `Y`,
`|H| + |Y| = D`, add up to a logical bit flip. Under location-wise depolarizing noise of strength
`p` below threshold, there is one reference syndrome `d₀` for which, on the logical `|+⟩` input, no
decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(D, k) (p/16)^k (1 - p)^k` and `D ≤ 2k ≤ 2D`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^D p^⌈D/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem ofSchedX_theta (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hdist : (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE D)
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0)
    (hxo : zL ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0) (hcard : H.card + Y.card = D)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ (dec : Decoder (dem (circHT (TSched.ofSched sh T))
          (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
          (faultModelHT (TSched.ofSched sh T))))
        {k : ℕ}, D ≤ 2 * k → k ≤ D →
        (T + 1 : ℕ) * depolTerm D k p / (2 * (1 + (T + 1 : ℕ) * depolTerm D k p)) ≤
          memErrX sh T (fun _ : Unit => zL) dec d₀ (plusInput sh T) (depolWeight sh T p)) ∧
      memErrX sh T (fun _ : Unit => zL) (DistProblem.minWeightDecoder _) d₀ (plusInput sh T)
          (depolWeight sh T p) ≤
        clusterBound (Fintype.card (Mech V sh.nX sh.nZ sh.W T)) (memDelta sh.W cX cZ) D p := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  obtain ⟨d₀, hup, hlow⟩ := ofSchedX_rounds sh T (fun _ : Unit => zL) horth (fun _ => hzL) hX hZ hD1
    hdist (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec k hk hkD => ?_, hup (plusInput_mem (S := sh) (T := T) _ _)
    plusInput_norm (isLocalStochastic_depolWeight (S := sh) (T := T) hp0 hp1) hp0 hp⟩
  have h := hlow dec H Y hxZ (o₁ := ()) hxo (hcard.trans_le hk) (hkD.trans_eq hcard.symm) hp0 hp1
  rw [hcard] at h
  exact (frac_le_rounds_lower hk hp0 hp1 (T + 1)).trans h

/-- `ofSchedX_theta` when the circuit distance is the weight of a logical bit flip `x`: idle
faults on `x`. -/
theorem ofSchedX_theta_logical (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hdist : (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE D)
    (x : V → F2) (hxZ : ∀ b, sh.hZ b ⬝ᵥ x = 0) (hxo : zL ⬝ᵥ x ≠ 0) (hx : hammingNorm x = D)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ (dec : Decoder (dem (circHT (TSched.ofSched sh T))
          (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
          (faultModelHT (TSched.ofSched sh T))))
        {k : ℕ}, D ≤ 2 * k → k ≤ D →
        (T + 1 : ℕ) * depolTerm D k p / (2 * (1 + (T + 1 : ℕ) * depolTerm D k p)) ≤
          memErrX sh T (fun _ : Unit => zL) dec d₀ (plusInput sh T) (depolWeight sh T p)) ∧
      memErrX sh T (fun _ : Unit => zL) (DistProblem.minWeightDecoder _) d₀ (plusInput sh T)
          (depolWeight sh T p) ≤
        clusterBound (Fintype.card (Mech V sh.nX sh.nZ sh.W T)) (memDelta sh.W cX cZ) D p :=
  ofSchedX_theta sh T zL horth hzL hX hZ hD1 hdist ∅ (F2.support x)
    (by simpa only [sHookVec_empty_add_support] using hxZ)
    (by simpa only [sHookVec_empty_add_support] using hxo)
    (by rw [card_empty, zero_add, F2.card_support, hx]) hp0 hp

end TVExtraction
