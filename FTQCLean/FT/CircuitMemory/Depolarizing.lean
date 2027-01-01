/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Degree
import FTQCLean.FT.Limits.NoiseThreshold.ParityLower

/-!
# Location-wise depolarizing noise on the memory circuit

The circuit-level theorems hold for every local stochastic distribution of fault mechanisms. Here we
exhibit the standard physical model as one of them: every location of the memory circuit (a data
qubit in a round, a `CNOT`, an ancilla preparation, a readout) is faulty independently with
probability at most `p`, and a faulty location suffers exactly one of its at most `16` Pauli faults,
uniformly. Distinct faults at one location are mutually exclusive, so this noise is not independent
over mechanisms; it is exclusive noise (`FT/Noise/Models/Exclusive.lean`), hence local stochastic
with rate `p` per mechanism.

## Main definitions

* `CSSExtraction.depolWeight`: the location-wise depolarizing noise of strength `p`.
* `CSSExtraction.depolTerm`: the weight `splitCount N k (p / 16)^k (1 - p)^k` of the lower bounds.

## Main results

* `CSSExtraction.isLocalStochastic_depolWeight`: it is local stochastic with rate `p`.
-/

open Finset

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

variable (S T) in
/-- **Location-wise depolarizing noise**: every location of the memory circuit independently
suffers exactly one of its fault mechanisms, each with probability `p / 16`, or none. -/
noncomputable def depolWeight (p : ℝ) : Finset (Mech V S.nX S.nZ S.W T) → ℝ :=
  exclusiveWeight mechLoc fun _ => p / 16

/-- **Depolarizing noise is local stochastic** with rate `p` per fault mechanism. -/
theorem isLocalStochastic_depolWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (depolWeight S T p) fun _ => p := by
  refine (isLocalStochastic_exclusiveWeight (fun _ => by positivity) fun l => ?_).mono
    fun _ => by linarith
  rw [sum_const, nsmul_eq_mul]
  have h := card_fiber_mechLoc_le (S := S) (T := T) l
  have h' : ((univ.filter fun μ : Mech V S.nX S.nZ S.W T => mechLoc μ = l).card : ℝ) ≤ 16 := by
    exact_mod_cast h
  calc ((univ.filter fun μ : Mech V S.nX S.nZ S.W T => mechLoc μ = l).card : ℝ) * (p / 16)
      ≤ 16 * (p / 16) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ ≤ 1 := by linarith

/-- `a_N(k) = splitCount N k (p / 16)^k (1 - p)^k`: under depolarizing noise of strength `p`, the
weight of the splits of `N` faults at different locations into two parts of at most `k` faults. -/
noncomputable def depolTerm (N k : ℕ) (p : ℝ) : ℝ :=
  (splitCount N k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)

theorem depolTerm_nonneg (N k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ depolTerm N k p :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) k))

/-- `(p (1 - p) / 16)^k ≤ depolTerm N k p`, with a factor `2` if `N < 2k`. -/
theorem pow_le_depolTerm {N k : ℕ} (h : N ≤ 2 * k) (hk : k ≤ N) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (if N < 2 * k then 2 else 1) * (p * (1 - p) / 16) ^ k ≤ depolTerm N k p := by
  have hs : ((if N < 2 * k then 2 else 1 : ℕ) : ℝ) ≤ splitCount N k := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.choose_pos hk)).trans (choose_le_splitCount h hk)
  rw [depolTerm, ← mul_pow, show p / 16 * (1 - p) = p * (1 - p) / 16 by ring]
  push_cast at hs
  exact mul_le_mul_of_nonneg_right hs (pow_nonneg (by nlinarith) k)

theorem depolTerm_le_one (N k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : depolTerm N k p ≤ 1 := by
  rcases lt_or_ge (2 * k) N with h | h
  · rw [depolTerm, splitCount, Icc_eq_empty (by omega), sum_empty, Nat.cast_zero, zero_mul]
    exact zero_le_one
  · have hs : (splitCount N k : ℝ) ≤ 4 ^ k := by
      have h1 : splitCount N k ≤ 2 ^ N := by
        have h2 := splitCount_eq_card (range N) k
        rw [card_range] at h2
        exact h2.symm.trans_le ((card_filter_le _ _).trans_eq (by rw [card_powerset, card_range]))
      calc (splitCount N k : ℝ) ≤ 2 ^ N := by exact_mod_cast h1
        _ ≤ 2 ^ (2 * k) := pow_le_pow_right₀ one_le_two h
        _ = 4 ^ k := by rw [pow_mul]; norm_num
    have hq : p / 16 * (1 - p) ≤ 1 / 4 := by nlinarith
    have h0 : 0 ≤ p / 16 * (1 - p) := mul_nonneg (by positivity) (by linarith)
    calc depolTerm N k p ≤ 4 ^ k * (p / 16 * (1 - p)) ^ k := by
          rw [depolTerm, ← mul_pow (p / 16)]
          exact mul_le_mul_of_nonneg_right hs (pow_nonneg h0 k)
      _ = (4 * (p / 16 * (1 - p))) ^ k := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)

/-- `n a / (1 + n a) ≤ 1 - (1 - a)^n` for `a ∈ [0, 1]`: the lower bound over `n` rounds is linear in
`n` while `n a` is small. -/
theorem frac_le_one_sub_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    n * a / (1 + n * a) ≤ 1 - (1 - a) ^ n := by
  have h2 : 1 + n * a ≤ (1 + a) ^ n := one_add_mul_le_pow (by linarith) n
  have h3 : (1 - a) ^ n * (1 + n * a) ≤ 1 :=
    calc (1 - a) ^ n * (1 + n * a) ≤ (1 - a) ^ n * (1 + a) ^ n :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) n)
      _ = ((1 - a) * (1 + a)) ^ n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end CSSExtraction
