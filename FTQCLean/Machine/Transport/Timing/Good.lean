/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.Velocity

/-!
# An exponential converse at square-root time

For `n ≤ a k`, `n ≤ z d`, `N ≤ q k`, and fixed positive physical
parameters, a round shorter than a constant times `√n` has exponentially
small probability of passing the syndrome test. This includes a quadratic
displacement law. The coefficients below are finite-block bounds. The
hypothesis on the number of measured bits occurs only in the version
with a free output Pauli frame.
-/

open Finset KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ q η : ℝ}
  {ν : PhaseNoise A} {g f : δ ↪ A} {r : A → F2} {t u v e d R a z : ℕ}

/-- Compare the exact classical-floor bound to the simpler dyadic one. -/
theorem demand_lt {k : ℕ} (hk : 0 < k) (hη : 1 < 2 ^ (t + 1) * η) :
    memoryDemand k t < phaseDemand (2 ^ k) η := by
  let D := (2 : ℝ) ^ k
  have hd : 1 < D := one_lt_pow₀ (by norm_num) hk.ne'
  have ha : D * η ^ 2 ≤ 1 + (D * η - 1) ^ 2 / (D - 1) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr hd)]
    linarith only [mul_nonneg (zero_le_one.trans hd.le) (sq_nonneg (η - 1))]
  have hh : D < ((2 : ℝ) ^ (t + 1)) ^ 2 * (1 + (D * η - 1) ^ 2 / (D - 1)) := calc
    _ < D * (2 ^ (t + 1) * η) ^ 2 :=
      lt_mul_of_one_lt_right (zero_lt_one.trans hd) (one_lt_pow₀ hη (by decide))
    _ = ((2 : ℝ) ^ (t + 1)) ^ 2 * (D * η ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  have hl := Real.log_lt_log (zero_lt_one.trans hd) hh
  have hd' := sub_pos.mpr hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  unfold D at hl
  rw [Real.log_pow] at hl
  unfold memoryDemand phaseDemand
  push_cast at hl ⊢
  linarith only [hl]

/-- A size-independent speed at fixed atom overhead `q = N/k`.
It scales like the `(e - 1)`-th power of the logarithm of overhead. -/
noncomputable def overheadSpeed (params : Params) (v e : ℕ) (T₂ q : ℝ) : ℕ :=
  speed params v e ⌊T₂ / 2 * Real.log (2 * q / Real.log 2)⌋₊

theorem coherentSpeed_le {N k : ℕ} (hT : 0 < T₂) (hn : 0 < N) (hN : (N : ℝ) ≤ q * k)
    (ht : 4 * (t + 1) ≤ k) (hη : 1 < 2 ^ (t + 1) * η) :
    coherentSpeed params v e T₂ N k η ≤ overheadSpeed params v e T₂ q := by
  have hk : 0 < k := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : (k : ℝ) / 2 * Real.log 2 ≤ memoryDemand k t := by
    unfold memoryDemand
    have ht' : 4 * ((t : ℝ) + 1) ≤ k := by exact_mod_cast ht
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hm := hl.trans_lt (demand_lt hk hη)
  have hc : (N : ℝ) / phaseDemand (2 ^ k) η ≤ 2 * q / Real.log 2 := calc
    _ ≤ N / ((k : ℝ) / 2 * Real.log 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hm.le
    _ ≤ q * k / ((k : ℝ) / 2 * Real.log 2) := div_le_div_of_nonneg_right hN (by positivity)
    _ = _ := by field_simp
  have hp : 0 < phaseDemand (2 ^ k) η := (by positivity : 0 < (k : ℝ) / 2 * Real.log 2).trans hm
  exact Nat.mul_le_mul_left v (Nat.pow_le_pow_left (max_le_max_left _
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hc)
      (by positivity : 0 ≤ T₂ / 2)))) _)

omit [DecidableEq δ] in
/-- The first planar constraint suffices at positive rate and relative distance. -/
theorem ShiftTime.good {j T : ℕ} (h : ShiftTime C d u v 1 T j)
    (hn : 0 < Fintype.card δ) (ha : Fintype.card δ ≤ a * C.numLogical)
    (hz : Fintype.card δ ≤ z * d) (hj : 4 * z * j ≤ C.numLogical) :
    u ^ 2 * Fintype.card δ ≤ 16 * a * z * v ^ 2 * T ^ 2 := by
  let n := Fintype.card δ
  let k := C.numLogical
  let J := min (2 * n) (d * C.checkWeightBound) * j
  have hJ : 2 * J ≤ d * k := calc
    _ ≤ 2 * (2 * n * j) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right j (min_le_left _ _))
    _ ≤ 2 * (2 * (z * d) * j) := by gcongr
    _ = d * (4 * z * j) := by ring
    _ ≤ d * k := Nat.mul_le_mul_left d hj
  have hJ' : d * k ≤ 2 * (d * k - J) := by omega
  have h₁ : u ^ 2 * (d * k - J) ≤ 8 * n * v ^ 2 * T ^ 2 := h.1
  apply le_of_mul_le_mul_right _ hn
  calc
    _ = u ^ 2 * (n * n) := by rw [mul_assoc]
    _ ≤ u ^ 2 * (a * k * (z * d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hz)
    _ = a * z * u ^ 2 * (d * k) := by ring
    _ ≤ a * z * u ^ 2 * (2 * (d * k - J)) := Nat.mul_le_mul_left _ hJ'
    _ = 2 * a * z * (u ^ 2 * (d * k - J)) := by ring
    _ ≤ 2 * a * z * (8 * n * v ^ 2 * T ^ 2) := Nat.mul_le_mul_left _ h₁
    _ = _ := by unfold n; ring

omit [DecidableEq A] [DecidableEq δ] in
private theorem too_fast {j T : ℕ} (g : δ ↪ A)
    (ha : Fintype.card δ ≤ a * C.numLogical) (hz : Fintype.card δ ≤ z * d)
    (hN : (Fintype.card A : ℝ) ≤ q * C.numLogical) (hT : 0 < T₂)
    (ht : 4 * (t + 1) ≤ C.numLogical) (hη : 1 < 2 ^ (t + 1) * η)
    (hj : 4 * z * j ≤ C.numLogical)
    (hfast : 16 * a * z * overheadSpeed params v e T₂ q ^ 2 * T ^ 2 < u ^ 2 * Fintype.card δ)
    (h : ShiftTime C d u (coherentSpeed params v e T₂ (Fintype.card A) C.numLogical η) 1 T j) :
    False := by
  have hn := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hfast)
  have hN' := hn.trans_le (Fintype.card_le_of_embedding g)
  have hw := coherentSpeed_le (params := params) (v := v) (e := e) hT hN' hN ht hη
  refine hfast.not_ge ((h.good hn ha hz hj).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))

/-- **Exponential failure below square-root time.** With `a,z,q` bounded
one may take `t+1 = ⌊k/(8z)⌋`. This bound is independent of the number
of measurements and does not require bounded check weight. -/
theorem fast_failure (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (ha : Fintype.card δ ≤ a * C.numLogical) (hz : Fintype.card δ ≤ z * d)
    (hN : (Fintype.card A : ℝ) ≤ q * C.numLogical)
    (ht : 8 * z * (t + 1) ≤ C.numLogical)
    (hfast : 16 * a * z * overheadSpeed params v e T₂ q ^ 2 * tr.totalDur ^ 2 <
      u ^ 2 * Fintype.card δ) (s : List F2 → Outside f → B → F2) :
    2 ^ (t + 1) * ν.average params c σ (wordScore M g f r s (fun _ _ => 1)) ≤ 1 := by
  by_contra! hη
  have hn := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hfast)
  have hz' := Nat.pos_of_mul_pos_right (hn.trans_le hz)
  have ht' := (Nat.mul_le_mul_right (t + 1) (show 4 ≤ 8 * z by omega)).trans ht
  have hj : 4 * z * (2 * t) ≤ C.numLogical := by
    rw [← mul_assoc, show 4 * z * 2 = 8 * z by ring]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ t)).trans ht
  exact too_fast g ha hz hN hT ht' hη hj hfast
    (noisy_time_bound hp hsep hr hM hd hd' he hm hR hg hν hT (by omega) hη
      (by decide : 0 < 2) (Or.inr le_rfl) le_rfl)

/-- **Exponential failure with a free output frame.** If an experiment
uses `m` measured bits, `m - rank + 2t` must exceed `k/(4z)` to escape
the bound. All decoding computation and communication are free. -/
theorem fast_readout_failure (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (ha : Fintype.card δ ≤ a * C.numLogical) (hz : Fintype.card δ ≤ z * d)
    (hN : (Fintype.card A : ℝ) ≤ q * C.numLogical)
    (ht : 4 * (t + 1) ≤ C.numLogical)
    (hj : 4 * z * (tr.moments.flatten.numMeas + 2 * t - C.rank) ≤ C.numLogical)
    (hfast : 16 * a * z * overheadSpeed params v e T₂ q ^ 2 * tr.totalDur ^ 2 <
      u ^ 2 * Fintype.card δ) (s : List F2 → B → F2) (F : List F2 → Pauli δ) :
    2 ^ (t + 1) *
      ν.average params c σ (wordScore M g f r (fun i _ => s i) (fun i _ => F i)) ≤ 1 := by
  by_contra! hη
  exact too_fast g ha hz hN hT ht hη hj hfast
    (noisy_readout_time_bound hp hsep hr hM hd hd' he hm hR hg hν hT (by omega) hη le_rfl).2

end AtomArray.Transport
