/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Tilt
import FTQCLean.Quantum.Channel.Erasure.Margin

/-!
# Optimal payload for the qubit erasure channel

Optimize over all trace-preserving encoders and decoders. The upper
bound on redundancy uses the flag recovery of a stabilizer code and
the lower bound applies to any channel code at all.
-/

open Real

namespace Capacity.Erasure

noncomputable section

variable {n k l : ℕ} {p ε : ℝ}

/-- Feasible logical qubit counts, with an absolute error budget. -/
def feasible (n : ℕ) (p ε : ℝ) : Set ℕ :=
  {k | ∃ C : CapacityCode (erasureChannel F2 p) n (2 ^ k), 1 - C.fidelity ≤ ε}

/-- Maximum logical qubit count at length `n` and infidelity at most `ε`.
This definition imposes no size cap on the logical system. -/
def payload (n : ℕ) (p ε : ℝ) := sSup (feasible n p ε)

theorem mem_zero (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) :
    0 ∈ feasible n p ε := by
  obtain ⟨C,_⟩ := exists_capacityCode_erasureChannel_fidelity_ge hp hp' (Nat.zero_le n) 0
  change ∃ C : CapacityCode (erasureChannel F2 p) n (2 ^ 0), 1 - C.fidelity ≤ ε
  rw [pow_zero]
  rw [pow_zero] at C
  exact ⟨C,by rwa [C.fidelity_eq_one_of_one (isTP_erasureChannel F2 hp hp'),sub_self]⟩

theorem bounded (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) :
    BddAbove (feasible n p ε) := by
  have he' := sub_pos.mpr he
  refine ⟨⌈(2 : ℝ) ^ n / (1 - ε)⌉₊,?_⟩
  rintro k ⟨C,hC⟩
  have hf := C.fidelity_le_input (isTP_erasureChannel F2 hp hp')
  rw [show Fintype.card F2 = 2 from ZMod.card _,Nat.cast_pow,Nat.cast_ofNat] at hf
  have hh : 1 - ε ≤ (2 : ℝ) ^ n / 2 ^ k := (by linarith only [hC] : 1 - ε ≤ C.fidelity).trans hf
  have hl : (2 : ℝ) ^ k ≤ 2 ^ n / (1 - ε) := (le_div_iff₀ he').mpr
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hh)
  apply Nat.cast_le (α := ℝ) |>.mp
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  exact hk.trans (hl.trans (Nat.le_ceil _))

theorem le_payload (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (h : k ∈ feasible n p ε) :
    k ≤ payload n p ε :=
  le_csSup (bounded n hp hp' he) h

theorem attained (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) (he' : ε < 1) :
    payload n p ε ∈ feasible n p ε :=
  Nat.sSup_mem ⟨0,mem_zero n hp hp' he⟩ (bounded n hp hp' he')

/-- Optimal whole-qubit redundancy, in real units for asymptotics. -/
def redundancy (n l : ℕ) (p : ℝ) : ℝ :=
  n - (payload n p (1 / 2 ^ l) : ℝ)

theorem budget_lt_one (hl : 0 < l) : (1 : ℝ) / 2 ^ l < 1 :=
  (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) hl.ne')

/-- Round down the achievable payload, losing less than one qubit. -/
theorem upper (n : ℕ) (hl : 0 < l) (hp : 0 < p) (hp' : p < 1) :
    redundancy n l p < erasureMargin n l p + 1 := by
  unfold redundancy
  let x := (n : ℝ) - erasureMargin n l p
  have h : ⌊x⌋₊ ≤ payload n p (1 / 2 ^ l) := by
    rcases le_or_gt 0 x with hx|hx
    · refine le_payload hp.le hp'.le (budget_lt_one hl) ?_
      exact exists_erasure_of_margin hp hp' (le_sub_iff_add_le.mp (Nat.floor_le hx))
    rw [Nat.floor_of_nonpos hx.le]
    exact Nat.zero_le _
  have h' := (Nat.lt_floor_add_one x).trans_le (add_le_add_left (Nat.cast_le.mpr h) _)
  unfold x at h'
  linarith only [h']

/-- Matching converse whenever the sufficient budget fits one or more qubits. -/
theorem lower (hn : 0 < n) (hl : 4 ≤ l) (hp : 0 < p) (hp' : p < 1)
    (hb : erasureMargin n l p + 1 ≤ n) :
    erasureNecessary n l p ≤ redundancy n l p := by
  have hk : 0 < payload n p (1 / 2 ^ l) := by
    have hu := (upper n (l := l) (by omega) hp hp').trans_le hb
    unfold redundancy at hu
    exact Nat.cast_pos (α := ℝ) |>.mp <| by linarith
  obtain ⟨C,hC⟩ := attained n hp.le hp'.le (by positivity) (budget_lt_one (l := l) (by omega))
  exact C.erasure_necessary hC hn hk hl hp hp'

end

end Capacity.Erasure
