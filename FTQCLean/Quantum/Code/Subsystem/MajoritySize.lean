/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.MajorityCode
import FTQCLean.FT.Magic.Distillation.BravyiKitaevRandomWalk

/-!
# The cost of the two majority conditions

For one logical qubit at distance at least d > 0, a single clean ancillary qubit
suffices on a square of side at least 16 d². The smaller squares of sides 8 and 29
already suffice for d = 2 and d = 3 respectively.
-/

open Matrix LinearCode Finset

namespace Reliability.Majority

theorem binary_ball (m r : ℕ) :
    hammingBallCard 2 m r = ∑ j ∈ range (r + 1), m.choose j := by
  simp [hammingBallCard]

/-- At most the indicated number of middle layers escape the two balls. -/
theorem tails {m r : ℕ} (h : 2 * r + 1 ≤ m) :
    2 ^ m ≤ 2 * hammingBallCard 2 m r + (m - 2 * r - 1) * m.choose (m / 2) := by
  let k := m - 2 * r - 1
  have he : m + 1 = r + 1 + k + (r + 1) := by unfold k; omega
  have ht : ∑ j ∈ range (r + 1), m.choose (r + 1 + k + j) = hammingBallCard 2 m r := by
    rw [binary_ball, ← sum_range_reflect (fun j ↦ m.choose j) (r + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [show r + 1 + k + j = m - (r + 1 - 1 - j) by omega, Nat.choose_symm (by omega)]
  have hm : ∑ j ∈ range k, m.choose (r + 1 + j) ≤ k * m.choose (m / 2) := by
    calc
      _ ≤ ∑ _ ∈ range k, m.choose (m / 2) := sum_le_sum fun _ _ ↦ Nat.choose_le_middle _ _
      _ = _ := by simp
  rw [← Nat.sum_range_choose, he, sum_range_add, sum_range_add, ht, ← binary_ball]
  change _ ≤ 2 * hammingBallCard 2 m r + k * m.choose (m / 2)
  omega

/-- Enough Hilbert space remains for an arbitrary gauge of n − 2 qubits. -/
theorem tails_sq {m d : ℕ} (hd : 0 < d) (hm : 16 * d ^ 2 ≤ m) :
    (2 ^ m) ^ 2 ≤ 8 * hammingBallCard 2 m ((m - d) / 2) ^ 2 := by
  let r := (m - d) / 2
  have hd' : d ≤ m := by nlinarith
  have h := tails (m := m) (r := r) (by unfold r; omega)
  have hc : 4 * (d * m.choose (m / 2)) ≤ 2 ^ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = m.choose (m / 2) ^ 2 * (16 * d ^ 2) := by ring
      _ ≤ m.choose (m / 2) ^ 2 * m := Nat.mul_le_mul_left _ hm
      _ ≤ 4 ^ m := BKRandomWalk.choose_half_sq_mul_le m
      _ = (2 ^ m) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
  have hk : m - 2 * r - 1 ≤ d := by unfold r; omega
  have hs : 3 * 2 ^ m ≤ 8 * hammingBallCard 2 m r := by
    have := Nat.mul_le_mul_right (m.choose (m / 2)) hk
    omega
  change _ ≤ 8 * hammingBallCard 2 m r ^ 2
  nlinarith only [Nat.pow_le_pow_left hs 2, Nat.zero_le (hammingBallCard 2 m r ^ 2)]

/-- A subsystem with one protected and n − 2 arbitrary auxiliary qubits. -/
def OneClean (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Prop :=
  ∃ W : Matrix (ι → F2) (F2 × (Fin (Fintype.card ι - 2) → F2)) ℂ, SubsystemDistance W d

/-- The basis of the unconstrained gauge fits in the positive majority sector. -/
theorem room {i r : ℕ} (hi : 0 < i)
    (hB : (2 ^ (i + 1)) ^ 2 ≤ 8 * hammingBallCard 2 (i + 1) r ^ 2) :
    Fintype.card (Fin (Fintype.card (Sites (Fin i)) - 2) → F2) ≤
      Fintype.card (Gauge (Fin i) r) := by
  let A := Fin (Fintype.card (Sites (Fin i)) - 2) → F2
  rw [card_gauge, Fintype.card_fin]
  have hn : Fintype.card A = 2 ^ ((i + 1) ^ 2 - 2) := by
    simp [A, Sites, F2, ZMod.card, Fintype.card_option, sq]
  rw [hn]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  calc
    8 * 2 ^ ((i + 1) ^ 2 - 2) = 2 ^ (3 + ((i + 1) ^ 2 - 2)) := by rw [pow_add]; rfl
    _ = 2 ^ ((i + 1) * 2 + i * i) := by
      congr 1
      have : 2 ≤ (i + 1) ^ 2 := by nlinarith
      have e : (i + 1) ^ 2 + 1 = (i + 1) * 2 + i * i := by ring
      omega
    _ = (2 ^ (i + 1)) ^ 2 * 2 ^ (i * i) := by rw [pow_add, pow_mul]
    _ ≤ 8 * hammingBallCard 2 (i + 1) r ^ 2 * 2 ^ (i * i) :=
      Nat.mul_le_mul_right _ hB
    _ = _ := by rw [mul_assoc]

theorem oneClean_of_tails {i d r : ℕ} (hi : 0 < i) (hd : 0 < d) (hr : 2 * r + d ≤ i + 1)
    (hB : (2 ^ (i + 1)) ^ 2 ≤ 8 * hammingBallCard 2 (i + 1) r ^ 2) :
    OneClean (Sites (Fin i)) d := by
  have h := distance (ι := Fin i) hd (r := r) (by simpa using hr)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (room hi hB)
  exact ⟨_, h.restrict e⟩

/-- An infinite family with arbitrarily large distance and redundancy one. -/
theorem oneClean {i d : ℕ} (hd : 0 < d) (hi : 16 * d ^ 2 ≤ i + 1) :
    OneClean (Sites (Fin i)) d := by
  have h : d ≤ i + 1 := by nlinarith
  exact oneClean_of_tails (by nlinarith) hd (by omega) (tails_sq hd hi)

/-- A 64-qubit code detecting a single error. -/
theorem example64 : OneClean (Sites (Fin 7)) 2 := by
  apply oneClean_of_tails (r := 3) (by decide) (by decide) (by decide)
  rw [binary_ball]
  decide

/-- An 841-qubit code correcting a single error. -/
theorem example841 : OneClean (Sites (Fin 28)) 3 := by
  apply oneClean_of_tails (r := 13) (by decide) (by decide) (by decide)
  rw [binary_ball]
  have h := Nat.sum_range_choose_halfway 14
  rw [sum_range_succ, Nat.choose_eq_factorial_div_factorial (by decide)] at h
  have hs : ∑ j ∈ range (13 + 1), (28 + 1).choose j = 190876696 := by
    change (∑ j ∈ range (13 + 1), (28 + 1).choose j) + 77558760 = 268435456 at h
    exact Nat.add_right_cancel (show _ + 77558760 = 190876696 + 77558760 from h)
  rw [hs]
  decide

end Reliability.Majority
