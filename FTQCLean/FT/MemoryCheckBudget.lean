/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MemoryDirectSum
import FTQCLean.FT.MemoryProvision
import FTQCLean.Codes.Quantum.Light1000Optimal

/-!
# Joint length and measurement costs for the 988-qubit memory

Use the explicit twelve-row presentation to attain the shortest block
and the least total and maximum support at that length. These are
incidence counts for the ideal syndrome model. They do not include
ancillas or operations used to protect a measurement against faults.
-/

open Finset IsLocalStochastic.Count

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]

/-- Store at least `k` logical qubits on exactly `n` physical qubits.
The measured family may be redundant, with at most `r` rows, total
weight at most `c`, and every row of weight at most `w`. -/
def StoresWithChecks (n k r c w : ℕ) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ (m : ℕ) (S : StabCode (Fin n)) (M : Fin m → Pauli (Fin n)),
    S.IsGeneratedBy M ∧ k ≤ S.numLogical ∧ Reliable S M block p ε ∧
    m ≤ r ∧ ∑ j, (M j).weight ≤ c ∧ ∀ j, (M j).weight ≤ w

/-- **Exact joint budget in the one-error regime.** Below or at
1,000 sites the only feasible length is 1,000, and at that length
all three measurement budgets are necessary and sufficient. Applies
to arbitrary assignments of stages to blocks, and joint decoding. -/
theorem check_budget_988 [Nonempty J] {p ε : ℝ} {n : ℕ} (hn : n ≤ 1000)
    (r c w : ℕ) (block : J → B) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    (hl : ε < Fintype.card J * p)
    (hu : Fintype.card J * ((1000 : ℕ).choose 2 * p ^ 2) ≤ ε) :
    StoresWithChecks n 988 r c w block p ε ↔
      n = 1000 ∧ 12 ≤ r ∧ 7864 ≤ c ∧ 656 ≤ w := by
  constructor
  · rintro ⟨m, S, M, hM, hk, hrel, hm, hc, hw⟩
    have hd := hrel.distance_sharp hM hp hp' he (t := 1) (by rwa [pow_one])
    have heq : n = 1000 := by
      have hnk := S.rank_add_numLogical
      rw [Fintype.card_fin] at hnk
      by_contra h
      have hv := hamming_bound_rank (by omega) hd
      rw [Fintype.card_fin] at hv
      have hp12 : 2 ^ S.rank ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
      exact (show 2 ^ 11 < QCode.volume 1 988 by
        norm_num [QCode.volume, sum_range_succ]).not_ge
        ((QCode.volume_mono 1 (show 988 ≤ n by omega)).trans (hv.trans hp12))
    subst n
    exact ⟨rfl, (Light1000.feasible_iff r c w).mp ⟨m, S, M, hk, hd, hM, hm, hc, hw⟩⟩
  · rintro ⟨rfl, hb⟩
    obtain ⟨m, S, M, hk, hd, hM, hm, hc, hw⟩ := (Light1000.feasible_iff r c w).mpr hb
    refine ⟨m, S, M, hM, hk, ?_, hm, hc, hw⟩
    refine (reliable_of_distance hM block hp hp' (t := 2) (by simp) hd).mono ?_
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left (sharp_le_choose (by decide) hp hp')
      (Nat.cast_nonneg _)).trans hu

/-- A trillion block-rounds with local-stochastic Pauli rate `10⁻¹⁶`
and total error budget `2⁻⁴⁰`. -/
theorem trillion_check_budget [Nonempty J] {n : ℕ} (hn : n ≤ 1000)
    (r c w : ℕ) (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    StoresWithChecks n 988 r c w block (1 / 10 ^ 16) (1 / 2 ^ 40) ↔
      n = 1000 ∧ 12 ≤ r ∧ 7864 ≤ c ∧ 656 ≤ w := by
  apply check_budget_988 hn <;> norm_num [hJ, Nat.choose_two_right]

end StabCode.Memory
