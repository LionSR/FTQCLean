/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.CleanBlocks

/-!
# Sharp asymptotic lifetime without fresh qubits

A register of n qubits starts with one qubit of data and n−1 pure
auxiliary qubits. At every round an unknown site can suffer an arbitrary
error, and the controller can apply an arbitrary unitary to the register.
The optimal number of rounds, divided by n, tends to 1/2.

The upper bound follows from subspace expansion. For the lower bound,
use blocks of u² rounds in the active code and allow u extra steps of
radial growth in the idle register per block. The width of the active
code is independent of the number of blocks.
-/

open Filter
open scoped Topology

noncomputable section

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {u n T : ℕ}

/-- The greatest duration achievable with a common decoder for all
coherent fault histories. At width zero the supremum is zero. -/
def optimum (n : ℕ) : ℕ := sSup {T | Feasible n T}

theorem feasible_zero (hn : 0 < n) : Feasible n 0 := by
  refine ⟨Fin n, inferInstance, inferInstance, Fintype.card_fin _, ?_⟩
  have hh : Fintype.card F2 ≤ Fintype.card (Word (Fin n)) := by
    simp only [Word, Fintype.card_fun, Fintype.card_fin]
    exact Nat.le_self_pow hn.ne' _
  apply reliable_iff.mpr
  rw [protects_iff, List.replicate_zero, List.map_nil, stores_nil]
  exact ⟨⟨Nat.one_pos, by simpa only [Nat.mul_one] using hh⟩,
    (Nat.le_div_iff_mul_le Fintype.card_pos).mpr (by simpa only [Nat.one_mul] using hh)⟩

theorem bounded (n : ℕ) : BddAbove {T | Feasible n T} := by
  refine ⟨n, fun T h ↦ ?_⟩
  have ht := Feasible.upper h
  omega

theorem Feasible.le_optimum (h : Feasible n T) : T ≤ optimum n :=
  le_csSup (bounded n) h

theorem attained (hn : 0 < n) : Feasible n (optimum n) :=
  Nat.sSup_mem ⟨0, feasible_zero hn⟩ (bounded n)

theorem optimum_upper (hn : 0 < n) : 2 * optimum n < n :=
  (attained hn).upper

/-- At each positive integer u, this finite lower bound holds for every
width large enough to pay for the active square and one incomplete block. -/
theorem optimum_lower (hu : 0 < u)
    (hn : (u + 1) * (activeSize (u ^ 2) + (u + 1) * (2 * u + 1)) ≤ n) :
    u * n ≤ (2 * u + 10) * optimum n := by
  let m := activeSize (u ^ 2)
  let d := (u + 1) * (2 * u + 1)
  let p := (n - m) / d
  change (u + 1) * (m + d) ≤ n at hn
  have hm : m ≤ n := by rw [Nat.succ_mul] at hn; omega
  have hp : p * d ≤ n - m := Nat.div_mul_le_self _ _
  have hb : Feasible n (p * u ^ 2) := by
    refine feasible_groups hu hm ?_
    rw [show p * (u ^ 2 + u) * (2 * u + 1) = u * (p * d) by unfold d; ring]
    exact Nat.mul_le_mul_left u hp
  have hdiv : n ≤ m + d + p * d := by
    have hh := Nat.mod_add_div (n - m) d
    have hl := Nat.mod_lt (n - m) (show 0 < d by unfold d; positivity)
    rw [Nat.mul_comm d] at hh
    unfold p
    omega
  have hcoef : (u + 1) * d ≤ (2 * u + 10) * u ^ 2 := by
    unfold d
    nlinarith [show u ≤ u ^ 2 by nlinarith]
  calc
    u * n ≤ (u + 1) * (p * d) := by
      have hh := Nat.mul_le_mul_left (u + 1) hdiv
      rw [Nat.mul_add, Nat.succ_mul u n] at hh
      omega
    _ = p * ((u + 1) * d) := by ring
    _ ≤ p * ((2 * u + 10) * u ^ 2) := Nat.mul_le_mul_left _ hcoef
    _ = (2 * u + 10) * (p * u ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb.le_optimum

/-- The constant one half is sharp against one unknown faulty site
per round, allowing unrestricted unitary controls without a reset. -/
theorem optimum_limit :
    Tendsto (fun n : ℕ ↦ (optimum n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨u, hu⟩ := exists_nat_gt (5 / (1 / 2 - a))
    have hpos : 0 < (1 : ℝ) / 2 - a := sub_pos.mpr ha
    have hup : 0 < u := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < _) hu)
    have hmul := (div_lt_iff₀ hpos).mp hu
    filter_upwards [eventually_ge_atTop ((u + 1) *
      (activeSize (u ^ 2) + (u + 1) * (2 * u + 1))), eventually_gt_atTop 0] with n hn hn'
    have hle : (u : ℝ) * n ≤ (2 * (u : ℝ) + 10) * optimum n := by
      exact_mod_cast optimum_lower hup hn
    have hlt : 2 * (optimum n : ℝ) < n := by exact_mod_cast optimum_upper hn'
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn'
    apply (lt_div_iff₀ hnp).mpr
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg u : (0 : ℝ) ≤ u)
    nlinarith only [hle, hlt, mul_lt_mul_of_pos_right hmul hnp]
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hlt : 2 * (optimum n : ℝ) < n := by exact_mod_cast optimum_upper hn
    exact lt_trans ((div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
      (by linarith only [hlt] : (optimum n : ℝ) < 1 / 2 * n)) ha

end Reliability.ExactMemory.LocalFaults

end
