/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.ThresholdValue

/-!
# Protocol families from simulations of given accuracy

A threshold theorem often has the form: for every circuit and every `ε > 0` there is a simulation
with error at most `ε`, whose size is larger by a polylogarithmic factor. The simulations with error
`2 ^ (-(k + 1))` form a protocol family (`ProtocolFamily.ofAccurate`) in the sense of Gottesman,
Definition 14.10, and the family tolerates the rate of the theorem
(`ProtocolFamily.tolerates_ofAccurate`). The levels of this family are numbered by their accuracy
and not by the number of concatenations.
-/

open Finset

universe u v w x

namespace ProtocolFamily

variable {Circ : Type x} {Out : Circ → Type v} [∀ C, Fintype (Out C)]
  {L₀ : Circ → Type u} [∀ C, Fintype (L₀ C)] [∀ C, DecidableEq (L₀ C)]
  {L : Circ → ℕ → Type u} [∀ C k, Fintype (L C k)] [∀ C k, DecidableEq (L C k)]

/-- The protocol family with the circuits `base C` at the level `0` and their simulations `sim C k`
at the levels `k + 1`, all of which can run without faults. -/
abbrev ofAccurate (base : ∀ C, NoisyCircuit.{u, v, w} (L₀ C) (Out C))
    (sim : ∀ C k, NoisyCircuit.{u, v, w} (L C k) (Out C))
    (hbase : ∀ C, Nonempty ((base C).Real ∅)) (hsim : ∀ C k, Nonempty ((sim C k).Real ∅)) :
    ProtocolFamily.{u, v, w, x} where
  Circ := Circ
  Out := Out
  Loc C
    | 0 => L₀ C
    | k + 1 => L C k
  instFintypeLoc _
    | 0 => inferInstance
    | _ + 1 => inferInstance
  instDecEqLoc _
    | 0 => inferInstance
    | _ + 1 => inferInstance
  tower C
    | 0 => base C
    | k + 1 => sim C k
  nonempty_real C
    | 0 => hbase C
    | k + 1 => hsim C k

variable {base : ∀ C, NoisyCircuit.{u, v, w} (L₀ C) (Out C)}
  {sim : ∀ C k, NoisyCircuit.{u, v, w} (L C k) (Out C)}
  {hbase : ∀ C, Nonempty ((base C).Real ∅)} {hsim : ∀ C k, Nonempty ((sim C k).Real ∅)}

/-- If the simulation `sim C k` of a circuit with `T` locations has at most
`T * (c * log (T / 2 ^ (-(k + 1))) ^ d)` locations, and its error is at most `2 ^ (-(k + 1))` for
noise of rate at most `p`, then the family of these simulations tolerates the rate `p`. -/
theorem tolerates_ofAccurate {c p : ℝ} {d : ℕ} (hc : 0 ≤ c)
    (hT : ∀ C, 0 < Fintype.card (L₀ C))
    (hs : ∀ C k, (Fintype.card (L C k) : ℝ) ≤ Fintype.card (L₀ C) *
      (c * Real.log (Fintype.card (L₀ C) / (1 / 2) ^ (k + 1)) ^ d))
    (ha : ∀ C k (I : Type) [Fintype I] (ν : AdvNoise (sim C k) I), (∀ l, ν.rate l ≤ p) →
      totalVariationDistance ν.out (base C).ideal ≤ (1 / 2) ^ (k + 1)) :
    (ofAccurate base sim hbase hsim).Tolerates p := by
  have he (k : ℕ) : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  refine ⟨max 1 (c * 2 ^ d), d, fun (C : Circ) ε hε => ?_⟩
  have h₀ : (Fintype.card ((ofAccurate base sim hbase hsim).Loc C 0) : ℝ) =
      Fintype.card (L₀ C) := rfl
  rw [h₀, Real.rpow_natCast]
  have hv : (0 : ℝ) < Fintype.card (L₀ C) := Nat.cast_pos.mpr (hT C)
  set T := (Fintype.card (L₀ C) : ℝ)
  set m := max 1 (Real.log (T / ε))
  have hm₁ : 1 ≤ m := le_max_left _ _
  rcases le_or_gt 1 ε with h₁ | h₁
  · refine ⟨0, ?_, fun I _ ν _ => ?_⟩
    · refine le_mul_of_one_le_left hv.le ?_
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hm₁)
    exact (totalVariationDistance_le_one ν.isProbDist_out (NoisyCircuit.isProbDist_ideal _)).trans
        h₁
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one hε h₁.le (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  refine ⟨k + 1, (hs C k).trans ?_, fun I _ ν hν => (ha C k I ν hν).trans hk.le⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hv.le
  have hd : 0 < T / ε := div_pos hv hε
  have hl : Real.log (T / (1 / 2) ^ (k + 1)) ≤ 2 * m := by
    have hy : T / (1 / 2) ^ (k + 1) ≤ 2 * (T / ε) := by
      rw [div_le_iff₀ (he k), pow_succ]
      have := mul_le_mul_of_nonneg_left hk' hd.le
      rw [div_mul_cancel₀ _ hε.ne'] at this
      linarith
    refine (Real.log_le_log (div_pos hv (he k)) hy).trans ?_
    rw [Real.log_mul two_ne_zero hd.ne']
    have : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have : Real.log (T / ε) ≤ m := le_max_right _ _
    linarith
  have hp : 0 ≤ Real.log (T / (1 / 2) ^ (k + 1)) := by
    refine Real.log_nonneg ((one_le_div (he k)).mpr ?_)
    have : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr (hT C)
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans this
  calc c * Real.log (T / (1 / 2) ^ (k + 1)) ^ d
      ≤ c * (2 * m) ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hl _) hc
    _ = c * 2 ^ d * m ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ProtocolFamily
