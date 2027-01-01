/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleExact

/-!
# Exact block size at a prescribed one-error code rate

For rate at least `1-1/a`, start at `b = ⌈log₂(3am+1)⌉` where
`m = ⌈log₂(3a)⌉`. The smallest block with positive payload
lies between `ba` and `(b+1)a` inclusive. Only four consecutive
lengths and the upper endpoint need consideration. In particular
one cannot always round the optimum to a multiple of `a`.
-/

namespace StabCode

variable {a r n j : ℕ}

/-- Lower endpoint in units of the reciprocal rate deficit. -/
def densityBase (a : ℕ) := Nat.clog 2 (3 * a * Nat.clog 2 (3 * a) + 1)

/-- Test a short offset, falling back on a full additional group. -/
def densityTry (a j : ℕ) :=
  let b := densityBase a
  if SingleFits (b * a + j) b then b * a + j else (b + 1) * a

/-- Exact first block length, computable by a constant number of
integer logarithms and arithmetic tests. -/
def densitySize (a : ℕ) :=
  min ((densityBase a + 1) * a)
    (min (densityTry a 0) (min (densityTry a 1) (min (densityTry a 2) (densityTry a 3))))

theorem densityBase_ge (ha : 2 ≤ a) : 4 ≤ densityBase a := by
  have hl : 3 ≤ Nat.clog 2 (3 * a) := by
    by_contra! h
    have : 3 * a ≤ 4 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      (show Nat.clog 2 (3 * a) ≤ 2 by omega)
    omega
  have hm := Nat.mul_le_mul (show 6 ≤ 3 * a by omega) hl
  by_contra! hh
  have : 3 * a * Nat.clog 2 (3 * a) + 1 ≤ 8 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show densityBase a ≤ 3 by omega)
  omega

theorem densityBase_le (hn : 5 ≤ n) (h : SingleFits n r) (hw : r * a ≤ n) :
    densityBase a ≤ r := by
  have hr := h.necessary_rank hn
  have h₁ : 3 * a ≤ 2 ^ r := by
    have := Nat.mul_le_mul_right a (show 1 ≤ r by omega)
    have := h.volume
    omega
  have hm := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h₁
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply le_trans _ h.volume
  rw [mul_assoc, mul_comm a]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right a hm).trans hw)) _

private theorem double_log_slack {m : ℕ} (hm : 5 ≤ m) : m + 1 ≤ 2 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.succ_sub (by omega : 2 ≤ m), pow_succ]
    have : 0 < 2 ^ (m - 2) := by positivity
    omega

private theorem base_twice (ha : 4 ≤ a) :
    densityBase a + 2 ≤ 2 * Nat.clog 2 (3 * a) := by
  let m := Nat.clog 2 (3 * a)
  by_cases hm : 5 ≤ m
  · have ht : 3 * a ≤ 2 ^ m := Nat.le_pow_clog (by decide) _
    have hu : 3 * a * m + 1 ≤ 2 ^ (2 * m - 2) := by
      calc
        _ ≤ 3 * a * (m + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ 2 ^ m * 2 ^ (m - 2) := Nat.mul_le_mul ht (double_log_slack hm)
        _ = _ := by rw [← pow_add, show m + (m - 2) = 2 * m - 2 by omega]
    have : densityBase a ≤ 2 * m - 2 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hu
    change _ ≤ 2 * m
    omega
  have hv : 3 * a ≤ 16 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show m ≤ 4 by omega)
  have : a ≤ 5 := by omega
  interval_cases a <;> decide +kernel

/-- One further group always clears the hole obstruction. -/
theorem densityBase_next (ha : 2 ≤ a) :
    SingleFits ((densityBase a + 1) * a) (densityBase a + 1) := by
  by_cases hl : 4 ≤ a
  · have ht := Nat.mul_le_mul_left (3 * a) (base_twice hl)
    have hu : 3 * a * Nat.clog 2 (3 * a) + 1 ≤ 2 ^ densityBase a :=
      Nat.le_pow_clog (by decide) _
    right
    right
    rw [pow_succ]
    nlinarith only [hl, ht, hu]
  interval_cases a <;> decide +kernel

/-- A positive logical payload and at most `1/a` redundant fraction. -/
def SingleRate (a n : ℕ) : Prop :=
  ∃ S : StabCode (Fin n), 1 ≤ S.numLogical ∧ S.rank * a ≤ n ∧ S.DistGE 3

theorem SingleFits.rate (h : SingleFits n r) (ha : 2 ≤ a) (hn : 5 ≤ n) (hw : r * a ≤ n) :
    SingleRate a n := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained n 3
  have hr := (leastRank_three_iff hn).mpr h
  have hw' := Nat.mul_le_mul_left r ha
  have ht := S.rank_add_numLogical
  rw [Fintype.card_fin] at ht
  exact ⟨S, by omega, (Nat.mul_le_mul_right a (hs.trans_le hr)).trans hw, hd⟩

theorem SingleRate.lower (h : SingleRate a n) :
    densityBase a * a ≤ n := by
  obtain ⟨S, hk, hw, hd⟩ := h
  have hn := rains_odd_all (t := 1) hk hd
  rw [Fintype.card_fin] at hn
  have hh := hd.singleFits (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hh
  exact (Nat.mul_le_mul_right a (densityBase_le (by omega) hh hw)).trans hw

private theorem min_rate {m : ℕ} (h : SingleRate a m) (h' : SingleRate a n) :
    SingleRate a (min m n) := by
  rw [min_def]
  split <;> assumption

theorem densitySize_attained (ha : 2 ≤ a) : SingleRate a (densitySize a) := by
  have hl := Nat.mul_le_mul (densityBase_ge ha) ha
  have hu : SingleRate a ((densityBase a + 1) * a) :=
    (densityBase_next ha).rate ha (by rw [add_mul]; omega) le_rfl
  have ht (j) : SingleRate a (densityTry a j) := by
    simp only [densityTry]
    split
    · rename_i h
      exact h.rate ha (by omega) (by omega)
    exact hu
  exact min_rate hu (min_rate (ht 0) (min_rate (ht 1) (min_rate (ht 2) (ht 3))))

theorem densitySize_bounds (ha : 2 ≤ a) :
    densityBase a * a ≤ densitySize a ∧ densitySize a ≤ (densityBase a + 1) * a :=
  ⟨(densitySize_attained ha).lower, min_le_left _ _⟩

theorem densitySize_le_try (hj : j ≤ 3) : densitySize a ≤ densityTry a j := by
  unfold densitySize
  interval_cases j <;> omega

theorem SingleRate.optimal (h : SingleRate a n) (ha : 2 ≤ a) : densitySize a ≤ n := by
  obtain ⟨S, hk, hw, hd⟩ := h
  have hn := rains_odd_all (t := 1) hk hd
  rw [Fintype.card_fin] at hn
  have hh := hd.singleFits (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hh
  rcases (densityBase_le (by omega) hh hw).eq_or_lt with hr | hr
  · rw [← hr] at hw hh
    have ht (j : ℕ) (hj : j ≤ 3) (hu : densityBase a * a + j ≤ n)
        (he : SingleFits (densityBase a * a + j) (densityBase a)) : densitySize a ≤ n := by
      apply le_trans (densitySize_le_try hj)
      simpa [densityTry, he] using hu
    by_cases hv : densityBase a * a + 4 ≤ n
    · exact ht 0 (by decide) (by omega) (.inr (.inr (by have := hh.volume; omega)))
    exact ht (n - densityBase a * a) (by omega) (by omega) (by
      rwa [Nat.add_sub_of_le hw])
  exact (densitySize_bounds ha).2.trans ((Nat.mul_le_mul_right a hr).trans hw)

/-- Exact test for the existence of a qualifying block within a cap. -/
theorem densitySize_iff (ha : 2 ≤ a) :
    densitySize a ≤ n ↔ ∃ m ≤ n, SingleRate a m :=
  ⟨fun h => ⟨_, h, densitySize_attained ha⟩, fun ⟨_, hm, h⟩ => (h.optimal ha).trans hm⟩

end StabCode
