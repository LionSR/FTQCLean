/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.Perfect
import FTQCLean.FT.Memory.BlockSize.Provision

/-!
# Exact budget for reaching the perfect-code length

Fix payload `k=n−2r` for `3n+1=4^r`. If the single-fault
scale exceeds the requested failure budget, no shorter storage
is possible. At exactly `n` sites, every feasible stabilizer code
must saturate the packing bound. Hence the full pair count is
an exact condition even after optimizing the code itself.
-/

open Finset IsLocalStochastic

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
  {block : J → B} {r n k a : ℕ} {p ε : ℝ}

/-- A successful memory with a budget below the single-fault
price pays at least the ordinary sphere-packing cost. -/
theorem Stores.single_bound [Nonempty J] (h : Stores a k block p ε)
    (hk : 1 ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    (hl : ε < Fintype.card J * p) : k ≤ a ∧ 3 * a + 1 ≤ 2 ^ (a - k) := by
  obtain ⟨S, M, hm, hv, hr⟩ := h
  have hd := hr.distance_sharp hm.isGeneratedBy hp hp' he (t := 1) (by rwa [pow_one])
  have ha := S.rank_add_numLogical
  rw [Fintype.card_fin] at ha
  have hh : 3 * a + 1 ≤ 2 ^ S.rank := by
    simpa [QCode.volume, sum_range_succ, add_comm] using hamming_bound_rank (hk.trans hv) hd
  exact ⟨by omega, hh.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- The packing inequality is strict at every longer length
when the payload stays fixed. -/
theorem single_strict (hk : 1 ≤ k) (ha : k ≤ a) (hn : a < n)
    (hp : 3 * a + 1 ≤ 2 ^ (a - k)) : 3 * n + 1 < 2 ^ (n - k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.succ_sub ha, pow_succ]
    omega
  | succ n h ih =>
    rw [Nat.succ_sub (by omega : k ≤ n), pow_succ]
    omega

/-- **Perfect-code length optimized over all stabilizer memories.**
Neither the code nor its generating family is prescribed. -/
theorem stores_iff_perfect [Nonempty J] (hr : 2 ≤ r) (hn : 3 * n + 1 = 4 ^ r)
    (hk : k + 2 * r = n) (hk' : 1 ≤ k) (ha : a ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (hl : ε < Fintype.card J * p) :
    Stores a k block p ε ↔ a = n ∧ Fintype.card J * (n.choose 2 * p ^ 2) ≤ ε := by
  have hn' : 3 * n + 1 = 2 ^ (n - k) := by
    rw [hn, show n - k = 2 * r by omega, pow_mul]
    rfl
  constructor
  · intro h
    obtain ⟨ha', hv⟩ := h.single_bound hk' hp hp' he hl
    have heq : a = n := ha.eq_or_lt.resolve_right fun ht => hn'.not_lt (single_strict hk' ha' ht hv)
    subst a
    obtain ⟨S, M, hm, hv, hu⟩ := h
    have hd : S.DistGE 3 :=
      hu.distance_sharp hm.isGeneratedBy hp hp' he (t := 1) (by rwa [pow_one])
    have hb := S.rank_add_numLogical
    rw [Fintype.card_fin] at hb
    have hs : S.PerfectOne := by
      refine ⟨by rw [Fintype.card_fin]; omega, hd, le_antisymm ?_ ?_⟩
      · simpa [QCode.volume, sum_range_succ, add_comm] using
          hamming_bound_rank (t := 1) (hk'.trans hv) hd
      rw [Fintype.card_fin, hn']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hh := (reliable_iff_perfect hm.isGeneratedBy hs hp hp').mp hu
    rw [Fintype.card_fin, pairPrice, min_le_iff, or_iff_right he.not_ge,
      mul_min_of_nonneg _ _ (Nat.cast_nonneg _), min_le_iff] at hh
    refine ⟨rfl, hh.resolve_right ?_⟩
    apply not_le.mpr
    refine hl.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hi : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith
  rintro ⟨rfl, hh⟩
  obtain ⟨S, hv, hs⟩ := perfect_family hr hn
  obtain ⟨M, hm⟩ := S.exists_isBasis
  refine ⟨S, M, hm, by omega, (reliable_iff_perfect hm.isGeneratedBy hs hp hp').mpr ?_⟩
  rw [Fintype.card_fin]
  exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (min_le_left _ _)
    (Nat.cast_nonneg _)).trans hh)

/-- When one singleton costs at least the entire pair bound,
a budget of at most `n` physical sites has an exact lifetime
test, over all block sizes and codes, including short histories. -/
theorem within_iff_perfect [Nonempty J] (hr : 2 ≤ r) (hn : 3 * n + 1 = 4 ^ r)
    (hk : k + 2 * r = n) (hk' : 1 ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    (hl : n.choose 2 * p ≤ 1) :
    (∃ a ≤ n, Stores a k block p ε) ↔ Fintype.card J * (n.choose 2 * p ^ 2) ≤ ε := by
  constructor
  · rintro ⟨a, ha, h⟩
    rcases lt_or_ge ε (Fintype.card J * p) with ht | ht
    · exact ((stores_iff_perfect hr hn hk hk' ha hp hp' he ht).mp h).2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ht
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left hp hl
  intro hh
  obtain ⟨S, hv, hs⟩ := perfect_family hr hn
  obtain ⟨M, hm⟩ := S.exists_isBasis
  refine ⟨n, le_rfl, S, M, hm, by omega,
    (reliable_iff_perfect hm.isGeneratedBy hs hp hp').mpr ?_⟩
  rw [Fintype.card_fin]
  exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (min_le_left _ _)
    (Nat.cast_nonneg _)).trans hh)

end StabCode.Memory
