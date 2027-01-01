/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Compression
import FTQCLean.Stabilizer.CheckCost.CornerParity.Reduction

/-!
# The first length attaining a specified work premium

Padding costs exactly one gate per added site. For each excess
budget that can be met at all, feasibility in the physical length
is a closed ray. Its endpoint obeys the same obstruction as any
generating list with bounded peak load.
-/

open Finset Symp.Checks

namespace StabCode.Work

variable {n k e f R : ℕ}

/-- Minimum spare sites at an excess budget, whenever it is feasible. -/
noncomputable def spare (k e : ℕ) := sInf {R : ℕ | Fits k R e}

/-- Least redundancy from which the minimum work is always
the affine expression `n+2k+premium k`. -/
noncomputable def onset (k : ℕ) := spare k (premium k)

theorem Fits.spare_le (h : Fits k R e) : spare k e ≤ R := Nat.sInf_le h

theorem spare_spec (he : premium k ≤ e) : Fits k (spare k e) e := by
  apply Nat.sInf_mem (s := {R | Fits k R e})
  exact ⟨_, (optimum_fits k).mono le_rfl he⟩

theorem spare_anti (he : premium k ≤ e) (hef : e ≤ f) : spare k f ≤ spare k e :=
  ((spare_spec he).mono le_rfl hef).spare_le

/-- Exact feasibility for work prices at any length. -/
theorem iff_spare : Work n k 3 (n + 2 * k + e) ↔ premium k ≤ e ∧ k + spare k e ≤ n := by
  refine ⟨fun h => ?_, fun ⟨he, hn⟩ => (spare_spec he).at_length hn⟩
  have hl := h.lower
  obtain ⟨S, M, hb, hd, hk, hg⟩ := h
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have hf : Fits k (n - k) e := ⟨n, by omega, S, M, hb, hd, hk, hg⟩
  have := hf.spare_le
  omega

theorem iff_onset : Work n k 3 (n + 2 * k + premium k) ↔ k + onset k ≤ n := by
  rw [iff_spare, and_iff_right le_rfl, onset]

theorem onset_le (k : ℕ) : onset k ≤ allowance k (premium k) :=
  (optimum_fits k).spare_le

/-- The obstruction applies to every physical length when the
budget is near optimal. -/
theorem space_moment (h : Work n k 3 (n + 2 * k + e)) (hs : 11 * slack k e ≤ k.sqrt) :
    3 * k.sqrt ≤ n - k + slack k e ∧ 9 * k ≤ (n - k) ^ 2 + 9 * slack k e ^ 2 + 24 * e := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨S, M, hm, hd, hl, hg⟩ := h
  have hp (i) : siteLoad (fun j => (M j).toSymp) i ≤ S.rank :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨_, _, _, _, _, h, ht, -⟩ := hm.isGeneratedBy.limited_profile hd hl hg hp hk
  obtain ⟨_, hb, hu, _⟩ := h.rigidity hs
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  refine ⟨by omega, ?_⟩
  linarith only [h.moment, Nat.pow_le_pow_left (ht.trans (show S.rank ≤ n - k by omega)) 2,
    Nat.pow_le_pow_left hb 2]

theorem spare_lower (he : premium k ≤ e) :
    3 * k.sqrt ≤ spare k e + 33 * slack k e := by
  by_cases hs : 11 * slack k e ≤ k.sqrt
  · have hu := (((spare_spec he).at_length le_rfl).space_moment hs).1
    omega
  omega

theorem onset_bounds (k : ℕ) :
    3 * k.sqrt ≤ onset k + 33 * slack k (premium k) ∧
    3 * onset k + 14 * k.sqrt ≤ 3 * premium k + 527 :=
  ⟨spare_lower le_rfl, by have := onset_le k; have := optimum_allowance k; omega⟩

end StabCode.Work
