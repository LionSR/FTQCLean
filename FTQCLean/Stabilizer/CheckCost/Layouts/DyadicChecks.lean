/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.CheckDensity
import FTQCLean.Stabilizer.CodeFamilies.PowerChecks
import FTQCLean.Stabilizer.Bounds.DegenerateHamming

/-!
# Optimal row count and asymptotically optimal peak weight together

At block length `2^m`, `m ≥ 3`, exactly `m+2` rows suffice for
one-error correction. They can simultaneously be chosen to have
weight at most `3·2^(m−2)`. Among lists of this minimum length,
even the *mean* weight divided by block length tends to `3/4`.
-/

open Filter Topology Real Finset

namespace StabCode

variable {m : ℕ}

private theorem dyadic_size (hm : 3 ≤ m) : m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ]; omega

/-- The exact lower bound on the number of independent checks.
No positivity requirement on the logical dimension. -/
theorem dyadic_rank (hm : 3 ≤ m) {S : StabCode (Fin (2 ^ m))} (hd : S.DistGE 3) :
    m + 2 ≤ S.rank := by
  by_contra! h
  have hn := S.rank_add_numLogical
  rw [Fintype.card_fin] at hn
  have hk : 1 ≤ S.numLogical := by have := dyadic_size hm; omega
  have hh := (hamming_bound_rank (t := 1) hk hd).trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) (by omega : S.rank ≤ m + 1))
  simp [QCode.volume, sum_range_succ, pow_succ] at hh
  omega

theorem dyadic_pure (hm : 3 ≤ m) {S : StabCode (Fin (2 ^ m))}
    (hd : S.DistGE 3) (hr : S.rank ≤ m + 2) : ¬ S.IsDegenerateFor 1 := by
  intro hdeg
  have hh := (degenerate_hamming_rank hd hdeg).trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) hr)
  have hn : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  simp [QCode.volume, sum_range_succ, pow_succ] at hh
  omega

/-- **Simultaneous economy for a full infinite family.** Attain the
minimum number of checks and cap every row at three quarters of
the sites, with no divisibility restriction on `m`. -/
theorem dyadic_light (hm : 3 ≤ m) :
    ∃ (S : StabCode (Fin (2 ^ m))) (M : Fin (m + 2) → Pauli (Fin (2 ^ m))),
      S.DistGE 3 ∧ S.IsBasis M ∧ ∀ j, 4 * (M j).weight ≤ 3 * 2 ^ m := by
  have h8 : 8 ∣ 2 ^ m := pow_dvd_pow 2 hm
  obtain ⟨S, hr, hd⟩ := single_grid hm le_rfl h8
  obtain ⟨M, hM, hw⟩ := exists_light_basis hd (dyadic_pure hm hd hr)
  have he : S.rank = m + 2 := hr.antisymm (dyadic_rank hm hd)
  suffices ∃ M : Fin S.rank → Pauli (Fin (2 ^ m)),
      S.DistGE 3 ∧ S.IsBasis M ∧ ∀ j, 4 * (M j).weight ≤ 3 * 2 ^ m by
    rw [he] at this
    exact ⟨_, this⟩
  refine ⟨M, hd, hM, fun j => ?_⟩
  have hv := hw j
  rw [Fintype.card_fin] at hv
  omega

theorem nearHamming_dyadic :
    NearHamming atTop (fun m : ℕ => 2 ^ m) (fun m => m + 2) := by
  refine ⟨tendsto_pow_atTop_atTop_of_one_lt (by decide), ?_⟩
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 2).const_add 1
  rw [add_zero] at ht
  refine (ht.div_const (log 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  push_cast
  rw [log_pow]
  field_simp

/-- The mean and hence the optimum peak cannot improve the leading
constant in `dyadic_light`. -/
theorem dyadic_incidence_limit {C : ∀ m : ℕ, StabCode (Fin (2 ^ m))}
    {G : ∀ m : ℕ, Fin (m + 2) → Pauli (Fin (2 ^ m))}
    (hg : ∀ m, 3 ≤ m → (C m).IsGeneratedBy (G m) ∧ (C m).DistGE 3) :
    Tendsto (fun m => ((∑ j, (G m j).weight : ℕ) : ℝ) /
      (2 ^ m * ((m : ℝ) + 2))) atTop (𝓝 (3 / 4)) := by
  have hh := NearHamming.incidence_density (I := fun m => Fin (2 ^ m))
    (K := fun m => Fin (m + 2)) (C := C) (G := G) (l := atTop)
    (by simpa only [Fintype.card_fin] using nearHamming_dyadic)
    ((eventually_ge_atTop 3).mono hg)
  simpa using hh

end StabCode
