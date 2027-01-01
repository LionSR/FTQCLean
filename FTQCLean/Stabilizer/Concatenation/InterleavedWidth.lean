/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation.InterleavedCapacity

/-!
# Bounding interleaved rates under a total width cap

New refinement of the bounded component length converse.
Write `r = 1 - 1/(m-1)` and `p = (1 - 1/m)/r`. Every rank-`s`
component of length below `m` has rate at most `r^s`. A length-`m`
component has rate at most `p r^s`, paying a single factor `p`
even when its rank is large. The total length constrains how many
of these factors can occur. There is no depth restriction.
-/

open Finset

namespace CSSCode.Width

noncomputable section

def perCheck (m : ℕ) : ℝ := 1 - 1 / ((m - 1 : ℕ) : ℝ)

def fullFactor (m : ℕ) := (1 - 1 / (m : ℝ)) / perCheck m

/-- Rate ceiling at length strictly less than `m^(t+1)`. -/
def ceiling (m a b t : ℕ) :=
  fullFactor m ^ t * perCheck m ^ (Nat.clog 2 a + Nat.clog 2 b)

variable {m n k a b t : ℕ}

theorem perCheck_pos (hm : 3 ≤ m) : 0 < perCheck m := by
  have h : 1 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m - 1)
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) h |>.trans_eq (by norm_num))

theorem perCheck_le (m : ℕ) : perCheck m ≤ 1 := sub_le_self _ (by positivity)

theorem one_le_fullFactor (hm : 3 ≤ m) : 1 ≤ fullFactor m := by
  rw [fullFactor, le_div_iff₀ (perCheck_pos hm), one_mul, perCheck]
  gcongr
  · exact_mod_cast (by omega : 0 < m - 1)
  · omega

theorem fullFactor_mul (hm : 3 ≤ m) :
    fullFactor m * perCheck m = 1 - 1 / (m : ℝ) :=
  div_mul_cancel₀ _ (perCheck_pos hm).ne'

private theorem layer (hm : 3 ≤ m) (hn : n ≤ m) {s : ℕ} (hs : k + s ≤ n) :
    (k : ℝ) ≤ n * fullFactor m ^ (if n = m then 1 else 0 : ℕ) * perCheck m ^ s := by
  split_ifs with he
  · subst n
    rw [pow_one]
    cases s with
    | zero =>
      rw [pow_zero, mul_one]
      exact le_trans (by exact_mod_cast (by omega : k ≤ m) : (k : ℝ) ≤ m)
        (le_mul_of_one_le_right (by positivity) (one_le_fullFactor hm))
    | succ s =>
      have h := redundancy_cost (m := m - 1) (n := m - 1) (t := s) (k := k)
        (by omega) le_rfl (by omega)
      rw [pow_succ', ← mul_assoc, mul_assoc (m : ℝ), fullFactor_mul hm,
        mul_sub, mul_one, mul_one_div_cancel (by positivity : (m : ℝ) ≠ 0)]
      unfold perCheck
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h ⊢
      exact h
  · rw [pow_zero, mul_one]
    exact redundancy_cost (m := m - 1) (by omega) (by omega) hs

/-- A bound on the number of layers at full length, derived solely
from total physical size. -/
private theorem full_count {ι : Type*} {s : Finset ι} {n : ι → ℕ} (hm : 3 ≤ m)
    (hp : 0 < ∏ i ∈ s, n i) (hw : ∏ i ∈ s, n i < m ^ (t + 1)) :
    (∑ i ∈ s, if n i = m then 1 else 0) ≤ t := by
  apply Nat.le_of_lt_succ
  apply (Nat.pow_lt_pow_iff_right (by omega : 1 < m)).mp
  rw [← prod_pow_eq_pow_sum]
  apply lt_of_le_of_lt _ hw
  apply prod_le_prod
  intro i hi
  have h := prod_ne_zero_iff.mp hp.ne' i hi
  split
  · rw [pow_one]
    omega
  · rw [pow_zero]
    omega

/-- **Width-sensitive converse.** Even a mixture of many smaller
components cannot evade the bound from a total length cap. -/
theorem rate_bound (h : InterleavedParameters m a b n k) (hm : 3 ≤ m) (hn : 0 < n)
    (hw : n < m ^ (t + 1)) : (k : ℝ) ≤ n * ceiling m a b t := by
  have hr := perCheck_pos hm
  have hp := one_le_fullFactor hm
  have hp' : 0 < fullFactor m := lt_of_lt_of_le zero_lt_one hp
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, ceiling]
    positivity
  cases h with
  | @code Q K _ _ _ C lx lz f L hc hx hz =>
    have hs := clog_add_le_sum_rank C f L (Nat.pos_of_ne_zero hk) hx hz
    rw [card_iterIndex] at hw hn
    have hcount := full_count hm hn hw
    rw [numLogical_iterate, card_iterIndex, Nat.cast_prod, Nat.cast_prod, ceiling, ← mul_assoc]
    have h1 := pow_le_pow_right₀ hp hcount
    have h2 := pow_le_pow_of_le_one hr.le (perCheck_le m) hs
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
      h2 (by positivity) (by positivity))
    rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i hi
    exact layer hm (hc i (mem_range.mp hi))
      (by rw [add_comm, (C i).toStabCode.rank_add_numLogical])

end

end CSSCode.Width
