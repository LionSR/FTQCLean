/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Optimum

/-!
# Sharp depth and near-sharp hardware at dyadic widths

Write `b = 2^e`, `d = 2^p`, `n = b^(2u)`, `r = 3ub`, `A = 3un/d`.
In the parameter regions below, the *minimum* depth at payload
`n-r` and `A` controls is exactly `(2u-1)e - p + d`. The clock uses
`3un + A - r` two-qubit gates. There are simultaneous lower bounds
on control count and total gate count at this deadline.
-/

open StabCode

namespace PauliReadout.Latin

variable {u e p : ℕ}

/-- All resources in common units. `E` is an upper bound on the
possible reduction in data gates compared with `3un`. -/
def Frontier (n r u d h E : ℕ) : Prop :=
  let A := r * 2 ^ h
  let k := n - r
  Direct n k A (3 * u * n + A - r) (h + d) ∧
  leastDepth n k A = h + d ∧
  (∀ B G T, Relaxed n k B G T → 3 * u * n ≤ G + E) ∧
  ∀ B G T, Direct n k B G T → T ≤ h + d →
    A ≤ B + E / (d - 1) ∧ 3 * u * n + A ≤ G + r + E + E / (d - 1)

/-- A single check on the allowance certifies the exact deadline
and both lower bounds. -/
theorem frontier {b d h E : ℕ} (hu : 2 ≤ u) (hb : 0 < b) (he : 2 ∣ b)
    (hd : 3 * u ≤ d) (hd' : d ∣ b) (hc : 2 ^ h * (b * d) = b ^ (2 * u))
    (hl : allowance (3 * u * b) u ≤ E) (hl' : E < 3 * u * b * 2 ^ h) :
    Frontier (b ^ (2 * u)) (3 * u * b) u d h E := by
  refine ⟨direct hu hb he hd hd' hc le_rfl, minimum hu hb he hd hd' hc le_rfl (by omega),
    fun _ _ _ hx => ?_, fun _ _ _ hx ht => ?_⟩
  · exact (hx.sparse_cut u h).1.trans (Nat.add_le_add_left hl _)
  obtain ⟨ha, hg⟩ := hx.price ht (by omega) (saturated hc).le le_rfl
  have hh := Nat.div_le_div_right (c := d - 1) hl
  omega

private theorem height_id (hu : 2 ≤ u) (hp : p ≤ e) :
    2 ^ ((2 * u - 1) * e - p) * ((2 : ℕ) ^ e * 2 ^ p) = (2 ^ e) ^ (2 * u) := by
  have hh : p ≤ (2 * u - 1) * e := hp.trans
    (Nat.le_mul_of_pos_left _ (by omega))
  rw [← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have he := congrArg (· * e) (Nat.sub_add_cancel (by omega : 1 ≤ 2 * u))
  have he' := Nat.sub_add_cancel hh
  linarith

/-- **A growing range of row and width exponents.** The hypothesis
`p+5u ≤ e` is a sufficient finite condition, not needed by the
Latin construction itself. It lets `u` grow with the alphabet. -/
theorem dyadic_frontier (hu : 2 ≤ u) (hd : 3 * u ≤ 2 ^ p) (he : p + 5 * u ≤ e) :
    Frontier ((2 ^ e) ^ (2 * u)) (3 * u * 2 ^ e) u (2 ^ p) ((2 * u - 1) * e - p)
      (27 ^ u * (2 ^ e) ^ (2 * u - 1)) := by
  have hb : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) _
  have hh := height_id hu (show p ≤ e by omega)
  refine frontier hu (by positivity)
    (dvd_pow_self _ (by omega)) hd (pow_dvd_pow _ (by omega)) hh
      (allowance_latin (by omega) hb) ?_
  have hl : 27 ^ u * 2 ^ p < 3 * u * 2 ^ e := by
    have hv : 27 ^ u * 2 ^ p ≤ 2 ^ e := by
      refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 27 ≤ 2 ^ 5) u)).trans ?_
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact hv.trans_lt (lt_mul_of_one_lt_left (by positivity) (by omega))
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ p)
  have h₁ := Nat.mul_lt_mul_of_pos_right hl
    (show 0 < (2 ^ e) ^ (2 * u - 1) by positivity)
  have h₂ := saturated hh
  rw [mul_assoc (3 * u), ← pow_succ', Nat.sub_add_cancel (show 1 ≤ 2 * u by omega)] at h₁
  linarith

/-- **Six incidences per data site.** Up to `2^(e-2)` data ticks,
the exact optimum is `3e-p+2^p` layers. The required controls are
within `19 b³/(d-1)` of the exhibited hardware at that deadline,
even when the competitors use different codes and generators. -/
theorem six_frontier (hp : 3 ≤ p) (he : p + 2 ≤ e) :
    Frontier ((2 ^ e) ^ 4) (6 * 2 ^ e) 2 (2 ^ p) (3 * e - p)
      (18 * (2 ^ e) ^ 3 + 9 * (2 ^ e) ^ 2 + 43 * 2 ^ e + 2) := by
  rw [← allowance_six (by positivity : 0 < 2 ^ e)]
  have hb : 32 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ e by omega)
  have hd : 6 ≤ 2 ^ p := (show 6 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) hp)
  have hh := height_id (by decide : 2 ≤ 2) (show p ≤ e by omega)
  refine frontier (by decide : 2 ≤ 2) (by positivity)
    (dvd_pow_self _ (by omega)) hd (pow_dvd_pow _ (by omega)) hh
      le_rfl ?_
  refine (allowance_six_le (show 13 ≤ 2 ^ e by omega)).trans_lt ?_
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) he
  rw [pow_add] at hi
  have hl : 19 * 2 ^ p < 6 * 2 ^ e := by
    have hh' : 0 < 2 ^ p := by positivity
    norm_num at hi
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ p)
  have h₁ := Nat.mul_lt_mul_of_pos_right hl (show 0 < (2 ^ e) ^ 3 by positivity)
  have h₂ : 2 ^ p * (6 * 2 ^ e * 2 ^ (3 * e - p)) = 6 * (2 ^ e) ^ 4 := saturated hh
  linarith

end PauliReadout.Latin
