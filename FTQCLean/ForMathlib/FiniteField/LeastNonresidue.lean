/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Basic

/-!
# The least quadratic nonresidue

Let `p` be an odd prime and `n` the least positive integer that is not a square modulo `p`.

* `lt_prime`: `n < p` (there is a nonresidue below `p`);
* `mul_pred_lt` (**elementary bound**): `n (n - 1) < p`, so `n < 1/2 + √p`.

Proof: put `m = ⌊p / n⌋ + 1`. Then `0 < m n - p < n`, so `m n - p` is a square, hence `m n` is a
square modulo `p`, and `m` is a nonresidue (a square times the nonresidue `n` is not a square).
By minimality `m ≥ n`, i.e. `⌊p / n⌋ ≥ n - 1`.
-/

open Finset

namespace LeastNonresidue

variable {p : ℕ} [Fact p.Prime]

theorem lt_prime (hp : p ≠ 2) {n : ℕ}
    (hmin : ∀ k, 0 < k → k < n → IsSquare (k : ZMod p)) : n < p := by
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  by_contra! h
  have hr0 : r ≠ 0 := fun h0 => hr (h0 ▸ ⟨0, by ring⟩)
  have hv : 0 < r.val := by
    rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]; exact hr0
  apply hr
  have := hmin r.val hv (lt_of_lt_of_le (ZMod.val_lt r) h)
  rwa [ZMod.natCast_zmod_val] at this

/-- **The least quadratic nonresidue `n` modulo an odd prime `p` satisfies `n (n - 1) < p`.** -/
theorem mul_pred_lt (hp : p ≠ 2) {n : ℕ} (hn : ¬IsSquare (n : ZMod p))
    (hmin : ∀ k, 0 < k → k < n → IsSquare (k : ZMod p)) : n * (n - 1) < p := by
  have hnp := lt_prime hp hmin
  have hn2 : 2 ≤ n := by
    by_contra! h
    interval_cases n
    · exact hn ⟨0, by simp⟩
    · exact hn ⟨1, by simp⟩
  have hpp : p.Prime := Fact.out
  -- `n ∤ p`
  have hmod : p % n ≠ 0 := by
    intro h
    have hdvd : n ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hpp.eq_one_or_self_of_dvd n hdvd with h1 | h1 <;> omega
  have hdiv := Nat.div_add_mod p n
  have hmod_lt := Nat.mod_lt p (by omega : 0 < n)
  have e1 : (p / n + 1) * n = n * (p / n) + n := by ring
  obtain ⟨m, hm⟩ : ∃ m, m = p / n + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = n - p % n := ⟨_, rfl⟩
  have hk_eq : m * n = p + k := by subst hm hk; omega
  have hk_pos : 0 < k := by omega
  have hk_lt : k < n := by omega
  have hksq := hmin k hk_pos hk_lt
  have hmn : ((m : ℕ) : ZMod p) * (n : ZMod p) = (k : ZMod p) := by
    rw [← Nat.cast_mul, hk_eq, Nat.cast_add, ZMod.natCast_self, zero_add]
  -- `m` is not a square, so `m ≥ n`
  have hm_ge : n ≤ m := by
    by_contra! hlt
    have hm0 : 0 < m := by rw [hm]; exact Nat.succ_pos _
    have hmsq := hmin m hm0 hlt
    have hm_ne : (m : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd hm0 hd
      omega
    apply hn
    have : (n : ZMod p) = (k : ZMod p) * (m : ZMod p)⁻¹ := by
      rw [← hmn]; field_simp
    rw [this]
    exact hksq.mul hmsq.inv
  have : n * (n - 1) ≤ n * (p / n) := Nat.mul_le_mul_left n (by omega)
  omega

end LeastNonresidue
