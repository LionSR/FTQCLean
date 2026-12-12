/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.NewtonInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Maclaurin's inequalities

For positive reals `x₁, …, xₙ` with normalised elementary symmetric means
`Eₖ = eₖ / C(n, k)`, **Maclaurin's inequalities** state
`E₁ ≥ E₂^{1/2} ≥ ⋯ ≥ Eₙ^{1/n}`.
The two ends give the AM–GM inequality.

* `esymm_pos` : `eₖ > 0` for `k ≤ n`.
* `pow_succ_le` : `E_{k+1}^k ≤ E_k^{k+1}` (power form), by induction from Newton's inequalities
  `E_{k-1} E_{k+1} ≤ E_k²`.
* `maclaurin` : `E_{k+1}^{1/(k+1)} ≤ E_k^{1/k}` for `k ≥ 1`.
-/

open Finset

namespace Maclaurin

/-- The normalised elementary symmetric mean `Eₖ = eₖ / C(n, k)`. -/
noncomputable def E (s : Multiset ℝ) (k : ℕ) : ℝ := s.esymm k / (Multiset.card s).choose k

theorem sum_pos_of_pos {m : Multiset ℝ} (h : ∀ a ∈ m, 0 < a) (hm : m ≠ 0) : 0 < m.sum := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a m _ =>
    rw [Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons_self a m)
    have : 0 ≤ m.sum := Multiset.sum_nonneg fun x hx => (h x (Multiset.mem_cons_of_mem hx)).le
    linarith

theorem esymm_pos {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) {k : ℕ} (hk : k ≤ Multiset.card s) :
    0 < s.esymm k := by
  rw [Multiset.esymm]
  refine sum_pos_of_pos ?_ ?_
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
    exact Multiset.prod_pos fun x hx =>
      hs x (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hx)
  · intro h0
    have := congrArg Multiset.card h0
    rw [Multiset.card_map, Multiset.card_powersetCard, Multiset.card_zero] at this
    exact (Nat.choose_pos hk).ne' this

theorem E_pos {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) {k : ℕ} (hk : k ≤ Multiset.card s) :
    0 < E s k :=
  div_pos (esymm_pos hs hk) (by exact_mod_cast Nat.choose_pos hk)

theorem E_zero (s : Multiset ℝ) : E s 0 = 1 := by simp [E]

/-- **Maclaurin's inequality**, power form: `E_{k+1}^k ≤ E_k^{k+1}`. -/
theorem pow_succ_le {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) :
    ∀ k, k + 1 ≤ Multiset.card s → E s (k + 1) ^ k ≤ E s k ^ (k + 1)
  | 0, _ => by simp [E_zero]
  | k + 1, hk => by
    have ih := pow_succ_le hs k (by omega)
    have hN := NewtonInequalities.newton s (k := k + 1) (by omega) hk
    rw [show k + 1 - 1 = k by omega] at hN
    change E s k * E s (k + 1 + 1) ≤ E s (k + 1) ^ 2 at hN
    have hk0 := E_pos hs (k := k) (by omega)
    have hk1 := E_pos hs (k := k + 1) (by omega)
    have hk2 := E_pos hs (k := k + 1 + 1) hk
    -- `(E_k E_{k+2})^{k+1} ≤ E_{k+1}^{2(k+1)}`
    have h1 : (E s k * E s (k + 1 + 1)) ^ (k + 1) ≤ (E s (k + 1) ^ 2) ^ (k + 1) :=
      pow_le_pow_left₀ (mul_pos hk0 hk2).le hN _
    -- `E_{k+1}^k E_{k+2}^{k+1} ≤ E_k^{k+1} E_{k+2}^{k+1}`
    have h2 : E s (k + 1) ^ k * E s (k + 1 + 1) ^ (k + 1) ≤
        E s k ^ (k + 1) * E s (k + 1 + 1) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right ih (pow_pos hk2 _).le
    have h3 : E s (k + 1) ^ k * E s (k + 1 + 1) ^ (k + 1) ≤
        E s (k + 1) ^ k * E s (k + 1) ^ (k + 1 + 1) := by
      calc E s (k + 1) ^ k * E s (k + 1 + 1) ^ (k + 1)
          ≤ E s k ^ (k + 1) * E s (k + 1 + 1) ^ (k + 1) := h2
        _ = (E s k * E s (k + 1 + 1)) ^ (k + 1) := by rw [mul_pow]
        _ ≤ (E s (k + 1) ^ 2) ^ (k + 1) := h1
        _ = E s (k + 1) ^ k * E s (k + 1) ^ (k + 1 + 1) := by rw [← pow_mul, ← pow_add]; ring_nf
    exact le_of_mul_le_mul_left h3 (pow_pos hk1 _)

/-- **Maclaurin's inequality**: `E_{k+1}^{1/(k+1)} ≤ E_k^{1/k}` for `k ≥ 1`. -/
theorem maclaurin {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k + 1 ≤ Multiset.card s) :
    E s (k + 1) ^ (1 / (k + 1 : ℝ)) ≤ E s k ^ (1 / (k : ℝ)) := by
  have h := pow_succ_le hs k hkn
  have hk0 := E_pos hs (k := k) (by omega)
  have hk1 := E_pos hs (k := k + 1) hkn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set r : ℝ := 1 / ((k : ℝ) * (k + 1))
  have hr : 0 < r := by positivity
  have h' := Real.rpow_le_rpow (pow_pos hk1 k).le h hr.le
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk1.le,
    ← Real.rpow_mul hk0.le] at h'
  have e1 : (k : ℝ) * r = 1 / (k + 1 : ℝ) := by
    simp only [r]; field_simp
  have e2 : ((k + 1 : ℕ) : ℝ) * r = 1 / (k : ℝ) := by
    simp only [r]; push_cast; field_simp
  rwa [e1, e2] at h'

end Maclaurin
