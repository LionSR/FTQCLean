/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.JointSurvival

/-!
# Choosing a fixed number of survivors

Select exactly `r` atoms uniformly without replacement from the moving
set `U`. The remaining moving atoms undergo complete dephasing.
All stationary atoms may be perfect. The probability of preserving a
prescribed set of movers is hypergeometric and at most the corresponding
independent survival probability.
-/

open Finset

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {U : Finset A} {r : ℕ} {q : ℝ}

private theorem fixed_fraction {n k : ℕ} (hr : r ≤ n) (hk : k ≤ r)
    (hq : q ≤ 1) (hs : r ≤ q * n) :
    ((n - k).choose (r - k) : ℝ) ≤ (n.choose r : ℝ) * q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := Nat.add_one_mul_choose_eq (n - (k + 1)) (r - (k + 1))
    rw [show n - (k + 1) + 1 = n - k by omega,
      show r - (k + 1) + 1 = r - k by omega] at hm
    have he : ((n - k : ℕ) : ℝ) * (Nat.choose (n - (k + 1)) (r - (k + 1)) : ℝ) =
        ((n - k).choose (r - k) : ℝ) * (r - k : ℕ) := by exact_mod_cast hm
    have hq' : ((r - k : ℕ) : ℝ) ≤ q * (n - k : ℕ) := by
      rw [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k ≤ r)]
      nlinarith only [hs, mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) k)]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < n - k) : (0 : ℝ) < _)
    rw [he, pow_succ]
    have hi := ih (by omega)
    exact (mul_le_mul hi hq' (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hi)).trans_eq
      (by ring)

namespace UniformSurvivors

/-- A zero flag preserves the atom. -/
def mask (U R : Finset A) (i : A) : F2 :=
  if i ∈ U ∧ i ∉ R then 1 else 0

/-- Uniform distribution pushed forward to physical masks. -/
noncomputable def law (U : Finset A) (r : ℕ) (j : A → F2) : ℝ :=
  ∑ R ∈ U.powersetCard r, if mask U R = j then (U.card.choose r : ℝ)⁻¹ else 0

theorem nonneg (U : Finset A) (r : ℕ) (j : A → F2) : 0 ≤ law U r j :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem total (hr : r ≤ U.card) : ∑ j, law U r j = 1 := by
  simp only [law]
  rw [sum_comm]
  have ht : 0 < U.card.choose r := Nat.choose_pos hr
  simp [card_powersetCard, (Nat.cast_ne_zero.mpr ht.ne' : (U.card.choose r : ℝ) ≠ 0)]

theorem intact (U : Finset A) (r : ℕ) (S : Finset A) :
    intactMass (law U r) S =
      (#((U.powersetCard r).filter (S ∩ U ⊆ ·)) : ℝ) * (U.card.choose r : ℝ)⁻¹ := by
  have he (R : Finset A) : (∀ i ∈ S, mask U R i = 0) ↔ S ∩ U ⊆ R := by
    simp [mask, Finset.subset_iff, and_imp]
  rw [intactMass, ← sum_filter]
  simp only [law]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_filter, mem_univ, true_and, he]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- A common cap for moving sites suffices, even when `U` is empty. -/
theorem survival (hr : r ≤ U.card) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : r ≤ q * U.card) :
    JointSurvival (law U r) (fun i => if i ∈ U then q else 1) := by
  intro S
  rw [intact, ← prod_filter, filter_mem_eq_inter, prod_const]
  by_cases h : (S ∩ U).card ≤ r
  · rw [card_filter_powersetCard_subset _ _ _ inter_subset_right h, ← div_eq_mul_inv,
      div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hr)), mul_comm _ (Nat.choose _ _ : ℝ)]
    exact fixed_fraction hr h hq' hs
  have h₀ : (U.powersetCard r).filter (S ∩ U ⊆ ·) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro R hR
    obtain ⟨hR', hs'⟩ := mem_filter.mp hR
    exact h ((card_le_card hs').trans_eq (mem_powersetCard.mp hR').2)
  rw [h₀, card_empty, Nat.cast_zero, zero_mul]
  positivity

end UniformSurvivors

end AtomArray.Transport.PhaseNoise
