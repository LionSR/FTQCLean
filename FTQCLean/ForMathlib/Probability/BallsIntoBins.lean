/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Balls into bins: the maximum load

Throw `m` balls independently and uniformly into `n` bins: an outcome is `x : Fin m → Fin n`,
all `n^m` equally likely. The load of bin `j` is the number of balls in it.

* `card_forall_eq`: exactly `n^(m - |T|)` outcomes put every ball of `T` into bin `j`;
* `card_load_ge`: at most `C(m, k) n^(m - k)` outcomes give bin `j` load `≥ k`;
* `card_maxLoad_ge`: at most `n · C(m, k) n^(m - k)` outcomes have some load `≥ k`;
* `prob_maxLoad_ge`: `P(max load ≥ k) ≤ n C(m, k) / n^k`;
* `prob_maxLoad_ge_self`: for `m = n` balls, `P(max load ≥ k) ≤ n / k!`.

Since `k! > n²` once `k ≈ 3 log n / log log n`, the maximum load of `n` balls in `n` bins is
`O(log n / log log n)` with high probability.
-/

open Finset

namespace BallsIntoBins

variable {m n : ℕ}

/-- The load of bin `j`. -/
def load (x : Fin m → Fin n) (j : Fin n) : ℕ := #(univ.filter fun i => x i = j)

/-- Outcomes sending every ball of `T` to bin `j`. -/
theorem card_forall_eq (T : Finset (Fin m)) (j : Fin n) :
    #(univ.filter fun x : Fin m → Fin n => ∀ i ∈ T, x i = j) = n ^ (m - #T) := by
  have e : (univ.filter fun x : Fin m → Fin n => ∀ i ∈ T, x i = j) =
      Fintype.piFinset fun i => if i ∈ T then {j} else univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · exact mem_singleton.mpr (h i hi)
      · exact mem_univ _
    · intro h i hi
      have := h i
      simp only [hi, ↓reduceIte] at this
      exact mem_singleton.mp this
  rw [e, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun i => if i ∈ T then 1 else n) fun i _ => by split_ifs <;> simp,
    prod_ite, prod_const, prod_const, one_pow, one_mul]
  congr 1
  have : (univ.filter fun i : Fin m => i ∉ T) = Tᶜ := by ext; simp
  rw [this, card_compl, Fintype.card_fin]

/-- A single bin receives at least `k` balls in at most `C(m, k) n^(m - k)` outcomes. -/
theorem card_load_ge (j : Fin n) (k : ℕ) :
    #(univ.filter fun x : Fin m → Fin n => k ≤ load x j) ≤ m.choose k * n ^ (m - k) := by
  have hsub : (univ.filter fun x : Fin m → Fin n => k ≤ load x j) ⊆
      (powersetCard k (univ : Finset (Fin m))).biUnion
        fun T => univ.filter fun x : Fin m → Fin n => ∀ i ∈ T, x i = j := by
    intro x hx
    have hx' : k ≤ load x j := (mem_filter.mp hx).2
    obtain ⟨T, hT, hTk⟩ := exists_subset_card_eq hx'
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    refine ⟨T, ⟨subset_univ _, hTk⟩, fun i hi => ?_⟩
    have := hT hi
    simp only [mem_filter, mem_univ, true_and] at this
    exact this
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  rw [sum_congr rfl fun T hT => by rw [card_forall_eq, (mem_powersetCard.mp hT).2],
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Some bin receives at least `k` balls in at most `n C(m, k) n^(m - k)` outcomes. -/
theorem card_maxLoad_ge (k : ℕ) :
    #(univ.filter fun x : Fin m → Fin n => ∃ j, k ≤ load x j) ≤
      n * (m.choose k * n ^ (m - k)) := by
  have hsub : (univ.filter fun x : Fin m → Fin n => ∃ j, k ≤ load x j) ⊆
      univ.biUnion fun j => univ.filter fun x : Fin m → Fin n => k ≤ load x j := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact hx
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ j, #(univ.filter fun x : Fin m → Fin n => k ≤ load x j)
      ≤ ∑ _j : Fin n, m.choose k * n ^ (m - k) := sum_le_sum fun j _ => card_load_ge j k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Maximum load**: `P(max load ≥ k) ≤ n C(m, k) / n^k`. -/
theorem prob_maxLoad_ge (hn : 0 < n) {k : ℕ} (hk : k ≤ m) :
    (#(univ.filter fun x : Fin m → Fin n => ∃ j, k ≤ load x j) : ℝ) / (n : ℝ) ^ m ≤
      n * m.choose k / (n : ℝ) ^ k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := card_maxLoad_ge (m := m) (n := n) k
  have h' : (#(univ.filter fun x : Fin m → Fin n => ∃ j, k ≤ load x j) : ℝ) ≤
      n * (m.choose k * (n : ℝ) ^ (m - k)) := by exact_mod_cast h
  calc (#(univ.filter fun x : Fin m → Fin n => ∃ j, k ≤ load x j) : ℝ) * (n : ℝ) ^ k
      ≤ n * (m.choose k * (n : ℝ) ^ (m - k)) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h' (by positivity)
    _ = n * m.choose k * (n : ℝ) ^ m := by
        rw [show (n : ℝ) ^ m = (n : ℝ) ^ (m - k) * (n : ℝ) ^ k by
          rw [← pow_add, Nat.sub_add_cancel hk]]
        ring

/-- **`n` balls in `n` bins**: `P(max load ≥ k) ≤ n / k!`. -/
theorem prob_maxLoad_ge_self (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    (#(univ.filter fun x : Fin n → Fin n => ∃ j, k ≤ load x j) : ℝ) / (n : ℝ) ^ n ≤
      n / k.factorial := by
  refine (prob_maxLoad_ge hn hk).trans ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hc hn'.le
  rw [le_div_iff₀ (by positivity)] at hc
  nlinarith [hn'.le]

end BallsIntoBins
