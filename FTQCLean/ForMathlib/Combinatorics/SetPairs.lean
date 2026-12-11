/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bollobás's set-pairs inequality

**Theorem** (`SetPairs.sum_le_one`, Bollobás 1965). Let `(Aᵢ, Bᵢ)`, `i ∈ I`, be pairs of finite
sets with `Aᵢ ∩ Bᵢ = ∅` and `Aᵢ ∩ Bⱼ ≠ ∅` for `i ≠ j`. Then
`∑ᵢ 1 / C(|Aᵢ| + |Bᵢ|, |Aᵢ|) ≤ 1`.
In particular, if all `|Aᵢ| = a` and `|Bᵢ| = b`, there are at most `C(a + b, a)` pairs
(`SetPairs.card_le_choose`). Taking `Bᵢ` to be the complement of `Aᵢ` recovers the LYM inequality.

**Proof (induction on the ground set `X`).** If some `Bᵢ` is empty there is only one pair.
Otherwise, for each `x ∈ X`, the pairs `(Aᵢ, Bᵢ \ {x})` with `x ∉ Aᵢ` satisfy the hypotheses
on `X \ {x}`.
Summing the inductive bounds over `x`, a pair with `|Aᵢ| = a`, `|Bᵢ| = b` contributes
`b / C(a + b - 1, a) + (n - a - b) / C(a + b, a) = n / C(a + b, a)`, so `n ∑ᵢ 1 / C ≤ n`.

## References

* B. Bollobás, *On generalized graphs*, Acta Math. Acad. Sci. Hungar. 16 (1965).
* S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer (2011), §9.2.
-/

open Finset

namespace SetPairs

variable {α ι : Type*} [DecidableEq α]

/-- The weight `1 / C(|A| + |B|, |A|)` of a pair. -/
noncomputable def w (A B : Finset α) : ℝ := 1 / ((#A + #B).choose #A : ℝ)

theorem choose_pos' (a b : ℕ) : (0 : ℝ) < ((a + b).choose a : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)

/-- `b / C(a + b - 1, a) = (a + b) / C(a + b, a)` for `b ≥ 1`. -/
theorem key_identity (a b : ℕ) (hb : 1 ≤ b) :
    (b : ℝ) / ((a + (b - 1)).choose a : ℝ) = ((a + b : ℕ) : ℝ) / ((a + b).choose a : ℝ) := by
  have h := Nat.choose_mul_succ_eq (a + (b - 1)) a
  rw [show a + (b - 1) + 1 = a + b by omega, show a + b - a = b by omega] at h
  have h' : ((a + (b - 1)).choose a : ℝ) * ((a + b : ℕ) : ℝ) = ((a + b).choose a : ℝ) * b := by
    exact_mod_cast h
  have h1 := choose_pos' a (b - 1)
  have h2 := choose_pos' a b
  rw [div_eq_div_iff h1.ne' h2.ne']
  linarith

/-- **Bollobás's inequality.** -/
theorem sum_le_one : ∀ (n : ℕ) (X : Finset α), #X = n → ∀ (I : Finset ι) (A B : ι → Finset α),
    (∀ i ∈ I, A i ⊆ X ∧ B i ⊆ X) → (∀ i ∈ I, Disjoint (A i) (B i)) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (A i ∩ B j).Nonempty) → ∑ i ∈ I, w (A i) (B i) ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX I A B hsub hdisj hcross
  -- a pair with empty `B` is alone
  by_cases hB : ∃ i ∈ I, B i = ∅
  · obtain ⟨i, hi, hBi⟩ := hB
    have hI : I = {i} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
      by_contra hji
      obtain ⟨y, hy⟩ := hcross j hj i hi hji
      rw [hBi, inter_empty] at hy
      exact notMem_empty y hy
    rw [hI, sum_singleton, w, hBi, card_empty, add_zero, Nat.choose_self]
    simp
  push Not at hB
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have hBne : ∀ i ∈ I, (B i).Nonempty := fun i hi => hB i hi
  have hn : 1 ≤ n := by
    obtain ⟨y, hy⟩ := hBne i0 hi0
    rw [← hX]; exact card_pos.mpr ⟨y, (hsub i0 hi0).2 hy⟩
  -- the inductive bound at each point
  have hstep : ∀ x ∈ X, ∑ i ∈ I.filter (x ∉ A ·), w (A i) ((B i).erase x) ≤ 1 := by
    intro x hx
    refine ih (n - 1) (by omega) (X.erase x) (by rw [card_erase_of_mem hx, hX])
      (I.filter (x ∉ A ·)) A (fun i => (B i).erase x) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi
      refine ⟨fun y hy => mem_erase.mpr ⟨fun h => hi.2 (h ▸ hy), (hsub i hi.1).1 hy⟩,
        erase_subset_erase _ (hsub i hi.1).2⟩
    · intro i hi
      exact disjoint_of_subset_right (erase_subset _ _) (hdisj i (mem_filter.mp hi).1)
    · intro i hi j hj hij
      rw [mem_filter] at hi hj
      obtain ⟨y, hy⟩ := hcross i hi.1 j hj.1 hij
      rw [mem_inter] at hy
      exact ⟨y, mem_inter.mpr ⟨hy.1, mem_erase.mpr ⟨fun h => hi.2 (h ▸ hy.1), hy.2⟩⟩⟩
  have hsum : ∑ x ∈ X, ∑ i ∈ I.filter (x ∉ A ·), w (A i) ((B i).erase x) ≤ n := by
    calc ∑ x ∈ X, ∑ i ∈ I.filter (x ∉ A ·), w (A i) ((B i).erase x) ≤ ∑ _x ∈ X, (1 : ℝ) :=
          sum_le_sum hstep
      _ = n := by rw [sum_const, hX, nsmul_eq_mul, mul_one]
  -- swap the sums and evaluate each pair's contribution
  have hswap : ∑ x ∈ X, ∑ i ∈ I.filter (x ∉ A ·), w (A i) ((B i).erase x) =
      ∑ i ∈ I, ∑ x ∈ X.filter (· ∉ A i), w (A i) ((B i).erase x) :=
    sum_comm' fun x i => by simp only [mem_filter]; tauto
  have hpair : ∀ i ∈ I, ∑ x ∈ X.filter (· ∉ A i), w (A i) ((B i).erase x) =
      n * w (A i) (B i) := by
    intro i hi
    set a := #(A i)
    set b := #(B i)
    have hb : 1 ≤ b := card_pos.mpr (hBne i hi)
    have hab : a + b ≤ n := by
      rw [← hX, ← card_union_of_disjoint (hdisj i hi)]
      exact card_le_card (union_subset (hsub i hi).1 (hsub i hi).2)
    rw [← sum_filter_add_sum_filter_not _ (· ∈ B i)]
    have hfB : (X.filter (· ∉ A i)).filter (· ∈ B i) = B i := by
      ext y
      simp only [mem_filter]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨(hsub i hi).2 h, Finset.disjoint_right.mp (hdisj i hi) h⟩, h⟩
    have hcard : #((X.filter (· ∉ A i)).filter (· ∉ B i)) = n - a - b := by
      have h1 := card_filter_add_card_filter_not (s := X.filter (· ∉ A i)) (· ∈ B i)
      rw [hfB] at h1
      have h2 : #(X.filter (· ∉ A i)) = n - a := by
        have := card_filter_add_card_filter_not (s := X) (· ∈ A i)
        rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub i hi).1, hX] at this
        omega
      omega
    rw [hfB]
    have e1 : ∀ x ∈ B i, w (A i) ((B i).erase x) = 1 / ((a + (b - 1)).choose a : ℝ) := by
      intro x hx; rw [w, card_erase_of_mem hx]
    have e2 : ∀ x ∈ (X.filter (· ∉ A i)).filter (· ∉ B i),
        w (A i) ((B i).erase x) = w (A i) (B i) := by
      intro x hx; rw [erase_eq_of_notMem (mem_filter.mp hx).2]
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_const, sum_const, hcard, nsmul_eq_mul,
      nsmul_eq_mul, w, ← div_eq_mul_one_div, key_identity a b hb, mul_one_div]
    rw [← add_div, ← mul_one_div]
    congr 1
    push_cast [Nat.cast_sub (show a ≤ n by omega), Nat.cast_sub (show b ≤ n - a by omega)]
    ring
  rw [hswap, sum_congr rfl hpair, ← mul_sum] at hsum
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- **Uniform version.** If `|Aᵢ| = a` and `|Bᵢ| = b` for all `i`, there are at most
`C(a + b, a)` pairs. -/
theorem card_le_choose (X : Finset α) (I : Finset ι) (A B : ι → Finset α) {a b : ℕ}
    (ha : ∀ i ∈ I, #(A i) = a) (hb : ∀ i ∈ I, #(B i) = b)
    (hsub : ∀ i ∈ I, A i ⊆ X ∧ B i ⊆ X) (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (A i ∩ B j).Nonempty) :
    #I ≤ (a + b).choose a := by
  have h := sum_le_one #X X rfl I A B hsub hdisj hcross
  rw [sum_congr rfl fun i hi => by rw [w, ha i hi, hb i hi], sum_const, nsmul_eq_mul] at h
  have hc := choose_pos' a b
  rw [mul_one_div, div_le_one hc] at h
  exact_mod_cast h

end SetPairs
