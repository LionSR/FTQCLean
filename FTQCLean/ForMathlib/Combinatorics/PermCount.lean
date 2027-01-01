/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Permutations mapping one set into another

For finite sets `A, D` of a finite type `B` with `|B| = b`, `|A| = s` and `|D| = t`, the number
`f(A)` of permutations `σ` of `B` with `σ(A) ⊆ D` satisfies

`f(A) · C(b, s) = b! · C(t, s)`,

and hence `f(A) ≤ b! (t / b)^s`. This is the one non-product estimate in the first-moment count
for random lifts of a complete bipartite graph
(`FTQCLean/Stabilizer/Expander/LiftedExpander/RandomLiftExpander.lean`): the probability that a
uniformly random permutation maps a fixed `s`-set into a fixed `t`-set is
`C(t, s) / C(b, s) ≤ (t / b)^s`.

**Proof** (double counting). `f(A)` depends only on `|A|`, since `σ ↦ σ ρ` matches the
permutations for `A` with those for `A' = ρ⁻¹(A)`. Summing `f(A')` over all `s`-sets `A'` counts
pairs `(σ, A')` with `A' ⊆ σ⁻¹(D)`; for each `σ` there are `C(t, s)` such `A'`.

## Main statements

* `Nat.choose_mul_pow_le_choose_mul_pow_of_le`: `C(t, s) b^s ≤ C(b, s) t^s` for `t ≤ b`.
* `Equiv.Perm.card_mapsTo_mul_choose`: `f(A) · C(b, s) = b! · C(t, s)`.
* `Equiv.Perm.card_mapsTo_le`: `f(A) ≤ b! (t / b)^s`.
-/

open Finset

namespace Nat

/-- For `t ≤ b`, `C(t, s) / C(b, s) ≤ (t / b)^s`, in the form `C(t, s) b^s ≤ C(b, s) t^s`: each
factor `(t - i) / (b - i)` of the ratio is at most `t / b`. -/
theorem choose_mul_pow_le_choose_mul_pow_of_le {t b : ℕ} (h : t ≤ b) (s : ℕ) :
    t.choose s * b ^ s ≤ b.choose s * t ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hst : (t - s) * b ≤ (b - s) * t := by
      rcases le_or_gt s t with hs | hs
      · have hsb : s ≤ b := hs.trans h
        zify [hs, hsb]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hs.le, zero_mul]
        exact Nat.zero_le _
    have key : t.choose (s + 1) * (s + 1) * b ^ (s + 1) ≤
        b.choose (s + 1) * (s + 1) * t ^ (s + 1) := by
      rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq, pow_succ, pow_succ]
      calc t.choose s * (t - s) * (b ^ s * b) = (t.choose s * b ^ s) * ((t - s) * b) := by ring
        _ ≤ (b.choose s * t ^ s) * ((b - s) * t) := Nat.mul_le_mul ih hst
        _ = b.choose s * (b - s) * (t ^ s * t) := by ring
    have key' : t.choose (s + 1) * b ^ (s + 1) * (s + 1) ≤
        b.choose (s + 1) * t ^ (s + 1) * (s + 1) := by
      calc _ = t.choose (s + 1) * (s + 1) * b ^ (s + 1) := by ring
        _ ≤ _ := key
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right key' (Nat.succ_pos s)

end Nat

namespace Equiv.Perm

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The number of permutations mapping `A` into `D` depends only on `|A|`: a permutation `ρ`
with `ρ(A') = A` matches `σ` (for `A`) with `σ ρ` (for `A'`). -/
theorem card_mapsTo_eq_of_card_eq (D : Finset B) {A A' : Finset B} (h : #A' = #A) :
    #{σ : Perm B | ∀ x ∈ A, σ x ∈ D} = #{σ : Perm B | ∀ x ∈ A', σ x ∈ D} := by
  obtain ⟨ρ, hρ⟩ := Perm.exists_map_finset_eq A' A h
  refine Finset.card_equiv (Equiv.mulRight ρ) fun σ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight,
    Perm.coe_mul, Function.comp_apply]
  rw [← hρ]
  simp only [Finset.mem_map_equiv]
  constructor
  · intro hσ x hx
    simpa using hσ (ρ x) (by simpa using hx)
  · intro hσ y hy
    simpa using hσ _ hy

/-- For a permutation `σ`, the `s`-sets `A'` with `σ(A') ⊆ D` number `C(|D|, s)`. -/
theorem card_powersetCard_mapsTo (D : Finset B) (σ : Perm B) (s : ℕ) :
    #{A' ∈ (univ : Finset B).powersetCard s | ∀ x ∈ A', σ x ∈ D} = (#D).choose s := by
  have h1 : ({A' ∈ (univ : Finset B).powersetCard s | ∀ x ∈ A', σ x ∈ D}) =
      (D.map σ.symm.toEmbedding).powersetCard s := by
    ext A'
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hc, hA⟩
      refine ⟨fun x hx ↦ Finset.mem_map.2 ⟨σ x, hA x hx, by simp⟩, hc⟩
    · rintro ⟨hA, hc⟩
      refine ⟨hc, fun x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 (hA hx)
      simpa using hy
  rw [h1, Finset.card_powersetCard, Finset.card_map]

/-- **Permutations mapping an `s`-set into a `t`-set** (double counting): if `|B| = b`, the
number `f(A)` of permutations `σ` of `B` with `σ(A) ⊆ D` satisfies
`f(A) · C(b, |A|) = b! · C(|D|, |A|)`. -/
theorem card_mapsTo_mul_choose (A D : Finset B) :
    #{σ : Perm B | ∀ x ∈ A, σ x ∈ D} * (Fintype.card B).choose #A =
      (Fintype.card B).factorial * (#D).choose #A := by
  set s := #A
  have hsum : ∑ A' ∈ (univ : Finset B).powersetCard s, #{σ : Perm B | ∀ x ∈ A', σ x ∈ D} =
      (Fintype.card B).factorial * (#D).choose s := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, card_powersetCard_mapsTo, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, smul_eq_mul]
  rw [← hsum, Finset.sum_congr rfl fun A' hA' ↦
    (card_mapsTo_eq_of_card_eq D (Finset.mem_powersetCard.1 hA').2).symm,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **The probability that a random permutation maps an `s`-set into a `t`-set is at most
`(t / b)^s`**: `f(A) ≤ b! (|D| / b)^{|A|}`, `b = |B|`. -/
theorem card_mapsTo_le (A D : Finset B) :
    (#{σ : Perm B | ∀ x ∈ A, σ x ∈ D} : ℝ) ≤
      (Fintype.card B).factorial * ((#D : ℝ) / Fintype.card B) ^ #A := by
  set f := #{σ : Perm B | ∀ x ∈ A, σ x ∈ D}
  set b := Fintype.card B
  set s := #A
  have hsb : s ≤ b := Finset.card_le_univ A
  have htb : #D ≤ b := Finset.card_le_univ D
  have hC : 0 < b.choose s := Nat.choose_pos hsb
  have hnat : f * b ^ s ≤ b.factorial * (#D) ^ s := by
    have h1 := card_mapsTo_mul_choose A D
    have h2 := Nat.choose_mul_pow_le_choose_mul_pow_of_le htb s
    refine Nat.le_of_mul_le_mul_right (c := b.choose s) ?_ hC
    calc f * b ^ s * b.choose s = (f * b.choose s) * b ^ s := by ring
      _ = b.factorial * ((#D).choose s * b ^ s) := by rw [h1]; ring
      _ ≤ b.factorial * (b.choose s * (#D) ^ s) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos b with hb | hb
  · have hs : s = 0 := by omega
    have : f ≤ b.factorial := by simpa [hs] using hnat
    rw [hs, pow_zero, mul_one]
    exact_mod_cast this
  · have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have hR : (f : ℝ) * (b : ℝ) ^ s ≤ b.factorial * (#D : ℝ) ^ s := by exact_mod_cast hnat
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hbR s)]
    exact hR

end Equiv.Perm
