/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A finite local lemma and its converse estimate

Let `F S` be the mass of simultaneous success on `S`. Each test is independent
of simultaneous success off a neighborhood of at most `D` tests. The usual
conditional-probability induction of the Lovász local lemma shows that the
tests with failure probability at most `1/(4D)` can all succeed at once. In
the other direction we give a power bound for joint success on the remaining
tests. No division by a conditional probability or normalization is needed.
-/

open Finset

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- Properties of joint success probabilities used by the local lemma. The
third field is monotonicity of the mass of failing `i` while passing the
specified tests. The neighborhoods can be directed. -/
structure LocalAvoidance (F : Finset ι → ℝ) (N : ι → Finset ι) (p : ι → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ F S
  antitone : Antitone F
  failure : ∀ i, Antitone (fun S => F S - F (insert i S))
  remote : ∀ i S, Disjoint S (N i) → F (insert i S) = p i * F S

namespace LocalAvoidance

variable {F : Finset ι → ℝ} {N : ι → Finset ι} {p : ι → ℝ} {D : ℕ}

/-- Union bound after restricting to the successful outcomes on `S`. -/
private theorem drop_le (h : LocalAvoidance F N p) (S T : Finset ι) :
    F S - F (S ∪ T) ≤ ∑ i ∈ T, (F S - F (insert i S)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [union_insert, sum_insert hi]
    have h' : F (S ∪ T) - F (insert i (S ∪ T)) ≤ F S - F (insert i S) :=
      h.failure i subset_union_left
    linarith

private theorem conditional (h : LocalAvoidance F N p)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) {L : Finset ι}
    (hl : ∀ i ∈ L, 4 * (D : ℝ) * (1 - p i) ≤ 1)
    (S : Finset ι) (hs : S ⊆ L) (i : ι) (hi : i ∈ L) :
    2 * (D : ℝ) * (F S - F (insert i S)) ≤ F S ∧
      (p i ≤ 1 → F S - F (insert i S) ≤ 2 * (1 - p i) * F S) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast hd
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let T := S \ N i
    let B := S ∩ N i
    have hT : T ⊆ S := sdiff_subset
    have hF : F T ≤ 2 * F S := by
      by_cases he : T = S
      · rw [he]
        linarith [h.nonneg S]
      have ht : T ⊂ S := ssubset_iff_subset_ne.2 ⟨hT, he⟩
      have hu : T ∪ B = S := sdiff_union_inter S (N i)
      have hb : (B.card : ℝ) ≤ D := by
        exact_mod_cast (card_le_card (inter_subset_right (s₁ := S))).trans (hn i)
      have hsum : 2 * (D : ℝ) * (F T - F S) ≤ (D : ℝ) * F T := by
        calc
          _ ≤ 2 * (D : ℝ) * ∑ j ∈ B, (F T - F (insert j T)) :=
            mul_le_mul_of_nonneg_left (by simpa only [hu] using h.drop_le T B) (by positivity)
          _ ≤ ∑ _j ∈ B, F T := by
            rw [Finset.mul_sum]
            exact sum_le_sum fun j hj => (ih T ht (hT.trans hs) j (hs (mem_inter.1 hj).1)).1
          _ = B.card * F T := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hb (h.nonneg T)
      apply (mul_le_mul_iff_right₀ hD).mp
      linarith
    have hfail : F S - F (insert i S) ≤ F T - F (insert i T) := h.failure i hT
    rw [h.remote i T sdiff_disjoint] at hfail
    have h1 := mul_le_mul_of_nonneg_right (hl i hi) (h.nonneg T)
    have h2 := mul_le_mul_of_nonneg_left hfail hD.le
    refine ⟨by linarith, fun hp => ?_⟩
    linarith [mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hp)]

/-- **Symmetric local lemma.** A family of sufficiently reliable tests
can all succeed. A bound on the size of each closed neighborhood suffices. -/
theorem pos (h : LocalAvoidance F N p) (h0 : 0 < F ∅)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (L : Finset ι)
    (hl : ∀ i ∈ L, 4 * (D : ℝ) * (1 - p i) ≤ 1) : 0 < F L := by
  have he (S : Finset ι) (hs : S ⊆ L) : 0 < F S := by
    induction S using Finset.induction_on with
    | empty => exact h0
    | insert i S _ ih =>
      have hs' : S ⊆ L := (subset_insert i S).trans hs
      have hcond := (h.conditional hd hn hl S hs' i (hs (mem_insert_self _ _))).1
      have hD : (1 : ℝ) ≤ D := by exact_mod_cast hd
      have hle : F (insert i S) ≤ F S := h.antitone (subset_insert i S)
      nlinarith [ih hs', mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 hle)]
  exact he L Subset.rfl

/-- A quantitative form of local avoidance. The cost of imposing a reliable
test is controlled by its own failure probability even after conditioning
on any collection of the other reliable tests. -/
theorem conditional_le (h : LocalAvoidance F N p) (h0 : F ∅ = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) {L : Finset ι}
    (hl : ∀ i ∈ L, 4 * (D : ℝ) * (1 - p i) ≤ 1)
    (S : Finset ι) (hs : S ⊆ L) (i : ι) (hi : i ∈ L) :
    F S - F (insert i S) ≤ 2 * (1 - p i) * F S := by
  apply (h.conditional hd hn hl S hs i hi).2
  have he := h.remote i ∅ (by simp)
  rw [h0, mul_one] at he
  rw [← he, ← h0]
  exact h.antitone (empty_subset _)

private theorem half_pow {x y : ℝ} {m : ℕ} (hm : 0 < m) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : y ≤ (m : ℝ) * (y - x)) : 2 * x ^ m ≤ y ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hxy : x ≤ y := sub_nonneg.1 (nonneg_of_mul_nonneg_right (hy.trans h) hm')
  have ha : (1 + (m : ℝ)⁻¹) * x ≤ y := by
    rw [add_mul, one_mul, ← le_sub_iff_add_le', inv_mul_le_iff₀ hm']
    linarith
  have hb : (2 : ℝ) ≤ (1 + (m : ℝ)⁻¹) ^ m := by
    have h0 := one_add_mul_le_pow (a := (m : ℝ)⁻¹) (by linarith [inv_pos.2 hm']) m
    rwa [mul_inv_cancel₀ hm'.ne', one_add_one_eq_two] at h0
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hx _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ha _

/-- **Packing the less reliable tests.** If every test in `H` has failure
probability at least `1/(4D)`, their joint success mass is suppressed by at
least a factor `2^(|H|/(4D²))`. Repeatedly keep one test and delete its closed
neighborhood. The statement uses powers so it also applies to zero mass. -/
theorem pow_le (h : LocalAvoidance F N p)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i)
    (H : Finset ι) (hh : ∀ i ∈ H, 1 ≤ 4 * (D : ℝ) * (1 - p i)) :
    2 ^ H.card * F H ^ (4 * D * D) ≤ F ∅ ^ (4 * D * D) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with rfl | ⟨i, hiH⟩
    · simp
    let T := H \ N i
    have hT : T ⊂ H :=
      ⟨sdiff_subset, fun h' => (mem_sdiff.1 (h' hiH)).2 (hi i)⟩
    have ht : H.card ≤ T.card + D := by
      have he : T.card + (H ∩ N i).card = H.card := card_sdiff_add_card_inter H (N i)
      exact he.symm.le.trans (Nat.add_le_add_left
        ((card_le_card inter_subset_right).trans (hn i)) _)
    have hs := h.antitone (insert_subset hiH hT.1)
    have hc : 2 * F H ^ (4 * D) ≤ F T ^ (4 * D) := by
      apply half_pow (by omega) (h.nonneg H) (h.nonneg T)
      rw [h.remote i T sdiff_disjoint] at hs
      push_cast
      have hp := mul_le_mul_of_nonneg_right (hh i hiH) (h.nonneg T)
      have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
      linarith
    calc
      _ ≤ 2 ^ (T.card + D) * F H ^ (4 * D * D) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht)
          (pow_nonneg (h.nonneg H) _)
      _ = 2 ^ T.card * (2 * F H ^ (4 * D)) ^ D := by
        rw [pow_add, pow_mul, mul_pow, mul_assoc]
      _ ≤ 2 ^ T.card * (F T ^ (4 * D)) ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg (by norm_num) (pow_nonneg (h.nonneg H) _)) hc _) (by positivity)
      _ ≤ _ := by
        rw [← pow_mul]
        exact ih T hT fun j hj => hh j (hT.1 hj)

end LocalAvoidance
end Finset
