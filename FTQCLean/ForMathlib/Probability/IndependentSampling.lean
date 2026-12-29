/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sampling compatible subsets that hit every large set

Sample a pairwise compatible set with probability proportional to
`q ^ card` (the hard-core distribution), taking `q = 1/D` for a bound
`D` on the number of conflicts. Adding a site to the available sites
increases the partition function by a factor at least `1 + 1/(3D)`.
In particular, every set of `3Dr` or more sites is missed with probability
at most `2^(-r)`. One distribution works for all such sets at once.
-/

namespace Finset

variable {ι : Type*} [DecidableEq ι] {D : ℕ}

private theorem prod_step {f : Finset ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S i, i ∉ S → f (insert i S) ≤ c * f S)
    (S T : Finset ι) (ht : T ⊆ S) : f S ≤ c ^ (S.card - T.card) * f T := by
  have aux (B : Finset ι) (hb : Disjoint B T) : f (B ∪ T) ≤ c ^ B.card * f T := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert i B hi ih =>
      have hbt := (disjoint_insert_left.1 hb).2
      have hit := (disjoint_insert_left.1 hb).1
      rw [insert_union, card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact (h _ i (by simp [hi, hit])).trans (mul_le_mul_of_nonneg_left (ih hbt) hc)
  simpa only [sdiff_union_of_subset ht, card_sdiff_of_subset ht] using
    aux (S \ T) sdiff_disjoint

private theorem activity_pow_le (hd : 0 < D) :
    (1 + (D : ℝ)⁻¹) ^ D ≤ 3 := by
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hc : 1 + (D : ℝ)⁻¹ ≤ Real.exp (D : ℝ)⁻¹ := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) hc D).trans ?_
  rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hd'.ne']
  exact Real.exp_one_lt_three.le

omit [DecidableEq ι] in
/-- A distribution on pairwise compatible subsets with a uniform bound
on the probability of missing any prescribed collection of sites. The
relation need not be reflexive. Only distinct sites are tested. -/
theorem exists_compatible_sampling (A : Finset ι) (R : ι → ι → Prop)
    (N : ι → Finset ι) (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D)
    (hs : ∀ i j, j ∉ N i → R i j ∧ R j i) :
    ∃ w : Finset ι → ℝ, (∀ I, 0 ≤ w I) ∧ (∀ I, w I ≠ 0 → (I : Set ι).Pairwise R) ∧
      (∑ I ∈ A.powerset, w I) = 1 ∧ ∀ T ⊆ A, ∀ r : ℕ, 3 * D * r ≤ A.card - T.card →
        2 ^ r * (∑ I ∈ T.powerset, w I) ≤ 1 := by
  classical
  let q := (D : ℝ)⁻¹
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hq : 0 < q := inv_pos.2 hd'
  let u (I : Finset ι) := if (I : Set ι).Pairwise R then q ^ I.card else 0
  let Z (S : Finset ι) := ∑ I ∈ S.powerset, u I
  have hu (I : Finset ι) : 0 ≤ u I := by unfold u; split <;> positivity
  have hz (S : Finset ι) : 0 < Z S := by
    refine sum_pos' (fun I _ => hu I) ⟨∅, mem_powerset.2 (empty_subset _), ?_⟩
    simp [u]
  have upper (S : Finset ι) (i : ι) (hi : i ∉ S) : Z (insert i S) ≤ (1 + q) * Z S := by
    unfold Z
    rw [sum_powerset_insert hi, add_mul, one_mul, Finset.mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun I hI => ?_)
    have hi' := notMem_of_mem_powerset_of_notMem hI hi
    unfold u
    rw [card_insert_of_notMem hi', pow_succ', coe_insert, Set.pairwise_insert]
    split_ifs with h h' <;> first | positivity | rfl | exact (h' h.1).elim
  let c := 1 + (3 * (D : ℝ))⁻¹
  have hc : 1 ≤ c := by unfold c; exact le_add_of_nonneg_right (by positivity)
  have lower (S : Finset ι) (i : ι) (hi : i ∉ S) : c * Z S ≤ Z (insert i S) := by
    let T := S \ N i
    have ht : T ⊆ S := sdiff_subset
    have ht' : S.card - T.card ≤ D := by
      have he : T.card + (S ∩ N i).card = S.card := card_sdiff_add_card_inter S (N i)
      have hb : (S ∩ N i).card ≤ D := (card_le_card inter_subset_right).trans (hn i)
      omega
    have h3 : Z S ≤ 3 * Z T := by
      refine (prod_step (by positivity) upper S T ht).trans ?_
      have he : 1 ≤ 1 + q := le_add_of_nonneg_right hq.le
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ he ht').trans (activity_pow_le hd)) (hz T).le
    have hle : (3 * (D : ℝ))⁻¹ * Z S ≤ q * Z T := by
      refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (3 * (D : ℝ))⁻¹)).trans ?_
      rw [← mul_assoc, mul_inv, mul_right_comm (3 : ℝ)⁻¹ (D : ℝ)⁻¹,
        inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_mul]
    have he (I : Finset ι) (hI : I ∈ T.powerset) : q * u I = u (insert i I) := by
      have his := (mem_powerset.1 hI).trans ht
      have hv : ∀ j ∈ (I : Set ι), i ≠ j → R i j ∧ R j i :=
        fun j hj _ => hs i j (mem_sdiff.1 (mem_powerset.1 hI hj)).2
      unfold u
      rw [coe_insert, Set.pairwise_insert, and_iff_left hv,
        card_insert_of_notMem (notMem_mono his hi), pow_succ']
      split <;> simp
    unfold c Z
    rw [sum_powerset_insert hi, add_mul, one_mul]
    refine add_le_add le_rfl (hle.trans ?_)
    unfold Z
    rw [Finset.mul_sum, sum_congr rfl he]
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.2 ht) fun _ _ _ => hu _
  refine ⟨fun I => u I / Z A, fun I => div_nonneg (hu I) (hz A).le, ?_, ?_, ?_⟩
  · intro I hI
    by_contra he
    simp [u, he] at hI
  · rw [← Finset.sum_div]
    exact div_self (hz A).ne'
  · intro T ht r hr
    have h2 : 2 ≤ c ^ (3 * D) := by
      have hb := one_add_mul_le_pow (a := (3 * (D : ℝ))⁻¹) (by
        linarith [inv_pos.2 (by positivity : 0 < 3 * (D : ℝ))]) (3 * D)
      push_cast at hb
      rwa [mul_inv_cancel₀ (by positivity : 3 * (D : ℝ) ≠ 0), one_add_one_eq_two] at hb
    have hpow : 2 ^ r ≤ c ^ (A.card - T.card) := (pow_le_pow_left₀ (by norm_num) h2 r).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hc hr)
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ (hz A), one_mul]
    refine (mul_le_mul_of_nonneg_right hpow (hz T).le).trans ?_
    have hl (S : Finset ι) (i : ι) (hi : i ∉ S) : -Z (insert i S) ≤ c * -Z S := by
      rw [mul_neg]
      exact neg_le_neg (lower S i hi)
    simpa only [mul_neg, neg_le_neg_iff] using
      prod_step (f := fun S => -Z S) (by linarith) hl A T ht

end Finset
