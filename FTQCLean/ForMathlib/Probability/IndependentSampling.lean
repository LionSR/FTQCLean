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
increases the partition function by a factor between `1 + 1/(3D)`
and `1 + 1/D`.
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

theorem _root_.Real.one_add_inv_natCast_pow_le_three (hd : 0 < D) :
    (1 + (D : ℝ)⁻¹) ^ D ≤ 3 := by
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hc : 1 + (D : ℝ)⁻¹ ≤ Real.exp (D : ℝ)⁻¹ := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) hc D).trans ?_
  rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hd'.ne']
  exact Real.exp_one_lt_three.le

/-- The hard-core law gives one distribution that both avoids large sets
rarely and includes each fixed compatible set with substantial probability. -/
structure CompatibleSampling (A : Finset ι) (R : ι → ι → Prop) (D : ℕ)
    (w : Finset ι → ℝ) : Prop where
  nonneg : ∀ I, 0 ≤ w I
  pairwise : ∀ I, w I ≠ 0 → (I : Set ι).Pairwise R
  total : ∑ I ∈ A.powerset, w I = 1
  avoid : ∀ T ⊆ A, (1 + (3 * (D : ℝ))⁻¹) ^ (A.card - T.card) *
    (∑ I ∈ T.powerset, w I) ≤ 1
  avoid_lower : ∀ T ⊆ A, 1 ≤ (1 + (D : ℝ)⁻¹) ^ (A.card - T.card) *
    (∑ I ∈ T.powerset, w I)
  hit : ∀ T ⊆ A, (T : Set ι).Pairwise R →
    1 ≤ (3 * (D : ℝ)) ^ T.card * (∑ I ∈ A.powerset with T ⊆ I, w I)

theorem two_le_sampling_pow (hd : 0 < D) :
    2 ≤ (1 + (3 * (D : ℝ))⁻¹) ^ (3 * D) := by
  have hb := one_add_mul_le_pow (a := (3 * (D : ℝ))⁻¹) (by
    linarith [inv_pos.2 (by positivity : 0 < 3 * (D : ℝ))]) (3 * D)
  push_cast at hb
  rwa [mul_inv_cancel₀ (by positivity : 3 * (D : ℝ) ≠ 0), one_add_one_eq_two] at hb

theorem CompatibleSampling.miss {A : Finset ι} {R : ι → ι → Prop} {w : Finset ι → ℝ}
    (h : CompatibleSampling A R D w) (hd : 0 < D) (T : Finset ι) (ht : T ⊆ A)
    (r : ℕ) (hr : 3 * D * r ≤ A.card - T.card) :
    2 ^ r * (∑ I ∈ T.powerset, w I) ≤ 1 := by
  refine le_trans ?_ (h.avoid T ht)
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun I _ => h.nonneg I)
  refine (pow_le_pow_left₀ (by norm_num) (two_le_sampling_pow hd) r).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hr

/-- A distribution on pairwise compatible subsets with a uniform bound
on the probabilities of including and missing prescribed sites. The
relation need not be reflexive. Only distinct sites are tested. -/
theorem exists_compatible_sampling (A : Finset ι) (R : ι → ι → Prop)
    (N : ι → Finset ι) (hd : 0 < D) (hi : ∀ i, i ∈ N i) (hn : ∀ i, (N i).card ≤ D)
    (hs : ∀ i j, j ∉ N i → R i j ∧ R j i) :
    ∃ w : Finset ι → ℝ, CompatibleSampling A R D w := by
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
        ((pow_le_pow_right₀ he ht').trans (Real.one_add_inv_natCast_pow_le_three hd)) (hz T).le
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
  refine ⟨fun I => u I / Z A, fun I => div_nonneg (hu I) (hz A).le, ?_, ?_, ?_, ?_, ?_⟩
  · intro I hI
    by_contra he
    simp [u, he] at hI
  · rw [← Finset.sum_div]
    exact div_self (hz A).ne'
  · intro T ht
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ (hz A), one_mul]
    have hl (S : Finset ι) (i : ι) (hi : i ∉ S) : -Z (insert i S) ≤ c * -Z S := by
      rw [mul_neg]
      exact neg_le_neg (lower S i hi)
    simpa only [mul_neg, neg_le_neg_iff] using
      prod_step (f := fun S => -Z S) (by linarith) hl A T ht
  · intro T ht
    rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ (hz A), one_mul]
    exact prod_step (by positivity) upper A T ht
  · intro T ht hp
    let S := A \ T.biUnion N
    have hsa : S ⊆ A := sdiff_subset
    have hcard : A.card - S.card ≤ D * T.card := by
      have hst : S.card + (A ∩ T.biUnion N).card = A.card := card_sdiff_add_card_inter _ _
      have hN : (T.biUnion N).card ≤ D * T.card := by
        refine card_biUnion_le.trans ((sum_le_sum fun i _ => hn i).trans ?_)
        rw [sum_const, smul_eq_mul, mul_comm]
      have h' : (A ∩ T.biUnion N).card ≤ D * T.card :=
        (card_le_card inter_subset_right).trans hN
      omega
    have h3 : Z A ≤ 3 ^ T.card * Z S := by
      refine (prod_step (by positivity) upper A S hsa).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (hz _).le
      refine (pow_le_pow_right₀ (le_add_of_nonneg_right hq.le) hcard).trans ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.one_add_inv_natCast_pow_le_three hd) _
    have hj (I : Finset ι) (hI : I ∈ S.powerset) : Disjoint T I :=
      disjoint_left.2 fun i ht' hi' => (mem_sdiff.1 (mem_powerset.1 hI hi')).2
        (mem_biUnion.2 ⟨i, ht', hi i⟩)
    have hsub : q ^ T.card * Z S ≤ ∑ I ∈ A.powerset with T ⊆ I, u I := by
      unfold Z
      rw [Finset.mul_sum]
      refine sum_le_sum_of_injOn (fun I => T ∪ I) ?_ ?_ ?_ (fun I _ _ => hu I)
      · intro I hI J hJ hIJ
        exact (union_sdiff_cancel_left (hj I hI)).symm.trans
          ((congrArg (· \ T) hIJ).trans (union_sdiff_cancel_left (hj J hJ)))
      · intro J hJ
        obtain ⟨I, hI, rfl⟩ := mem_image.1 hJ
        exact mem_filter.2 ⟨mem_powerset.2 (union_subset ht ((mem_powerset.1 hI).trans hsa)),
          subset_union_left⟩
      · intro I hI
        have hc : ∀ i ∈ (T : Set ι), ∀ j ∈ (I : Set ι), i ≠ j → R i j ∧ R j i :=
          fun i hti j hij _ => hs i j fun he =>
            (mem_sdiff.1 (mem_powerset.1 hI hij)).2 (mem_biUnion.2 ⟨i, hti, he⟩)
        unfold u
        rw [coe_union, Set.pairwise_union, and_iff_left hc, and_iff_right hp,
          card_union_of_disjoint (hj _ hI), pow_add]
        split <;> simp
    rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ (hz A), one_mul]
    refine h3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hsub (by positivity)))
    rw [← mul_assoc, ← mul_pow, mul_assoc, show (D : ℝ) * q = 1 from mul_inv_cancel₀ hd'.ne',
      mul_one]

end Finset
