/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting random labels that straddle prescribed cuts on a cycle

An edge from `i` to `σ i` is active if its two endpoint labels lie on
different sides of a specified cut. A set of pinned labels can affect two
edges per pin. From the remaining requested edges, at least one in three
can be tested on independent pairs, with success probability at most a
half per test. This pays for the constant per active site in the toric
readout converse.
-/

open Finset

namespace PermutationCuts

variable {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem packing (σ : Equiv.Perm I) (hne : ∀ i, σ i ≠ i) (D S : Finset I) :
    ∃ R ⊆ S, Disjoint R (R.image σ) ∧ Disjoint D (R ∪ R.image σ) ∧
      S.card ≤ 2 * D.card + 3 * R.card := by
  let P : Finset (Finset I) := S.powerset.filter fun R =>
    Disjoint R (R.image σ) ∧ Disjoint D (R ∪ R.image σ)
  obtain ⟨R, hR, hmax⟩ := exists_max_image P card ⟨∅, by simp [P]⟩
  obtain ⟨sub, sep, avoid⟩ := mem_filter.mp hR
  refine ⟨R, mem_powerset.mp sub, sep, avoid, ?_⟩
  let U := R ∪ R.image σ
  have cover : S ⊆ (D ∪ D.image σ.symm) ∪ (U ∪ R.image σ.symm) := by
    intro i hi
    by_contra hn
    have notD : i ∉ D := fun e => hn (mem_union_left _ (mem_union_left _ e))
    have notD' : σ i ∉ D := fun e => hn (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨σ i,e,σ.symm_apply_apply i⟩)))
    have notU : i ∉ U := fun e => hn (mem_union_right _ (mem_union_left _ e))
    have notR : i ∉ R := fun e => notU (mem_union_left _ e)
    have notR' : σ i ∉ R := fun e => hn (mem_union_right _
      (mem_union_right _ (mem_image.mpr ⟨σ i,e,σ.symm_apply_apply i⟩)))
    have add : insert i R ∈ P := by
      rw [mem_filter, mem_powerset, image_insert]
      refine ⟨insert_subset hi (mem_powerset.mp sub), ?_, ?_⟩
      · rw [disjoint_insert_left, disjoint_insert_right]
        exact ⟨fun h => (mem_insert.mp h).elim (Ne.symm (hne i))
          (fun e => notU (mem_union_right _ e)), notR', sep⟩
      · rw [insert_union, union_insert, disjoint_insert_right, disjoint_insert_right]
        exact ⟨notD, notD', avoid⟩
    have hm := hmax _ add
    rw [card_insert_of_notMem notR] at hm
    omega
  have hU : U.card ≤ R.card + R.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      ((card_union_le _ _).trans (Nat.add_le_add hU card_image_le))))
  omega

/-- The ordered pairs that straddle a two-colouring. -/
def pairs (g : J → Bool) : Finset (J × J) := univ.filter fun x => g x.1 ≠ g x.2

theorem pairs_le (g : J → Bool) : (pairs g).card * 2 ≤ Fintype.card J ^ 2 := by
  classical
  let A := univ.filter fun j => g j = true
  let B := univ.filter fun j => ¬g j = true
  have h : pairs g ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
    rintro ⟨u,v⟩ h
    have hn : g u ≠ g v := (mem_filter.mp h).2
    cases hu : g u <;> cases hv : g v <;> simp_all [A, B]
  have c := (card_le_card h).trans (card_union_le _ _)
  rw [card_product, card_product] at c
  have ab : A.card + B.card = Fintype.card J :=
    (card_filter_add_card_filter_not (fun j => g j = true)).trans card_univ
  rw [← ab]
  have sq : 2 * A.card * B.card ≤ A.card ^ 2 + B.card ^ 2 := by
    zify
    nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
  nlinarith

variable [DecidableEq J]

/-- Pins and cut constraints on labels. -/
def draws (σ : Equiv.Perm I) (g : I → J → Bool) (D S : Finset I) (u : I → J) :
    Finset (I → J) :=
  univ.filter fun x => (∀ i ∈ D, x i = u i) ∧ ∀ i ∈ S, g i (x i) ≠ g i (x (σ i))

private theorem count_packing (σ : Equiv.Perm I) (g : I → J → Bool)
    (D S : Finset I) (u : I → J) {R : Finset I} (sub : R ⊆ S)
    (sep : Disjoint R (R.image σ)) (avoid : Disjoint D (R ∪ R.image σ)) :
    (draws σ g D S u).card * Fintype.card J ^ D.card * 2 ^ R.card ≤ Fintype.card (I → J) := by
  let U := (D ∪ (R ∪ R.image σ))ᶜ
  let A := Fintype.piFinset (fun i : R => pairs (g i.val))
  let f (x : I → J) : (U → J) × (R → J × J) :=
    (fun i => x i.val, fun i => (x i.val, x (σ i.val)))
  have c : (draws σ g D S u).card ≤ ((univ : Finset (U → J)) ×ˢ A).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      refine mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun i =>
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact (mem_filter.mp hx).2.2 i.val (sub i.property)
    intro x hx y hy he
    funext i
    by_cases hi : i ∈ D ∪ (R ∪ R.image σ)
    · rcases mem_union.mp hi with hi | hi
      · exact ((mem_filter.mp hx).2.1 i hi).trans ((mem_filter.mp hy).2.1 i hi).symm
      rcases mem_union.mp hi with hi | hi
      · exact congrArg (fun a => (a.2 ⟨i,hi⟩).1) he
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact congrArg (fun a => (a.2 ⟨k,hk⟩).2) he
    exact congrArg (fun a => a.1 ⟨i,mem_compl.mpr hi⟩) he
  have ca : A.card * 2 ^ R.card ≤ (Fintype.card J ^ 2) ^ R.card := by
    simpa only [A, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe,
      prod_mul_distrib] using (prod_le_prod (s := univ) fun i : R => fun _ => pairs_le (g i))
  have cU : U.card + D.card + 2 * R.card = Fintype.card I := by
    have eq := card_add_card_compl (D ∪ (R ∪ R.image σ))
    rw [card_union_of_disjoint avoid, card_union_of_disjoint sep,
      card_image_of_injective _ σ.injective] at eq
    unfold U
    omega
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_coe] at c
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c)) ?_
  rw [Fintype.card_fun, ← cU, pow_add, pow_add, pow_mul]
  calc
    _ = (Fintype.card J ^ U.card * Fintype.card J ^ D.card) * (A.card * 2 ^ R.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ca

/-- **Counting bound with pins.** Compared with unconstrained independent
labels, each requested active edge pays a factor of `5/4`. Only a pinned
coordinate costs anything, at most `25 / (16 |J|)` after this payment. -/
theorem draws_le (σ : Equiv.Perm I) (hne : ∀ i, σ i ≠ i)
    (g : I → J → Bool) (D S : Finset I) (u : I → J) :
    ((draws σ g D S u).card : ℝ) * (Fintype.card J : ℝ) ^ D.card * (5 / 4 : ℝ) ^ S.card ≤
      Fintype.card (I → J) * (25 / 16 : ℝ) ^ D.card := by
  obtain ⟨R,sub,sep,avoid,hR⟩ := packing σ hne D S
  have c : ((draws σ g D S u).card : ℝ) * (Fintype.card J : ℝ) ^ D.card * 2 ^ R.card ≤
      Fintype.card (I → J) := by exact_mod_cast count_packing σ g D S u sub sep avoid
  have b : (5 / 4 : ℝ) ^ S.card ≤ 2 ^ R.card * (25 / 16 : ℝ) ^ D.card := by
    refine (pow_le_pow_right₀ (by norm_num : 1 ≤ (5 / 4 : ℝ)) hR).trans ?_
    rw [pow_add, pow_mul, pow_mul, mul_comm]
    rw [show (5 / 4 : ℝ) ^ 2 = 25 / 16 by norm_num]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (5 / 4) ^ 3)
      (by norm_num) R.card) (by positivity)
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤
    ((draws σ g D S u).card : ℝ) * (Fintype.card J : ℝ) ^ D.card)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right c (by positivity)

end PermutationCuts
