/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.IndependentAmbiguity
import FTQCLean.FT.Noise.Models.FaultWeightMarginal
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact overlap for independent binary ambiguities

A refinement of `IndependentAmbiguity.bound` for pairs given by an
involution. In each block the common mass of two opposite alternatives
can be removed from an upper bound on the expected signed score. This
keeps the exact masses of all pairs, including unequal probabilities.
The remaining masses multiply across independent blocks.

For independent bits the involution is set complementation. The overlap
then includes at least the probability of a majority and accounts for
both strict majorities and ties.
-/

open Finset

namespace IndependentAmbiguity

variable {I X : Type*} [DecidableEq I] [Fintype I] [Fintype X]

/-- Common mass under a permutation of the outcomes. -/
def overlap (w : X → ℝ) (g : X → X) : ℝ :=
  ∑ a, min (w a) (w (g a))

theorem overlap_le_one {w : X → ℝ} (h : ∑ a, w a = 1) (g : X → X) :
    overlap w g ≤ 1 :=
  (sum_le_sum fun a _ => min_le_left (w a) (w (g a))).trans_eq h

omit [Fintype X] in
private theorem strip_pair (w v : I → X → ℝ) (i : I) {g : X → X}
    (same : ∀ j, j ≠ i → v j = w j)
    (drop : ∀ a, v i a = w i a - min (w i a) (w i (g a))) (x : I → X) :
    productWeight w x - productWeight v x =
      min (w i (x i)) (w i (g (x i))) * ∏ j ∈ univ.erase i, w j (x j) := by
  have eq : ∏ j ∈ univ.erase i, v j (x j) = ∏ j ∈ univ.erase i, w j (x j) :=
    prod_congr rfl fun j hj => congrFun (same j (mem_erase.mp hj).1) _
  unfold productWeight
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => v j (x j)) (mem_univ i),
    eq, ← sub_mul, drop, sub_sub_cancel]

private theorem strip (w v : I → X → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (i : I) {g : X → X} (hg : Function.Involutive g)
    (same : ∀ j, j ≠ i → v j = w j)
    (drop : ∀ a, v i a = w i a - min (w i a) (w i (g a)))
    {f : (I → X) → ℝ} (opp : ∀ x, f x + f (Function.update x i (g (x i))) ≤ 0) :
    ∑ x, productWeight w x * f x ≤ ∑ x, productWeight v x * f x := by
  let flip (x : I → X) := Function.update x i (g (x i))
  have inv : Function.Involutive flip := fun x => by simp [flip, hg _]
  let d (x : I → X) := productWeight w x - productWeight v x
  have pos (x) : 0 ≤ d x := by
    rw [show d x = _ from strip_pair w v i same drop x]
    exact mul_nonneg (le_min (hw _ _) (hw _ _)) (prod_nonneg fun _ _ => hw _ _)
  have symm (x) : d (flip x) = d x := by
    unfold d
    rw [strip_pair w v i same drop, strip_pair w v i same drop]
    have eq : flip x i = g (x i) := Function.update_self _ _ _
    rw [eq, hg _, min_comm]
    congr 1
    exact prod_congr rfl fun j hj => by rw [show flip x j = x j from
      Function.update_of_ne (mem_erase.mp hj).1 _ _]
  have h : ∑ x, (d x * f x + d (flip x) * f (flip x)) ≤ 0 :=
    sum_nonpos fun x _ => by
      rw [symm, ← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (pos x) (opp x)
  have eq : ∑ x, d (flip x) * f (flip x) = ∑ x, d x * f x :=
    Equiv.sum_comp (Function.Involutive.toPerm _ inv) (fun x => d x * f x)
  rw [sum_add_distrib, eq] at h
  simp only [d, sub_mul, sum_sub_distrib] at h
  linarith

/-- **Paired product bound.** The observation and decision may depend on
all the blocks jointly. Any pair of inputs differing by the involution
in one block has total score at most zero. -/
theorem overlap_bound {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ a, w a = 1)
    {g : X → X} (hg : Function.Involutive g)
    {f : (I → X) → ℝ} (upper : ∀ x, f x ≤ 1)
    (opp : ∀ i x, f x + f (Function.update x i (g (x i))) ≤ 0) :
    ∑ x, productWeight (fun _ => w) x * f x ≤ (1 - overlap w g) ^ Fintype.card I := by
  let v (a : X) := w a - min (w a) (w (g a))
  have hv (x) : 0 ≤ v x := sub_nonneg.mpr (min_le_left _ _)
  let rates (s : Finset I) (i : I) := if i ∈ s then w else v
  have all (s : Finset I) :
      ∑ x, productWeight (rates s) x * f x ≤ ∑ x : I → X, productWeight (fun _ => v) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [rates, notMem_empty, ite_false]
      exact sum_le_sum fun x _ => mul_le_of_le_one_right (productWeight_nonneg (fun _
          => hv) x) (upper x)
    | @insert i s hi ih =>
      refine (strip (rates (insert i s)) (rates s) ?_ i hg ?_ ?_ (opp i)).trans ih
      · intro j a
        unfold rates
        split
        · exact hw a
        · exact hv a
      · intro j hj
        simp [rates, hj]
      · intro a
        simp [rates, hi, v]
  have h := all univ
  simp only [rates, mem_univ, ite_true] at h
  refine h.trans_eq ?_
  have hs : ∑ a, v a = 1 - overlap w g := by simp [v, overlap, hw1]
  simp only [productWeight, ← Fintype.prod_sum, hs, prod_const, card_univ]

/-- Exact overlap with the bitwise complement in a length-`n`
repetition block at flip probability `q`. -/
noncomputable def repetition (n : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
    min (q ^ j * (1 - q) ^ (n - j)) (q ^ (n - j) * (1 - q) ^ j)

theorem overlap_faultWeight (I : Type*) [Fintype I] [DecidableEq I] (q : ℝ) :
    overlap (faultWeight (fun _ : I => q)) compl = repetition (Fintype.card I) q := by
  let n := Fintype.card I
  let f (j : ℕ) := min (q ^ j * (1 - q) ^ (n - j)) (q ^ (n - j) * (1 - q) ^ j)
  calc
    _ = ∑ S ∈ (univ : Finset I).powerset, f S.card := by
      rw [powerset_univ]
      refine sum_congr rfl fun S _ => ?_
      simp only [faultWeight_eq_pow, card_compl, Nat.sub_sub_self (card_le_univ S), f, n]
    _ = _ := by
      rw [sum_powerset_apply_card, card_univ]
      simp only [repetition, f, n, nsmul_eq_mul]

variable {n : ℕ} {q : ℝ}

theorem repetition_le_one (n : ℕ) (q : ℝ) : repetition n q ≤ 1 := by
  have h := overlap_le_one (sum_faultWeight (fun _ : Fin n => q)) compl
  rwa [overlap_faultWeight, Fintype.card_fin] at h

theorem repetition_nonneg (n : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ repetition n q := by
  have := sub_nonneg.mpr hq'
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (le_min (by positivity) (by positivity))

private theorem majority {S : Finset I} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (h : (Fintype.card I + 1) / 2 ≤ S.card) :
    faultWeight (fun _ => q) S ≤ faultWeight (fun _ => q) Sᶜ := by
  let a := Fintype.card I - S.card
  have h₁ : a ≤ S.card := by unfold a; omega
  have h₂ : 0 ≤ 1 - q := by linarith
  rw [faultWeight_eq_pow, faultWeight_eq_pow, card_compl, Nat.sub_sub_self (card_le_univ S)]
  change q ^ S.card * (1 - q) ^ a ≤ q ^ a * (1 - q) ^ S.card
  rw [← Nat.add_sub_of_le h₁, pow_add, pow_add]
  calc
    _ ≤ q ^ a * (1 - q) ^ (S.card - a) * (1 - q) ^ a := by gcongr; linarith
    _ = _ := by ring

/-- A convenient power lower bound on the overlap. Every superset
of one prescribed majority has mass no larger than its complement. -/
theorem pow_le_repetition (n : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    q ^ ((n + 1) / 2) ≤ repetition n q := by
  have h : (n + 1) / 2 ≤ (univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨S, _, hc⟩ := exists_subset_card_eq h
  have hw := faultWeight_nonneg (p := fun _ : Fin n => q) (fun _ => hq)
    (fun _ => by linarith)
  have he := sum_faultWeight_superset (fun _ => q) S
  rw [prod_const, hc] at he
  have hb := overlap_faultWeight (Fin n) q
  rw [Fintype.card_fin] at hb
  rw [← he, ← hb]
  refine le_trans (sum_le_sum (g := fun R : Finset (Fin n) =>
    min (faultWeight (fun _ => q) R) (faultWeight (fun _ => q) Rᶜ)) ?_) ?_
  · intro R hR
    exact le_min le_rfl (majority hq hq' (by
      rw [Fintype.card_fin, ← hc]
      exact card_le_card (mem_filter.mp hR).2))
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun R _ _ => le_min (hw R) (hw Rᶜ))

end IndependentAmbiguity
