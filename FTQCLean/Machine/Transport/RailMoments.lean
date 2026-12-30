/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import Mathlib.Data.Nat.BitIndices
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import FTQCLean.Machine.Transport.RailCollective

/-!
# Balanced moving rows from mixed differences

Given k positive offsets, assign the parity sign to each of their
subset sums. All moments of degree below k vanish. We choose offsets
so that, besides this cancellation, every arm can own several
disjoint sets of partners in one rigid row. The empty subset is
the common primary of all these sets.
-/

open Finset Matrix ConstantOverheadCSS PermutationCat Polynomial

namespace AtomArray.Transport.Rail

noncomputable section

namespace Moment

variable {J : Type} {k : ℕ}

def difference (a : J → ℝ) (s : Finset J) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * f (x + ∑ i ∈ T, a i)

theorem difference_step [DecidableEq J] (a : J → ℝ) (s : Finset J) {i : J} (hi : i ∉ s)
    (f : ℝ → ℝ) (x : ℝ) :
    difference a (insert i s) f x = difference a s f x - difference a s f (x + a i) := by
  rw [difference, sum_powerset_insert hi, difference, difference, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have hit : i ∉ t := notMem_mono (mem_powerset.mp ht) hi
  rw [card_insert_of_notMem hit, sum_insert hit, pow_succ, add_assoc]
  ring

theorem derivative (a : J → ℝ) (s : Finset J) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (difference a s f) (difference a s (deriv f) x) x := by
  exact HasDerivAt.fun_sum fun _ _ =>
    ((hf _).hasDerivAt.comp_add_const x _).const_mul _

/-- The remainder is controlled by the highest derivative and
the volume of the difference box, with no factor counting subsets. -/
theorem remainder (a : J → ℝ) (s : Finset J) {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ s.card f) (hm : ∀ x, ‖iteratedDeriv s.card f x‖ ≤ M) (x : ℝ) :
    ‖difference a s f x‖ ≤ M * ∏ i ∈ s, ‖a i‖ := by
  classical
  induction s using Finset.induction_on generalizing f x with
  | empty => simpa [difference] using hm x
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hf
    simp only [card_insert_of_notMem hi, iteratedDeriv_succ'] at hm
    have hg := ih hf.2.2 hm
    have ht := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (derivative a s hf.1 u).hasDerivWithinAt) (fun u _ => hg u)
      (Set.mem_univ x) (Set.mem_univ (x + a i))
    rw [difference_step _ _ hi, norm_sub_rev, prod_insert hi, mul_left_comm M, mul_comm ‖a i‖]
    rwa [add_sub_cancel_left] at ht

/-- A translated polynomial of degree less than the number of
increments has zero mixed finite difference. -/
theorem cancel (a : J → ℝ) (s : Finset J) (p : ℝ[X]) (hp : p.degree < s.card)
    (x : ℝ) :
    ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * p.eval (x + ∑ i ∈ T, a i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    by_cases h : p = 0
    · simp [h]
    rw [card_empty, degree_eq_natDegree h] at hp
    exact ((Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp hp)).elim
  | @insert i s hi ih =>
    by_cases h : p = 0
    · simp [h]
    rw [card_insert_of_notMem hi, degree_eq_natDegree h] at hp
    have hn := Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp)
    let r := X + C (a i)
    have hr : r.degree = 1 := degree_X_add_C _
    have hd : p.degree = (p.comp r).degree := by
      rw [degree_comp (hr.symm ▸ zero_lt_one), hr, mul_one]
    have hc : p.leadingCoeff = (p.comp r).leadingCoeff := by
      rw [leadingCoeff_comp (show r.natDegree ≠ 0 by simp [r]), (monic_X_add_C (a i)).leadingCoeff,
        one_pow, mul_one]
    have hm : (p - p.comp r).degree < s.card := by
      refine (degree_sub_lt_left hd h hc).trans_le ?_
      rw [degree_eq_natDegree h]
      exact WithBot.coe_le_coe.mpr hn
    rw [sum_powerset_insert hi, ← sum_add_distrib, ← ih _ hm]
    refine sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := notMem_mono (mem_powerset.mp ht) hi
    rw [card_insert_of_notMem hit, sum_insert hit, pow_succ, eval_sub, eval_comp]
    simp only [r, eval_add, eval_X, eval_C]
    rw [add_comm (a i), ← add_assoc]
    ring

/-- Nonempty subsets index the auxiliary atoms. -/
abbrev Branch (k : ℕ) := {t : Finset (Fin k) // t.Nonempty}

theorem branches (k : ℕ) : Fintype.card (Branch k) + 1 = 2 ^ k := by
  have hs : (univ.filter fun t : Finset (Fin k) => t.Nonempty) = univ.erase ∅ := by
    ext
    simp
  unfold Branch
  rw [Fintype.card_subtype, hs, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_finset, Fintype.card_fin]
  exact Nat.sub_add_cancel (show 0 < 2 ^ k by positivity)


/-- Read each nonempty subset as a distinct integer from 1 through
the number of secondary atoms per use. -/
def number (b : Branch k) := ∑ j ∈ b.val, (2 : ℕ) ^ j.val

theorem number_bounds (b : Branch k) : 0 < number b ∧ number b ≤ 2 ^ k - 1 := by
  refine ⟨sum_pos (fun _ _ => by positivity) b.property, ?_⟩
  have h₀ := geom_sum_mul_of_one_le (show (1 : ℕ) ≤ 2 by decide) k
  rw [show (2 : ℕ) - 1 = 1 by decide, mul_one, Finset.sum_range] at h₀
  rw [← h₀]
  exact sum_le_sum_of_subset (subset_univ _)

private theorem decode (s : Finset ℕ) :
    (∑ j ∈ s, (2 : ℕ) ^ j).bitIndices.toFinset = s := by
  have h := List.sum_toFinset (fun i : ℕ => 2 ^ i) (s.sort_nodup (· ≤ ·))
  rw [sort_toFinset] at h
  rw [h, Nat.bitIndices_sum_map_two_pow (s.sortedLT_sort), sort_toFinset]

theorem unique_number : Function.Injective (number (k := k)) := by
  intro b c h
  let e : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have h' : (∑ j ∈ b.val.map e, (2 : ℕ) ^ j) = ∑ j ∈ c.val.map e, (2 : ℕ) ^ j := by
    rw [Finset.sum_map, Finset.sum_map]
    exact h
  have he : b.val.map e = c.val.map e := by
    rw [← decode (b.val.map e), h', decode]
  exact Subtype.ext (map_injective _ he)

def stride (i : ℕ) (j : Fin k) := 2 ^ j.val + (2 ^ k - 1) * i

def offset (i : ℕ) (b : Branch k) := ∑ j ∈ b.val, stride i j

theorem offset_eq (i : ℕ) (b : Branch k) :
    offset i b = number b + (2 ^ k - 1) * (b.val.card * i) := by
  simp only [offset, stride, number, sum_add_distrib, sum_const, smul_eq_mul]
  ring

theorem positive (i : ℕ) (b : Branch k) : 0 < offset i b :=
  (number_bounds b).1.trans_le ((Nat.le_add_right _ _).trans_eq (offset_eq i b).symm)

def spanWidth (k n : ℕ) := (2 ^ k - 1) * (1 + k * (n - 1)) + 1

theorem inside {i n : ℕ} (hi : i < n) (b : Branch k) :
    offset i b < spanWidth k n := by
  rw [spanWidth, Nat.lt_succ_iff, offset_eq, Nat.mul_add, Nat.mul_one]
  refine Nat.add_le_add (number_bounds b).2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_))
  · simpa using card_le_univ b.val
  · omega

theorem distinct {i j : ℕ} {b c : Branch k} (h : offset i b = offset j c) :
    b = c ∧ i = j := by
  let m := 2 ^ k - 1
  have read (u : Branch k) (i : ℕ) : (offset i u - 1) % m = number u - 1 := by
    obtain ⟨ha, hb⟩ := number_bounds u
    have ht : number u - 1 < m := by unfold m; omega
    rw [offset_eq, Nat.add_comm, Nat.add_sub_assoc ha, Nat.add_comm _ (number u - 1),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have he : number b - 1 = number c - 1 := by rw [← read b i, h, read]
  have hb := number_bounds b
  have hc := number_bounds c
  have he' : b = c := unique_number (by omega)
  subst c
  rw [offset_eq, offset_eq] at h
  have hpos := Finset.card_pos.mpr b.property
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hpos
    (Nat.eq_of_mul_eq_mul_left (hb.1.trans_le hb.2) (Nat.add_left_cancel h))⟩

/-- The target starts in the one state precisely for odd parity. -/
def initial (b : Branch k) : F2 := b.val.card

theorem spin_initial (b : Branch k) :
    Collective.spin (initial b) = (-1 : ℝ) ^ b.val.card := by
  suffices h : ∀ n : ℕ, Collective.spin (n : F2) = (-1 : ℝ) ^ n from h _
  intro n
  induction n with
  | zero => simp [Collective.spin]
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ, ← ih]
    rcases F2.eq_zero_or_eq_one (n : F2) with h | h <;>
      simp [Collective.spin, h, F2.add_self]

theorem difference_eq (f : ℝ → ℝ) (x δ : ℝ) (i : ℕ) (k : ℕ) :
    difference (fun j : Fin k => δ * (stride i j : ℝ)) univ f x =
      f x + ∑ b : Branch k, Collective.spin (initial b) * f (x + δ * offset i b) := by
  rw [difference, powerset_univ, ← add_sum_erase _ _ (mem_univ ∅)]
  simp only [sum_empty, card_empty, pow_zero, one_mul, add_zero]
  rw [sum_subtype (F := inferInstanceAs (Fintype (Branch k))) _
    (show ∀ t : Finset (Fin k), t ∈ univ.erase ∅ ↔ t.Nonempty from
    fun _ => by simp)]
  simp only [spin_initial, offset, Nat.cast_sum, Finset.mul_sum]

/-- A single row of k-th order cancellation costs a product of k
increments. This bound also applies to a non-polynomial field. -/
theorem error_le {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ k f) (hm : ∀ x, ‖iteratedDeriv k f x‖ ≤ M) (x δ : ℝ) (i : ℕ) :
    ‖f x + ∑ b : Branch k, Collective.spin (initial b) * f (x + δ * offset i b)‖ ≤
      M * ‖δ‖ ^ k * ∏ j : Fin k, (stride i j : ℝ) := by
  rw [← difference_eq]
  have h := remainder (fun j : Fin k => δ * (stride i j : ℝ)) univ
    (by simpa using hf : ContDiff ℝ (univ : Finset (Fin k)).card f)
    (M := M) (by simpa using hm) x
  simpa only [norm_mul, Real.norm_natCast, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, mul_assoc] using h

/-- Scaled and translated positions. The scale need not be
positive, the increments need not be commensurate with the field. -/
theorem balanced (p : ℝ[X]) (hp : p.degree < k) (x δ : ℝ) (i : ℕ) :
    p.eval x + ∑ b : Branch k,
      Collective.spin (initial b) * p.eval (x + δ * offset i b) = 0 := by
  rw [← difference_eq (fun y => p.eval y) x δ i k]
  exact cancel _ _ _ (by simpa using hp) x

end Moment

end

end AtomArray.Transport.Rail
