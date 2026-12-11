/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The No-Free-Lunch theorem

A learner `A` gets `m` labelled sample points from a finite domain `C` and outputs a classifier
`C → Bool`.

**Theorem** (`NoFreeLunch.exists_hard_target`; Wolpert 1996, Shalev-Shwartz–Ben-David
Theorem 5.1). Let `|C| = 2m`. For every learner there is a target `f : C → Bool` such that, with
`m` sample points drawn uniformly and independently from `C`, the expected error of `A` (under
the uniform distribution on `C`) is at least `1/4`.

So no learner succeeds on all targets with only `|C| / 2` samples. If a class `H` shatters a set
`C` of size `2m`, every target on `C` is realizable by `H`, which gives the PAC lower bound
`m ≳ VCdim(H)`.

**Proof.** Fix a sample sequence `S`. A point `x` not in `S` is invisible to `A`: flipping the
target at `x` does not change the labelled sample, so `A`'s prediction at `x` is wrong for
exactly half of all targets. At least `|C| - m = m` points are missing from `S`. Averaging over
all targets and samples gives total error at least `m / 2` per sample. Hence some target has
average error count at least `m / 2`, i.e. error rate at least `1/4`.

## References

* D. H. Wolpert, *The lack of a priori distinctions between learning algorithms*, Neural
  Computation 8 (1996).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Theorem 5.1.
-/

open Finset

namespace NoFreeLunch

variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}

/-- The labelled sample `((S i, f (S i)))ᵢ`. -/
def label (S : Fin m → C) (f : C → Bool) : Fin m → C × Bool := fun i => (S i, f (S i))

/-- The points where the learner's output disagrees with the target. -/
def wrong (A : (Fin m → C × Bool) → C → Bool) (f : C → Bool) (S : Fin m → C) : Finset C :=
  univ.filter fun x => A (label S f) x ≠ f x

/-- Flip the target at `x`. -/
def flip (x : C) (f : C → Bool) : C → Bool := Function.update f x (!f x)

omit [Fintype C] in
theorem flip_flip (x : C) (f : C → Bool) : flip x (flip x f) = f := by
  funext z
  by_cases hz : z = x
  · subst hz; simp [flip]
  · simp [flip, Function.update_of_ne hz]

omit [Fintype C] in
theorem label_flip {S : Fin m → C} {x : C} (hx : x ∉ Set.range S) (f : C → Bool) :
    label S (flip x f) = label S f := by
  funext i
  have : S i ≠ x := fun h => hx ⟨i, h⟩
  simp [label, flip, Function.update_of_ne this]

/-- An unseen point is predicted wrongly for exactly half of all targets. -/
theorem two_mul_card_wrong_at (A : (Fin m → C × Bool) → C → Bool) {S : Fin m → C} {x : C}
    (hx : x ∉ Set.range S) :
    2 * #(univ.filter fun f : C → Bool => A (label S f) x ≠ f x) = 2 ^ Fintype.card C := by
  set W := univ.filter fun f : C → Bool => A (label S f) x ≠ f x
  have hc : #W = #Wᶜ := by
    refine card_nbij' (flip x) (flip x) (fun f hf => ?_) (fun f hf => ?_)
      (fun f _ => flip_flip x f) (fun f _ => flip_flip x f)
    · simp only [W, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_compl,
        Set.mem_compl_iff] at hf ⊢
      rw [label_flip hx]
      simp only [flip, Function.update_self]
      cases h : A (label S f) x <;> cases h' : f x <;> simp_all
    · simp only [W, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_compl,
        Set.mem_compl_iff] at hf ⊢
      rw [label_flip hx]
      simp only [flip, Function.update_self]
      cases h : A (label S f) x <;> cases h' : f x <;> simp_all
  have hsum : #W + #Wᶜ = 2 ^ Fintype.card C := by
    rw [card_add_card_compl, Fintype.card_fun, Fintype.card_bool]
  omega

/-- For each sample, the total number of errors over all targets is at least
`(|C| - m) 2^{|C| - 1}`. -/
theorem card_sub_le_sum_wrong (A : (Fin m → C × Bool) → C → Bool) (S : Fin m → C) :
    (Fintype.card C - m) * 2 ^ Fintype.card C ≤ 2 * ∑ f : C → Bool, #(wrong A f S) := by
  classical
  set U := univ \ univ.image S
  have hU : Fintype.card C - m ≤ #U := by
    have h1 : #(univ.image S) ≤ m := card_image_le.trans (by simp)
    have h2 := card_sdiff_add_card_inter (univ : Finset C) (univ.image S)
    rw [univ_inter, card_univ] at h2
    have : #U = Fintype.card C - #(univ.image S) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have hswap : ∑ f : C → Bool, #(wrong A f S) =
      ∑ x, #(univ.filter fun f : C → Bool => A (label S f) x ≠ f x) := by
    simp only [wrong, card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [hswap, mul_sum]
  calc (Fintype.card C - m) * 2 ^ Fintype.card C ≤ #U * 2 ^ Fintype.card C :=
        Nat.mul_le_mul_right _ hU
    _ = ∑ x ∈ U, 2 * #(univ.filter fun f : C → Bool => A (label S f) x ≠ f x) := by
        rw [card_eq_sum_ones, sum_mul, one_mul]
        refine sum_congr rfl fun x hx => (two_mul_card_wrong_at A ?_).symm
        rintro ⟨i, rfl⟩
        simp [U] at hx
    _ ≤ ∑ x, 2 * #(univ.filter fun f : C → Bool => A (label S f) x ≠ f x) :=
        sum_le_sum_of_subset (subset_univ _)

omit [DecidableEq C] in
/-- **The No-Free-Lunch theorem** (counting form): if `|C| = 2m`, then for every learner some
target `f` satisfies `m |C|^m ≤ 2 ∑_S |wrong(f, S)|`, i.e. the average error count over the
`|C|^m` sample sequences is at least `m / 2`. -/
theorem exists_hard_target (A : (Fin m → C × Bool) → C → Bool) (hC : Fintype.card C = 2 * m) :
    ∃ f : C → Bool, m * Fintype.card C ^ m ≤ 2 * ∑ S : Fin m → C, #(wrong A f S) := by
  classical
  have htot : ∑ _f : C → Bool, m * Fintype.card C ^ m ≤
      ∑ f : C → Bool, 2 * ∑ S : Fin m → C, #(wrong A f S) := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul, ← mul_sum,
      sum_comm, mul_sum]
    calc 2 ^ Fintype.card C * (m * Fintype.card C ^ m)
        = ∑ _S : Fin m → C, (Fintype.card C - m) * 2 ^ Fintype.card C := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, hC]
          rw [show 2 * m - m = m by omega]
          ring
      _ ≤ ∑ S : Fin m → C, 2 * ∑ f : C → Bool, #(wrong A f S) :=
          sum_le_sum fun S _ => card_sub_le_sum_wrong A S
  obtain ⟨f, -, hf⟩ := exists_le_of_sum_le univ_nonempty htot
  exact ⟨f, hf⟩

/-- The error rate of the learner's output on the uniform distribution over `C`. -/
noncomputable def errRate (A : (Fin m → C × Bool) → C → Bool) (f : C → Bool) (S : Fin m → C) :
    ℝ := #(wrong A f S) / Fintype.card C

omit [DecidableEq C] in
/-- **The No-Free-Lunch theorem**: if `|C| = 2m` with `m > 0`, then for every learner some
target has expected error rate at least `1/4` over a uniform i.i.d. sample of size `m`. -/
theorem exists_target_expected_err_ge (A : (Fin m → C × Bool) → C → Bool)
    (hC : Fintype.card C = 2 * m) (hm : 0 < m) :
    ∃ f : C → Bool,
      1 / 4 ≤ (∑ S : Fin m → C, errRate A f S) / (Fintype.card C : ℝ) ^ m := by
  classical
  obtain ⟨f, hf⟩ := exists_hard_target A hC
  refine ⟨f, ?_⟩
  have hc : (0 : ℝ) < Fintype.card C := by rw [hC]; push_cast; positivity
  have hf' : ((m * Fintype.card C ^ m : ℕ) : ℝ) ≤
      ((2 * ∑ S : Fin m → C, #(wrong A f S) : ℕ) : ℝ) := by exact_mod_cast hf
  push_cast at hf'
  rw [le_div_iff₀ (by positivity)]
  simp only [errRate]
  rw [← sum_div, le_div_iff₀ hc]
  have : (Fintype.card C : ℝ) = 2 * m := by exact_mod_cast hC
  rw [this] at hf' ⊢
  nlinarith

end NoFreeLunch
