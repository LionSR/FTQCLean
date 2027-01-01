/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Module.BigOperators

/-!
# Sums over fault paths whose union of parts covers a set

A fault path has several parts, `π j i` for `j : Fin k`: for a bath whose influence couples a ket
and a bra, the faults of the ket, those of the bra and the locations of the pair faults of the
bath. If the sums over the paths whose part `j` contains `Q_j` are bounded by `∏_j r_j ^ #Q_j`,
the sums over the paths whose **union** of parts contains `Q` are bounded by `R ^ #Q`, with the
rate `R = ∏_j (1 + r_j) − 1` (`docs/research/baths/noncommuting_bath_proof.md`, Lemma 7).

The proof is by induction on `Q`: the indicator of `a ∈ ⋃_j π j i` is
`∑_{∅ ≠ J} (−1)^{#J+1} [∀ j ∈ J, a ∈ π j i]`.

* `ind_mem_biUnion`: the inclusion–exclusion formula for the indicator of a union.
* `norm_sum_cover_le`: **the bound for the sums over the paths whose union of parts covers `Q`.**
-/

open Finset

namespace UnionCover

variable {ι Loc : Type*} [Fintype ι] [DecidableEq Loc] {k : ℕ}

/-- **Inclusion–exclusion for the indicator of a union.** -/
theorem ind_mem_biUnion (π : Fin k → Finset Loc) (a : Loc) :
    (if a ∈ univ.biUnion π then (1 : ℤ) else 0) =
      ∑ J ∈ univ.powerset.filter Finset.Nonempty,
        (-1) ^ (#J + 1) * (if J ⊆ univ.filter (fun j => a ∈ π j) then 1 else 0) := by
  set T := univ.filter fun j => a ∈ π j
  have h1 : ∑ J ∈ univ.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (#J + 1) * (if J ⊆ T then 1 else 0) =
      ∑ J ∈ T.powerset, (if J.Nonempty then (-1 : ℤ) ^ (#J + 1) else 0) := by
    rw [sum_filter, ← sum_filter_add_sum_filter_not univ.powerset (· ⊆ T)]
    have e : univ.powerset.filter (· ⊆ T) = T.powerset := by
      ext J; simp
    rw [e, sum_eq_zero (s := univ.powerset.filter fun J => ¬ J ⊆ T) fun J hJ => by
      rw [ite_eq_right (mem_filter.1 hJ).2]; split_ifs <;> simp, add_zero]
    refine sum_congr rfl fun J hJ => ?_
    rw [ite_eq_left (mem_powerset.1 hJ), mul_one]
  have h2 : ∀ J : Finset (Fin k), (if J.Nonempty then (-1 : ℤ) ^ (#J + 1) else 0) =
      -(-1 : ℤ) ^ #J + (if J = ∅ then 1 else 0) := by
    intro J
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    · rw [ite_eq_left hJ, ite_eq_right hJ.ne_empty, pow_succ]; ring
  rw [h1, sum_congr rfl fun J _ => h2 J, sum_add_distrib, sum_neg_distrib,
    sum_powerset_neg_one_pow_card, sum_ite_eq' T.powerset ∅ fun _ => (1 : ℤ),
    ite_eq_left (empty_mem_powerset T)]
  have h3 : a ∈ univ.biUnion π ↔ T ≠ ∅ := by
    simp [T, Finset.eq_empty_iff_forall_notMem]
  by_cases h : a ∈ univ.biUnion π
  · rw [ite_eq_left h, ite_eq_right (h3.1 h)]; ring
  · rw [ite_eq_right h, ite_eq_left (not_not.1 fun h' => h (h3.2 h'))]; ring

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The sum of the products over the nonempty subsets:
`∑_{∅ ≠ J} ∏_{j ∈ J} r_j = ∏ (1 + r_j) − 1`. -/
theorem sum_nonempty_prod (r : Fin k → ℝ) :
    ∑ J ∈ univ.powerset.filter Finset.Nonempty, ∏ j ∈ J, r j = ∏ j, (1 + r j) - 1 := by
  rw [prod_one_add, ← sum_filter_add_sum_filter_not univ.powerset Finset.Nonempty]
  have e : univ.powerset.filter (fun J : Finset (Fin k) => ¬ J.Nonempty) = {∅} := by
    ext J; simp [Finset.not_nonempty_iff_eq_empty]
  rw [e, sum_singleton, prod_empty]
  ring

/-- The induction behind `norm_sum_cover_le`, with parts `Qs j` already required. -/
theorem norm_sum_cover_aux (π : Fin k → ι → Finset Loc) (x : ι → V) (r : Fin k → ℝ)
    (A : Finset Loc)
    (h : ∀ Qs : Fin k → Finset Loc, (∀ j, Qs j ⊆ A) →
      ‖∑ i with ∀ j, Qs j ⊆ π j i, x i‖ ≤ ∏ j, r j ^ #(Qs j)) :
    ∀ Q : Finset Loc, Q ⊆ A → ∀ Qs : Fin k → Finset Loc, (∀ j, Qs j ⊆ A) →
      (∀ j, Disjoint Q (Qs j)) →
      ‖∑ i with (∀ j, Qs j ⊆ π j i) ∧ Q ⊆ univ.biUnion (fun j => π j i), x i‖ ≤
        (∏ j, r j ^ #(Qs j)) * (∏ j, (1 + r j) - 1) ^ #Q := by
  classical
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _ Qs hQs _
    simp only [empty_subset, and_true, card_empty, pow_zero, mul_one]
    exact h Qs hQs
  | insert a Q ha ih =>
    intro hQ Qs hQs hdisj
    set U : ι → Finset Loc := fun i => univ.biUnion fun j => π j i
    set P := univ.powerset.filter (fun J : Finset (Fin k) => J.Nonempty)
    set Qs' : Finset (Fin k) → Fin k → Finset Loc :=
      fun J j => if j ∈ J then insert a (Qs j) else Qs j
    have haQs : ∀ j, a ∉ Qs j := fun j h' =>
      Finset.disjoint_left.1 (hdisj j) (mem_insert_self a Q) h'
    have hsub : ∀ J j, Qs j ⊆ Qs' J j := fun J j => by
      simp only [Qs']; split_ifs
      · exact subset_insert _ _
      · exact subset_rfl
    have hQs' : ∀ J j, Qs' J j ⊆ A := fun J j => by
      simp only [Qs']; split_ifs
      · exact insert_subset (hQ (mem_insert_self a Q)) (hQs j)
      · exact hQs j
    have hdisj' : ∀ J j, Disjoint Q (Qs' J j) := fun J j => by
      simp only [Qs']; split_ifs
      · exact disjoint_insert_right.2 ⟨ha, (hdisj j).mono_left (subset_insert a Q)⟩
      · exact (hdisj j).mono_left (subset_insert a Q)
    -- the expansion of the indicator of `a ∈ U i`
    have hexp : ∑ i with (∀ j, Qs j ⊆ π j i) ∧ insert a Q ⊆ U i, x i =
        ∑ J ∈ P, ((-1 : ℤ) ^ (#J + 1)) • ∑ i with (∀ j, Qs' J j ⊆ π j i) ∧ Q ⊆ U i, x i := by
      simp only [sum_filter, smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      by_cases hc : (∀ j, Qs j ⊆ π j i) ∧ Q ⊆ U i
      · have e1 : ((∀ j, Qs j ⊆ π j i) ∧ insert a Q ⊆ U i) ↔ a ∈ U i := by
          rw [insert_subset_iff]; tauto
        have e2 : ∀ J, ((∀ j, Qs' J j ⊆ π j i) ∧ Q ⊆ U i) ↔
            J ⊆ univ.filter (fun j => a ∈ π j i) := by
          intro J
          constructor
          · rintro ⟨h1, -⟩ j hj
            have := h1 j
            simp only [Qs', hj, ↓reduceIte] at this
            exact mem_filter.2 ⟨mem_univ _, this (mem_insert_self a _)⟩
          · intro hJ
            refine ⟨fun j => ?_, hc.2⟩
            simp only [Qs']
            split_ifs with hj
            · exact insert_subset (mem_filter.1 (hJ hj)).2 (hc.1 j)
            · exact hc.1 j
        simp only [e1, e2]
        have hi := ind_mem_biUnion (fun j => π j i) a
        have e3 : (if a ∈ U i then x i else 0) = (if a ∈ U i then (1 : ℤ) else 0) • x i := by
          split_ifs <;> simp
        rw [e3, hi, sum_smul]
        refine sum_congr rfl fun J _ => ?_
        rw [mul_smul]
        split_ifs <;> simp
      · have e1 : ¬ ((∀ j, Qs j ⊆ π j i) ∧ insert a Q ⊆ U i) := fun h' =>
          hc ⟨h'.1, (subset_insert a Q).trans h'.2⟩
        rw [ite_eq_right e1]
        refine (sum_eq_zero fun J _ => ?_).symm
        have e2 : ¬ ((∀ j, Qs' J j ⊆ π j i) ∧ Q ⊆ U i) := fun h' =>
          hc ⟨fun j => (hsub J j).trans (h'.1 j), h'.2⟩
        rw [ite_eq_right e2, smul_zero]
    rw [hexp]
    have hcard : ∀ J, ∏ j, r j ^ #(Qs' J j) = (∏ j, r j ^ #(Qs j)) * ∏ j ∈ J, r j := by
      intro J
      have e : ∀ j, r j ^ #(Qs' J j) = r j ^ #(Qs j) * (if j ∈ J then r j else 1) := by
        intro j
        simp only [Qs']
        split_ifs
        · rw [card_insert_of_notMem (haQs j), pow_succ]
        · rw [mul_one]
      rw [prod_congr rfl fun j _ => e j, prod_mul_distrib, prod_ite_mem, univ_inter]
    have hb : ∀ J ∈ P, ‖((-1 : ℤ) ^ (#J + 1)) • ∑ i with (∀ j, Qs' J j ⊆ π j i) ∧ Q ⊆ U i, x i‖ ≤
        (∏ j, r j ^ #(Qs j)) * (∏ j ∈ J, r j) * (∏ j, (1 + r j) - 1) ^ #Q := by
      intro J _
      refine (norm_zsmul_le _ _).trans ?_
      have h1 : ‖((-1 : ℤ) ^ (#J + 1))‖ = 1 := by
        rw [Int.norm_eq_abs, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow,
          abs_neg, abs_one, one_pow]
      rw [h1, one_mul, ← hcard]
      exact ih (fun l hl => hQ (mem_insert_of_mem hl)) (Qs' J) (hQs' J) (hdisj' J)
    refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans (le_of_eq ?_))
    rw [← sum_mul, ← mul_sum, sum_nonempty_prod, card_insert_of_notMem ha, pow_succ]
    ring

/-- **The sums over the fault paths whose union of parts covers `Q`.** If the sums over the paths
whose part `j` contains `Q_j ⊆ A` have norm at most `∏_j r_j ^ #Q_j`, the sums over the paths
whose union of parts contains `Q ⊆ A` have norm at most `(∏_j (1 + r_j) − 1) ^ #Q`. -/
theorem norm_sum_cover_le (π : Fin k → ι → Finset Loc) (x : ι → V) (r : Fin k → ℝ)
    (A : Finset Loc)
    (h : ∀ Qs : Fin k → Finset Loc, (∀ j, Qs j ⊆ A) →
      ‖∑ i with ∀ j, Qs j ⊆ π j i, x i‖ ≤ ∏ j, r j ^ #(Qs j))
    {Q : Finset Loc} (hQ : Q ⊆ A) :
    ‖∑ i with Q ⊆ univ.biUnion (fun j => π j i), x i‖ ≤ (∏ j, (1 + r j) - 1) ^ #Q := by
  have h1 := norm_sum_cover_aux π x r A h Q hQ (fun _ => ∅) (fun _ => empty_subset _)
    (fun _ => disjoint_empty_right _)
  simpa using h1

end UnionCover
