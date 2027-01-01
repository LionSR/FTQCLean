/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.DisjointRisk
import FTQCLean.FT.Noise.Reports.SparseReports

/-!
# A simultaneous converse on a whole ball of fault sets

For `np ≤ 1` a failing set of size `k` costs enough to pay `p^t`
for *every* superset in the ball of radius `t`. The resulting
cardinality bound applies to nonmonotone events and all radii.
It counts the interior along with the outermost layer.
-/

open Finset

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Finset X → Prop} {p ε : ℝ}

/-- Count short extensions by ordered draws with replacement.
An element already in `A` permits padding shorter lists. -/
theorem short_extensions {A : Finset X} (ha : A.Nonempty) (k : ℕ) :
    #{U : Finset X | A ⊆ U ∧ #U ≤ #A + k} ≤ Fintype.card X ^ k := by
  induction k generalizing A with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro U hu V hv
    obtain ⟨hu, he⟩ := (mem_filter.mp hu).2
    obtain ⟨hv, hf⟩ := (mem_filter.mp hv).2
    exact (eq_of_subset_of_card_le hu he).symm.trans (eq_of_subset_of_card_le hv hf)
  | succ k ih =>
    let H (i : X) : Finset (Finset X) := {U : Finset X | insert i A ⊆ U ∧ #U ≤ #(insert i A) + k}
    have hs : (univ.filter fun U : Finset X => A ⊆ U ∧ #U ≤ #A + (k + 1)) ⊆ univ.biUnion H := by
      intro U hu
      obtain ⟨hs, he⟩ := (mem_filter.mp hu).2
      by_cases hh : U ⊆ A
      · obtain rfl := Subset.antisymm hs hh
        obtain ⟨i, hi⟩ := ha
        exact mem_biUnion.mpr ⟨i, mem_univ _, by simp [H, hi]⟩
      obtain ⟨i, hi, hj⟩ := not_subset.mp hh
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
        ⟨mem_univ _, insert_subset hi hs, ?_⟩⟩
      rw [card_insert_of_notMem hj]
      omega
    rw [pow_succ', ← card_univ]
    exact (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ fun i _ =>
      ih (insert_nonempty i A))

theorem extension_mass {A : Finset X} (ha : A.Nonempty) (hp : 0 ≤ p)
    (hn : Fintype.card X * p ≤ 1) (t : ℕ) :
    (#{U : Finset X | A ⊆ U ∧ #U ≤ t} : ℝ) * p ^ t ≤ p ^ #A := by
  by_cases h : #A ≤ t
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc : (#{U : Finset X | A ⊆ U ∧ #U ≤ #A + k} : ℝ) ≤ (Fintype.card X : ℝ) ^ k :=
      by exact_mod_cast short_extensions ha k
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [pow_add, mul_left_comm, ← mul_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hn)
  have he : (univ.filter fun U : Finset X => A ⊆ U ∧ #U ≤ t) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro U hu
    exact h ((card_le_card (mem_filter.mp hu).2.1).trans (mem_filter.mp hu).2.2)
  rw [he, card_empty, Nat.cast_zero, zero_mul]
  positivity

/-- Count every bad input in the ball, not just the minimal ones. -/
theorem EventBudget.ball (h : EventBudget P p ε) (hp : 0 ≤ p) (he : ε < 1)
    (hn : Fintype.card X * p ≤ 1) (t : ℕ) [DecidablePred P] :
    (#((univ.filter fun U : Finset X => #U ≤ t).filter P) : ℝ) * p ^ t ≤ ε := by
  let w (S : Finset X) := if #S ≤ t then p ^ t else 0
  have hm (R : Finset X) (hr : R.Nonempty) : ∑ S with R ⊆ S, w S ≤ p ^ #R := by
    unfold w
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
    exact extension_mass hr hp hn t
  have ht := h.unnormalized he (w := w) (fun S => by unfold w; split <;> positivity) hm
  unfold w at ht
  rw [← sum_filter, filter_comm, sum_const, nsmul_eq_mul] at ht
  exact ht

end IsLocalStochastic
namespace SparseReports

variable {X : Type*} [Fintype X] [DecidableEq X] {p ε : ℝ} {r : ℕ}

/-- A bound on the size of the admissible family is sufficient
for fixed-length reporting. -/
theorem of_event {P : Finset X → Prop} [DecidablePred P] (h : IsLocalStochastic.EventBudget P p ε)
    (hc : #{U | ¬P U} ≤ 2 ^ r) :
    ∃ C : Code X r, C.Reliable p ε := by
  let A := univ.filter fun U => ¬P U
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := Fin (2 ^ r))
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact hc)
  let C : Code X r := ⟨fun S => if h : S ∈ A then e ⟨S, h⟩ else ⟨0, by positivity⟩,
    Function.extend e Subtype.val (fun _ => ∅)⟩
  refine ⟨C, fun w hw => le_trans ?_ (h w hw)⟩
  apply sum_le_sum_of_subset_of_nonneg _ (fun S _ _ => hw.nonneg S)
  intro S hs
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  by_contra hn
  apply hs
  have ha : S ∈ A := mem_filter.mpr ⟨mem_univ _, hn⟩
  simp only [C, dite_eq_left ha, e.injective.extend_apply]

/-- A stronger small-rate converse charging the interior too.
The encoder and reconstruction rule need not respect weight. -/
theorem Code.Reliable.ball {C : Code X r} (h : C.Reliable p ε)
    (hp : 0 ≤ p) (he : ε < 1) (hn : Fintype.card X * p ≤ 1) (t : ℕ) :
    hammingBallCard 2 (Fintype.card X) t * p ^ t ≤ (2 : ℝ) ^ r * p ^ t + ε := by
  let P := fun S => C.read (C.send S) ≠ S
  let A := univ.filter fun U : Finset X => #U ≤ t
  have hP : IsLocalStochastic.EventBudget P p ε := by
    intro w hw
    convert h w hw using 2
    congr 1
  have hc := hP.ball hp he hn t
  have ha := C.capacity (A.filter fun S => ¬P S)
    (fun _ hs => not_not.mp (mem_filter.mp hs).2)
  have hv : (#A : ℝ) ≤ ↑(#(A.filter P)) + (2 : ℝ) ^ r := by
    exact_mod_cast ((card_filter_add_card_filter_not (s := A) P).symm.le.trans
      (Nat.add_le_add_left ha _))
  rw [← card_masks]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
  rw [add_mul, add_comm]
  exact add_le_add le_rfl hc

end SparseReports
