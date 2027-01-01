/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.Corner
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckBatches

/-!
# Saving one full Latin row

Each site of the augmented square meets equal numbers of X, Y, Z
rows. Their sum is zero in phase space, so a row of weight `b+1`
can be dropped for free. After the deletion exactly `b` ordinary
sites use only two interactions.
-/

open Finset

namespace Symp.Checks

variable {ι κ : Type*} [Fintype κ]

/-- Dropping any row of a zero-sum family keeps the entire span. -/
theorem span_erase {g : κ → Symp ι F2} (h : ∑ j, g j = 0) (a : κ) :
    Submodule.span F2 (Set.range fun j : {j // j ≠ a} => g j.val) =
      Submodule.span F2 (Set.range g) := by
  classical
  let V := Submodule.span F2 (Set.range fun j : {j // j ≠ a} => g j.val)
  apply le_antisymm (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.val, rfl⟩))
  rw [Submodule.span_le, Set.range_subset_iff]
  have hm (j : κ) (hj : j ≠ a) : g j ∈ V := Submodule.subset_span
    (Set.mem_range_self (⟨j, hj⟩ : {j // j ≠ a}))
  intro j
  by_cases he : j = a
  · subst j
    rw [← add_sum_erase _ _ (mem_univ a)] at h
    rw [add_eq_zero_iff_eq_neg.mp h]
    exact V.neg_mem (V.sum_mem fun i hi => hm i (mem_erase.mp hi).1)
  exact hm j he

namespace Latin

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]

/-- Every site sees the three colors equally often. -/
theorem square_zero : ∑ j, square (X := X) j = 0 := by
  funext p
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rcases p with (w | u) | (w | u)
  · simp [square, sumElim, checks, Fintype.sum_prod_type, Fin.sum_univ_three, xx, F2.add_self]
  · simp [square, sumElim, corner, Fintype.sum_prod_type, Fin.sum_univ_three, xx, F2.add_self]
  · simp [square, sumElim, checks, Fintype.sum_prod_type, Fin.sum_univ_three, zz, F2.add_self]
  simp [square, sumElim, corner, Fintype.sum_prod_type, Fin.sum_univ_three, zz, F2.add_self]

omit [Fintype X] in
/-- Any choice of omitted check still separates every single error. -/
theorem trim_separate [Finite X] [Nontrivial X] (a : Row 1 X) :
    Separate (fun j : {j // j ≠ a} => square j.val) := by
  let := Fintype.ofFinite X
  rw [separate_iff, span_erase square_zero, ← separate_iff]
  exact square_separate

/-- Within a color, every pair commutes on every site. The
batch load is controlled by one check, even at the corner. -/
theorem square_batches : Batches (square (X := X)) 3 (Fintype.card X + 1) := by
  refine ⟨fun j => j.1.2, fun j => (square_weight j).le, ?_, ?_⟩
  · intro i d
    apply le_trans _ (Nat.le_succ _)
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun j => j.val.2)
    intro j k he
    have hj := (mem_filter.mp j.property).2.1
    have hk := (mem_filter.mp k.property).2.1
    exact Subtype.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) (hj.trans hk.symm)) he)
  rintro (i | i) j k h
  · simp only [Corners.cross, square, sumElim, mk_inl, mk_inr, Sum.elim_inl, checks, x_mk, z_mk, h]
    split_ifs <;> simp [F2.add_self]
  simp [Corners.cross, square, sumElim, corner, h, F2.add_self]

/-- The trimmed family has a parallel certificate. -/
theorem trim_batched {b k : ℕ} (hb : 2 ≤ b) (hk : k + 3 * b ≤ b ^ 2 + 2) :
    StabCode.Batched (b ^ 2 + 1) k 3 (b + 1) ((3 * b - 1) * (b + 1)) := by
  let : NeZero b := ⟨by omega⟩
  let : Nontrivial (Fin b) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let a : Row 1 (Fin b) := ((0, 0), 0)
  obtain ⟨S, M, hm, hd, _, he⟩ := (trim_separate a).realize
    (fun j k => square_commute j.val k.val)
  have hcard : Fintype.card {j // j ≠ a} = 3 * b - 1 := by
    change Fintype.card {j // ¬j = a} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, row_card, mul_one,
      Fintype.card_fin]
  have hn : Fintype.card (Site 1 (Fin b) ⊕ Unit) = b ^ 2 + 1 := by
    rw [Fintype.card_sum, site_card, Fintype.card_fin, mul_one]; rfl
  refine StabCode.Batched.of_span hn hm.hat_eq hd ?_ ?_ ?_
  · have hh := S.rank_add_numLogical
    have hr := hm.rank_le_card
    rw [hn] at hh
    rw [hcard] at hr
    omega
  · simp only [he, square_weight, Fintype.card_fin, sum_const, card_univ, hcard, smul_eq_mul,
      le_refl]
  simp only [he]
  have hv := (square_batches (X := Fin b)).sublist (Equiv.refl _)
    (Function.Embedding.subtype (fun j => j ≠ a))
  rw [Fintype.card_fin] at hv
  have hr (v : Symp (Site 1 (Fin b) ⊕ Unit) F2) : Symp.reindex (Equiv.refl _) v = v := by
    ext (i | i) <;> rfl
  simpa only [hr, Function.Embedding.coe_subtype] using hv

/-- **Trimmed square.** For example, `b=3` gives ten sites, two
logical qubits or more and 32 incidences. -/
theorem trim_work {b k : ℕ} (hb : 2 ≤ b) (hk : k + 3 * b ≤ b ^ 2 + 2) :
    StabCode.Work (b ^ 2 + 1) k 3 ((3 * b - 1) * (b + 1)) := by
  obtain ⟨S, M, hm, hd, hl, hw, _⟩ := trim_batched hb hk
  exact ⟨S, M, hm, hd, hl, hw⟩

end Latin

end Symp.Checks
