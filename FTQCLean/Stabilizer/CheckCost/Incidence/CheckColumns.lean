/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.Counting
import FTQCLean.Stabilizer.Bounds.MacWilliams
import FTQCLean.Binary.WeightFloor

/-!
# Check matrices and disjoint triples of syndromes

Over the binary field, the three single-site syndromes have the form
`a, b, a + b`. The distance-three test for a pure code asks that these
columns be distinct and nonzero across all sites. Commutation of the
generators is exactly the vanishing of their binary Gram matrix on
these columns. Each check incidence contributes two ones.

This develops both directions of the syndrome representation used by
Yu, Bierbrauer, Dong, Chen and Oh, arXiv:0901.1968, in their study of
distance-three stabilizer codes.
-/

open Finset Function

namespace Symp.Checks

variable {ι κ V : Type*}

/-- The three nonzero points on a binary line when `a,b` are independent. -/
def triple [Add V] (a b : V) : Fin 3 → V := ![a, b, a + b]

/-- At every site, list the two columns and their sum. -/
def columns (g : κ → Symp ι F2) (p : ι × Fin 3) : κ → F2 :=
  triple (fun j => g j (.inl p.1)) (fun j => g j (.inr p.1)) p.2

/-- A partial line spread. No assumption on commutation. -/
def Separate (g : κ → Symp ι F2) : Prop :=
  (∀ p, columns g p ≠ 0) ∧ Injective (columns g)

/-- The check rows with the indicated two sets of binary columns. -/
def rows (a b : ι → κ → F2) (j : κ) : Symp ι F2 :=
  mk (fun i => a i j) (fun i => b i j)

theorem columns_rows (a b : ι → κ → F2) (p : ι × Fin 3) :
    columns (rows a b) p = triple (a p.1) (b p.1) p.2 := rfl

variable [Fintype ι]

/-- The syndrome measured by rows `g`, with phases removed. -/
def readout (g : κ → Symp ι F2) : Symp ι F2 →ₗ[F2] (κ → F2) :=
  LinearMap.pi fun j => form (g j)

theorem mem_dual_iff {g : κ → Symp ι F2} {v : Symp ι F2} :
    v ∈ dual (Submodule.span F2 (Set.range g)) ↔ readout g v = 0 := by
  rw [mem_dual_span, Set.forall_mem_range, funext_iff]
  rfl

section Letter

variable [DecidableEq ι]

/-- The three one-site errors, in syndrome column order. -/
def letter (p : ι × Fin 3) : Symp ι F2 :=
  mk (Pi.single p.1 (![0, 1, 1] p.2)) (Pi.single p.1 (![1, 0, 1] p.2))

@[simp] theorem support_letter (p : ι × Fin 3) :
    support (letter p) = {p.1} := by
  rcases p with ⟨i, a⟩
  ext j
  by_cases he : j = i
  · subst j
    fin_cases a <;> simp [letter]
  · simp [letter, he]

@[simp] theorem weight_letter (p : ι × Fin 3) : weight (letter p) = 1 := by
  rw [weight, support_letter, card_singleton]

omit [Fintype ι] in
theorem letter_injective : Injective (letter (ι := ι)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have h1 := congrFun h (.inl i)
  have h2 := congrFun h (.inr i)
  by_cases e : i = j
  · subst j
    fin_cases a <;> fin_cases b <;> simp [letter] at h1 h2 ⊢
  · fin_cases a <;> simp [letter, e] at h1 h2

theorem readout_letter (g : κ → Symp ι F2) (p : ι × Fin 3) :
    readout g (letter p) = columns g p := by
  rcases p with ⟨i, a⟩
  funext j
  change form (g j) (letter (i,a)) = _
  fin_cases a <;> simp [form_eq_add, letter, dotProduct_single, single_dotProduct, columns, triple]

/-- Every Pauli class of weight at most one is zero or a letter. -/
theorem eq_zero_or_letter {v : Symp ι F2} (h : weight v ≤ 1) :
    v = 0 ∨ ∃ p, v = letter p := by
  rcases (show weight v = 0 ∨ weight v = 1 by omega) with hz | hw
  · exact Or.inl (weight_eq_zero.mp hz)
  let f : ι × Fin 3 → {x : Symp ι F2 // weight x = 1} := fun p => ⟨letter p, weight_letter _⟩
  have hi : Injective f := fun _ _ he => letter_injective (congrArg Subtype.val he)
  have he : Fintype.card (ι × Fin 3) = Fintype.card {x : Symp ι F2 // weight x = 1} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Symp.card_weight_eq]
    simp
  obtain ⟨p, hp⟩ := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, he⟩ |>.2 ⟨v, hw⟩
  exact Or.inr ⟨p, congrArg Subtype.val hp.symm⟩

end Letter

/-- The kernel of the syndrome map has no words of weight one or two
exactly when the single-error columns are nonzero and distinct. -/
theorem separate_iff {g : κ → Symp ι F2} :
    Separate g ↔
      ∀ v ∈ dual (Submodule.span F2 (Set.range g)), weight v < 3 → v = 0 := by
  classical
  constructor
  · rintro ⟨hn, hi⟩ v hv hw
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_neg_add_eq_of_weight_le (t := 1) (by omega : weight v ≤ _)
    rw [mem_dual_iff, map_add, map_neg, neg_add_eq_zero] at hv
    suffices a = b by rw [this, neg_add_cancel]
    rcases eq_zero_or_letter ha with rfl | ⟨p, rfl⟩ <;>
      rcases eq_zero_or_letter hb with rfl | ⟨q, rfl⟩ <;> simp only [map_zero, readout_letter] at hv
    · rfl
    · exact (hn _ hv.symm).elim
    · exact (hn _ hv).elim
    · rw [hi hv]
  · intro h
    constructor
    · intro p hp
      have hz := h (letter p) (mem_dual_iff.mpr ((readout_letter g p).trans hp))
        (by simp)
      have := weight_letter p
      simp [hz] at this
    · intro p q he
      have h0 : -letter p + letter q = 0 := by
        refine h _ (mem_dual_iff.mpr ?_) ((weight_add_le _ _).trans_lt ?_)
        · rw [map_add, map_neg, readout_letter, readout_letter, he, neg_add_cancel]
        · simp
      exact letter_injective (neg_add_eq_zero.mp h0)

/-- The three columns at a single site contribute its symplectic form. -/
theorem sum_columns_mul (g : κ → Symp ι F2) (j k : κ) :
    ∑ p, columns g p j * columns g p k = form (g j) (g k) := by
  rw [Fintype.sum_prod_type, form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_three, columns, triple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, x_apply, z_apply]
  linear_combination F2.add_self (g j (.inl i) * g k (.inl i)) +
    F2.add_self (g j (.inr i) * g k (.inr i))

/-- Put an actual stabilizer and a generating family behind an isotropic
list of symplectic rows, keeping all their supports. -/
theorem exists_generated {g : κ → Symp ι F2} (ho : ∀ j k, form (g j) (g k) = 0) :
    ∃ (S : StabCode ι) (M : κ → Pauli ι), S.IsGeneratedBy M ∧ ∀ j, (M j).toSymp = g j := by
  obtain ⟨S, hS⟩ := StabCode.exists_hat_eq
    (isIsotropic_iff_le_dual.mpr (span_range_le_dual ho))
  have hmem : ∀ j, g j ∈ S.hat := fun j =>
    hS.symm ▸ Submodule.subset_span (Set.mem_range_self j)
  choose M hm he using fun j => StabCode.mem_hat.mp (hmem j)
  have hsub : Subgroup.closure (Set.range M) ≤ S.toSubgroup :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨j, rfl⟩; exact hm j)
  let T := StabCode.ofChecks M (fun h => S.neg_one_notMem (hsub h))
  have hTS : T = S := by
    refine StabCode.eq_of_le_of_hat_le (S := T) hsub ?_
    rw [hS, StabCode.hat_ofChecks]
    simp_rw [he]
    exact le_rfl
  exact ⟨S, M, hTS ▸ (show T.IsGeneratedBy M from rfl), he⟩

end Symp.Checks
