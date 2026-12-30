/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

/-!
# Known inputs in two bases

Divide the physical positions into rows of equal length. In each row
one position is prepared in zero and its image under a fixed permutation
is prepared in plus. Choose just one independent index in each row.
Count the choices which can miss two Pauli changes differing in at
least d rows. The list of possible changes is arbitrary.
-/

open Finset

namespace Reliability.TwoBases

noncomputable section

variable {ι α X : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Each row contains a bit string of shifts and a bit string of phases. -/
structure Row (α : Type*) where
  shift : α → Bool
  phase : α → Bool

instance : DecidableEq (Row α) := by
  rintro ⟨x, y⟩ ⟨u, v⟩
  rw [Row.mk.injEq]
  exact inferInstance

/-- Two possible changes disagree on these rows. -/
def differences (a b : ι → Row α) : Finset ι := {i | a i ≠ b i}

/-- The two test outcomes at the selected column and its image. -/
def read (σ : Equiv.Perm α) (a : Row α) (j : α) : Bool × Bool :=
  (a.shift j, a.phase (σ j))

/-- The mask columns at which the two outcomes coincide. -/
def agree (σ : Equiv.Perm α) (a b : Row α) : Finset α :=
  {j | read σ a j = read σ b j}

theorem agree_bound (σ : Equiv.Perm α) {a b : Row α} (h : a ≠ b) :
    #(agree σ a b) ≤ Fintype.card α - 1 := by
  have ha : agree σ a b ≠ univ := by
    intro he
    have hu (j : α) : read σ a j = read σ b j :=
      (mem_filter.mp (he.symm ▸ mem_univ j : j ∈ agree σ a b)).2
    have hx : a.shift = b.shift := funext fun j ↦ congrArg Prod.fst (hu j)
    have hz : a.phase = b.phase := by
      funext j
      simpa only [read, Equiv.apply_symm_apply] using congrArg Prod.snd (hu (σ.symm j))
    cases a
    cases b
    exact h (by congr)
  have := card_lt_card (ssubset_univ_iff.mpr ha)
  rw [card_univ] at this
  omega

/-- Independent columns on different rows. -/
def miss (σ : Equiv.Perm α) (a b : ι → Row α) : Finset (ι → α) :=
  Fintype.piFinset fun i ↦ agree σ (a i) (b i)

theorem mem_miss {σ : Equiv.Perm α} {a b : ι → Row α} {r : ι → α} :
    r ∈ miss σ a b ↔ ∀ i, read σ (a i) (r i) = read σ (b i) (r i) := by
  simp [miss, agree, Fintype.mem_piFinset]

theorem miss_bound (σ : Equiv.Perm α) (a b : ι → Row α) {d : ℕ}
    (hd : d ≤ #(differences a b)) :
    #(miss σ a b) * Fintype.card α ^ d ≤
      Fintype.card (ι → α) * (Fintype.card α - 1) ^ d := by
  obtain ⟨s, hs, hd⟩ := exists_subset_card_eq hd
  have hp (k : ℕ) : k ^ d = ∏ i : ι, if i ∈ s then k else 1 := by
    rw [← prod_filter, prod_const]
    simp [hd]
  rw [hp, hp, miss, Fintype.card_piFinset, Fintype.card_fun,
    ← card_univ (α := ι), ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod fun i _ ↦ ?_
  split
  · rename_i hi
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (agree_bound σ (mem_filter.mp (hs hi)).2)
  simpa only [mul_one] using card_le_univ (agree σ (a i) (b i))

variable [DecidableEq α] (σ : Equiv.Perm α) (L : Finset X) (e : X → ι → Row α)

/-- All choices failing the simultaneous comparison on the list. -/
def exceptional (d : ℕ) : Finset (ι → α) :=
  ((L ×ˢ L).filter fun z ↦ d ≤ #(differences (e z.1) (e z.2))).biUnion fun z ↦
    miss σ (e z.1) (e z.2)

theorem exceptional_bound (d : ℕ) :
    #(exceptional σ L e d) * Fintype.card α ^ d ≤
      L.card ^ 2 * (Fintype.card (ι → α) * (Fintype.card α - 1) ^ d) := by
  let t := (L ×ˢ L).filter fun z ↦ d ≤ #(differences (e z.1) (e z.2))
  calc
    _ ≤ (∑ z ∈ t, #(miss σ (e z.1) (e z.2))) * Fintype.card α ^ d :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ _z ∈ t, Fintype.card (ι → α) * (Fintype.card α - 1) ^ d := by
      rw [sum_mul]
      exact sum_le_sum fun z hz ↦ miss_bound σ _ _ (mem_filter.mp hz).2
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sq]
      rw [← card_product]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

omit [DecidableEq ι] [DecidableEq α] in
/-- Uniform agreement on both sets of known positions bounds the number
of rows with any possible discrepancy, including on the unused digits. -/
theorem exists_test [Nonempty α] (d : ℕ)
    (h : L.card ^ 2 * (Fintype.card α - 1) ^ d < Fintype.card α ^ d) :
    ∃ r : ι → α, ∀ x ∈ L, ∀ y ∈ L,
      (∀ i, read σ (e x i) (r i) = read σ (e y i) (r i)) →
        #(differences (e x) (e y)) < d := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r ∉ exceptional σ L e d := by
    by_contra! hmem
    have hb := exceptional_bound σ L e d
    rw [eq_univ_of_forall hmem, card_univ, mul_left_comm] at hb
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left h Fintype.card_pos)) hb
  refine ⟨r, fun x hx y hy he ↦ ?_⟩
  by_contra! hd
  exact hr (mem_biUnion.mpr ⟨(x, y),
    mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hd⟩, mem_miss.mpr he⟩)

/-- No Pauli changes. -/
def blank (α : Type*) : Row α := ⟨fun _ ↦ false, fun _ ↦ false⟩

/-- Shift just one position in this row. -/
def flip (u : α) : Row α := ⟨fun j ↦ decide (j = u), fun _ ↦ false⟩

omit [Fintype α] in
theorem flip_ne (u : α) : flip u ≠ blank α := by
  intro h
  have := congrArg (fun r ↦ r.shift u) h
  simp [flip, blank] at this

/-- One shift in every row attains the single comparison bound exactly.
It has positive weight on a nonempty set of rows. -/
theorem sharp (u : ι → α) :
    #(differences (fun i ↦ flip (u i)) (fun _ ↦ blank α)) = Fintype.card ι ∧
    #(miss σ (fun i ↦ flip (u i)) (fun _ ↦ blank α)) =
        (Fintype.card α - 1) ^ Fintype.card ι := by
  have ha (j : α) : agree σ (flip j) (blank α) = univ.erase j := by
    ext z
    simp [agree, read, flip, blank]
  constructor
  · simp [differences, flip_ne]
  rw [miss, Fintype.card_piFinset]
  simp [ha, card_erase_of_mem]

/-- Rotate each triple so the two tests are disjoint. -/
def turn : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

theorem disjoint_tests (j : Fin 3) : turn j ≠ j := by
  exact (by decide : ∀ i, turn i ≠ i) j

omit [DecidableEq ι] [DecidableEq α] in
/-- For triples, any list of up to two alternatives can be distinguished
up to fewer than four rows, without a restriction on the number of rows. -/
theorem triples (e : X → ι → Row (Fin 3)) (h : L.card ≤ 2) :
    ∃ r : ι → Fin 3, ∀ x ∈ L, ∀ y ∈ L,
      (∀ i, read turn (e x i) (r i) = read turn (e y i) (r i)) →
        #(differences (e x) (e y)) < 4 := by
  apply exists_test
  have hx := Nat.mul_le_mul_right (2 ^ 4) (Nat.pow_le_pow_left h 2)
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt hx (by decide)


end

end Reliability.TwoBases
