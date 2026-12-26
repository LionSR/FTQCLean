/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Malignant sets of extended rectangles with postselected preparations

An extended rectangle may contain `r` preparations made by repeat until success, each with
`m + 1` ordered attempts; the first accepted attempt of each preparation is used, and the last one
if all are rejected (Gottesman, Section 14.5.2). For a *selection* `σ : Fin r → Fin (m + 1)` of one
attempt per preparation, the *simplified* exRec uses the attempts `σ` whatever the verification
outcomes; `M σ` is a family of sets of locations malignant for it ("malignant for ancilla `j`" in
Gottesman's words, acceptance of the selected attempts included). Gottesman's argument: in the
real exRec, the attempts before the selected one were rejected, and a rejected attempt contains a
fault (an attempt without faults is accepted). So a fault path that makes the real exRec fail
contains a malignant set for some selection `σ` together with one location of every attempt
before `σ`, or one location of every attempt of some preparation (all attempts rejected).

This file defines that family (`FTQCLean.Tower.Post.postFamily`) and proves the two facts the
level reduction needs:

* `exists_subset_of_select`, `exists_subset_of_exhaust`: the witness property above;
* `sum_prod_postFamily_le`: the enumerator of the family is at most
  `P (∑_{j ≤ m} Q ^ j) ^ r + r Q ^ (m + 1)` when every `M σ` has enumerator at most `P` and every
  attempt has total rate at most `Q`; with `∑_{j ≤ m} Q ^ j ≤ (1 − Q)⁻¹` this is Gottesman's
  eq. (14.33), `P / (1 − Q)` for each postselected ancilla, plus the exhaustion term `r Q ^ (m + 1)`
  of a bounded number of attempts.

The same factor `(1 − Q)^{-r}` is the Bayes factor of Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §8.3 (`ε₇ = P_accept^{-8} ε_{7,joint}` with `P_accept ≥ 1 − C ε`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.5.2,
eq. (14.33); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §8.3.
-/

open Finset

namespace FTQCLean.Tower.Post

variable {α κ : Type*} [DecidableEq α]

/-! ### Sums over unions -/

/-- A sum of nonnegative terms over a union is at most the sum of the two sums. -/
theorem sum_union_le_of_nonneg (s t : Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith

/-- A sum of nonnegative terms over an indexed union is at most the sum of the sums. -/
theorem sum_biUnion_le_of_nonneg {ι : Type*} (s : Finset ι) (t : ι → Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sum_union_le_of_nonneg _ _ hf).trans (by linarith)

/-! ### Choice sets -/

variable [DecidableEq κ]

/-- The sets made of one element of `A k` for every `k ∈ s`. -/
def choiceSets (s : Finset κ) (A : κ → Finset α) : Finset (Finset α) :=
  (s.pi A).image fun f => s.attach.image fun k => f k.val k.property

/-- A choice set lies in the union of the sets it chooses from. -/
theorem subset_biUnion_of_mem_choiceSets {s : Finset κ} {A : κ → Finset α} {S : Finset α}
    (hS : S ∈ choiceSets s A) : S ⊆ s.biUnion A := by
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hS
  intro x hx
  obtain ⟨k, -, rfl⟩ := mem_image.1 hx
  exact mem_biUnion.2 ⟨k.val, k.property, mem_pi.1 hf k.val k.property⟩

/-- If every `A k`, `k ∈ s`, meets `Φ`, some choice set lies in `Φ`. -/
theorem exists_choiceSets_subset {s : Finset κ} {A : κ → Finset α} {Φ : Finset α}
    (h : ∀ k ∈ s, (A k ∩ Φ).Nonempty) : ∃ S ∈ choiceSets s A, S ⊆ Φ := by
  let f : ∀ k ∈ s, α := fun k hk => (h k hk).choose
  have hf : ∀ k hk, f k hk ∈ A k ∩ Φ := fun k hk => (h k hk).choose_spec
  refine ⟨s.attach.image fun k => f k.val k.property,
    mem_image.2 ⟨f, mem_pi.2 fun k hk => (mem_inter.1 (hf k hk)).1, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨k, -, rfl⟩ := mem_image.1 hx
  exact (mem_inter.1 (hf k.val k.property)).2

/-- **The enumerator of the choice sets**: for pairwise disjoint sets `A k` and nonnegative rates
`p`, the sum over the choice sets of the products of the rates is at most the product over `k` of
the total rates of `A k` (Gottesman, eq. (14.33): one fault in every rejected attempt). -/
theorem sum_prod_choiceSets_le (s : Finset κ) (A : κ → Finset α)
    (hA : (s : Set κ).PairwiseDisjoint A) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) :
    ∑ S ∈ choiceSets s A, ∏ x ∈ S, p x ≤ ∏ k ∈ s, ∑ x ∈ A k, p x := by
  rw [prod_sum]
  refine (sum_image_le_of_nonneg fun S _ => prod_nonneg fun x _ => hp x).trans_eq ?_
  refine sum_congr rfl fun f hf => ?_
  refine prod_image fun k _ k' _ hkk' => Subtype.ext ?_
  by_contra hne
  exact disjoint_left.1 (hA k.property k'.property hne) (mem_pi.1 hf k.val k.property)
    (hkk' ▸ mem_pi.1 hf k'.val k'.property)

/-! ### The family of a postselected extended rectangle -/

variable {r m : ℕ}

/-- The attempts before the selected ones: the pairs `(k, i)` with `i < σ k`. -/
def earlier (σ : Fin r → Fin (m + 1)) : Finset (Fin r × Fin (m + 1)) :=
  {x | x.2 < σ x.1}

/-- All the attempts of the preparation `k`. -/
def exhaust (k : Fin r) : Finset (Fin r × Fin (m + 1)) :=
  {x | x.1 = k}

/-- **The malignant family of an extended rectangle with `r` preparations made by repeat until
success with `m + 1` attempts each** (Gottesman, Section 14.5.2): for a selection `σ`, a malignant
set of the simplified exRec `M σ` together with one location of every earlier attempt; or one
location of every attempt of some preparation. The attempt `(k, i)` occupies the locations
`A (k, i)`. -/
def postFamily (A : Fin r × Fin (m + 1) → Finset α)
    (M : (Fin r → Fin (m + 1)) → Finset (Finset α)) : Finset (Finset α) :=
  (univ.biUnion fun σ => (M σ ×ˢ choiceSets (earlier σ) A).image fun W => W.1 ∪ W.2) ∪
    univ.biUnion fun k => choiceSets (exhaust k) A

variable {A : Fin r × Fin (m + 1) → Finset α} {M : (Fin r → Fin (m + 1)) → Finset (Finset α)}

/-- **Witness of a failure through the selected attempts** (Gottesman, Section 14.5.2): if `Φ`
contains a malignant set of the simplified exRec of `σ` and meets every attempt before `σ`, it
contains a member of the family. -/
theorem exists_subset_of_select {Φ : Finset α} (σ : Fin r → Fin (m + 1)) {W : Finset α}
    (hW : W ∈ M σ) (hWΦ : W ⊆ Φ) (h : ∀ x ∈ earlier σ, (A x ∩ Φ).Nonempty) :
    ∃ S ∈ postFamily A M, S ⊆ Φ := by
  obtain ⟨S, hS, hSΦ⟩ := exists_choiceSets_subset h
  exact ⟨W ∪ S, mem_union_left _ (mem_biUnion.2 ⟨σ, mem_univ _,
    mem_image.2 ⟨(W, S), mem_product.2 ⟨hW, hS⟩, rfl⟩⟩), union_subset hWΦ hSΦ⟩

/-- **Witness of exhaustion** (Gottesman, Section 14.5.2): if `Φ` meets every attempt of the
preparation `k`, it contains a member of the family. -/
theorem exists_subset_of_exhaust {Φ : Finset α} (k : Fin r)
    (h : ∀ i, (A (k, i) ∩ Φ).Nonempty) : ∃ S ∈ postFamily A M, S ⊆ Φ := by
  obtain ⟨S, hS, hSΦ⟩ := exists_choiceSets_subset (s := exhaust k) (A := A) (Φ := Φ)
    fun x hx => by
      have : x.1 = k := by simpa [exhaust] using hx
      obtain ⟨y, i⟩ := x
      subst this
      exact h i
  exact ⟨S, mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ _, hS⟩), hSΦ⟩

/-- **The witness of the real exRec** (Gottesman, Section 14.5.2): let `σ` select, for every
preparation, an attempt such that the earlier attempts are rejected (`PauliFrame.PrepGadget.select`
selects the first accepted attempt), and let a rejected attempt contain a fault of `Φ`. If the
simplified exRec of `σ` has a malignant set in `Φ`, or all attempts of some preparation are
rejected, then `Φ` contains a member of the family. -/
theorem exists_subset_of_rejected {Φ : Finset α} (acc : Fin r × Fin (m + 1) → Prop)
    (hrej : ∀ x, ¬ acc x → (A x ∩ Φ).Nonempty) (σ : Fin r → Fin (m + 1))
    (hσ : ∀ k i, i < σ k → ¬ acc (k, i))
    (h : (∃ W ∈ M σ, W ⊆ Φ) ∨ ∃ k, ∀ i, ¬ acc (k, i)) : ∃ S ∈ postFamily A M, S ⊆ Φ := by
  rcases h with ⟨W, hW, hWΦ⟩ | ⟨k, hk⟩
  · refine exists_subset_of_select σ hW hWΦ fun x hx => hrej x (hσ x.1 x.2 ?_)
    simpa [earlier] using hx
  · exact exists_subset_of_exhaust k fun i => hrej _ (hk i)

/-- The number of attempts before a selection is the sum of the selected indices. -/
theorem card_earlier (σ : Fin r → Fin (m + 1)) : #(earlier σ) = ∑ k, (σ k : ℕ) := by
  rw [earlier, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [← card_filter]
  change #{i : Fin (m + 1) | i < σ k} = _
  rw [filter_gt_eq_Iio, Fin.card_Iio]

/-- The number of attempts of one preparation. -/
theorem card_exhaust (k : Fin r) : #(exhaust (m := m) k) = m + 1 := by
  rw [exhaust, card_filter, Fintype.sum_prod_type]
  simp [apply_ite (fun s : Finset (Fin (m + 1)) => #s)]

/-- **The enumerator of the postselected family** (Gottesman, eq. (14.33), with a bounded number of
attempts): if the attempts are pairwise disjoint, every malignant set of the simplified exRec of
`σ` avoids the attempts before `σ`, every `M σ` has enumerator at most `P`, and every attempt has
total rate at most `Q`, then the family has enumerator at most
`P (∑_{j ≤ m} Q ^ j) ^ r + r Q ^ (m + 1)`. -/
theorem sum_prod_postFamily_le (hA : (Set.univ : Set (Fin r × Fin (m + 1))).PairwiseDisjoint A)
    (hW : ∀ σ, ∀ W ∈ M σ, ∀ x ∈ earlier σ, Disjoint W (A x)) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    {P Q : ℝ} (hP : ∀ σ, ∑ W ∈ M σ, ∏ x ∈ W, p x ≤ P)
    (hQ : ∀ x, ∑ y ∈ A x, p y ≤ Q) :
    ∑ S ∈ postFamily A M, ∏ x ∈ S, p x ≤
      P * (∑ j ∈ range (m + 1), Q ^ j) ^ r + r * Q ^ (m + 1) := by
  have hprod : ∀ S : Finset α, 0 ≤ ∏ x ∈ S, p x := fun S => prod_nonneg fun x _ => hp x
  have hP0 : 0 ≤ P := (sum_nonneg fun W _ => hprod W).trans (hP (fun _ => 0))
  have hch : ∀ s : Finset (Fin r × Fin (m + 1)),
      ∑ S ∈ choiceSets s A, ∏ x ∈ S, p x ≤ Q ^ #s := fun s =>
    (sum_prod_choiceSets_le s A (hA.subset (Set.subset_univ _)) hp).trans
      ((prod_le_prod₀ (fun x _ => sum_nonneg fun y _ => hp y) fun x _ => hQ x).trans_eq
        (prod_const Q))
  -- one selection
  have hσ : ∀ σ, ∑ S ∈ (M σ ×ˢ choiceSets (earlier σ) A).image (fun W => W.1 ∪ W.2),
      ∏ x ∈ S, p x ≤ P * Q ^ #(earlier σ) := by
    intro σ
    refine (sum_image_le_of_nonneg fun S _ => hprod S).trans ?_
    rw [sum_product]
    calc ∑ W ∈ M σ, ∑ S ∈ choiceSets (earlier σ) A, ∏ x ∈ W ∪ S, p x
        = ∑ W ∈ M σ, ∑ S ∈ choiceSets (earlier σ) A, (∏ x ∈ W, p x) * ∏ x ∈ S, p x := by
          refine sum_congr rfl fun W hWm => sum_congr rfl fun S hS => prod_union ?_
          refine disjoint_left.2 fun x hxW hxS => ?_
          obtain ⟨y, hy, hxy⟩ := mem_biUnion.1 (subset_biUnion_of_mem_choiceSets hS hxS)
          exact disjoint_left.1 (hW σ W hWm y hy) hxW hxy
      _ = (∑ W ∈ M σ, ∏ x ∈ W, p x) * ∑ S ∈ choiceSets (earlier σ) A, ∏ x ∈ S, p x := by
          rw [sum_mul]
          exact sum_congr rfl fun W _ => (mul_sum _ _ _).symm
      _ ≤ P * Q ^ #(earlier σ) :=
          mul_le_mul (hP σ) (hch _) (sum_nonneg fun S _ => hprod S) hP0
  have hsel : ∑ σ : Fin r → Fin (m + 1), Q ^ #(earlier σ) =
      (∑ j ∈ range (m + 1), Q ^ j) ^ r := by
    have hsel' : ∑ j ∈ range (m + 1), Q ^ j = ∑ j : Fin (m + 1), Q ^ (j : ℕ) :=
      (Fin.sum_univ_eq_sum_range (fun j => Q ^ j) (m + 1)).symm
    have : (∑ j ∈ range (m + 1), Q ^ j) ^ r = ∏ _k : Fin r, ∑ j : Fin (m + 1), Q ^ (j : ℕ) := by
      rw [prod_const, card_univ, Fintype.card_fin, hsel']
    rw [this, Fintype.prod_sum]
    simp_rw [card_earlier, ← prod_pow_eq_pow_sum]
  calc ∑ S ∈ postFamily A M, ∏ x ∈ S, p x
      ≤ ∑ σ : Fin r → Fin (m + 1), P * Q ^ #(earlier σ) + ∑ k : Fin r, Q ^ (m + 1) := by
        refine (sum_union_le_of_nonneg _ _ hprod).trans (add_le_add ?_ ?_)
        · exact (sum_biUnion_le_of_nonneg _ _ hprod).trans (sum_le_sum fun σ _ => hσ σ)
        · refine (sum_biUnion_le_of_nonneg _ _ hprod).trans (sum_le_sum fun k _ => ?_)
          exact (hch _).trans_eq (by rw [card_exhaust])
    _ = P * (∑ j ∈ range (m + 1), Q ^ j) ^ r + r * Q ^ (m + 1) := by
        rw [← mul_sum, hsel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The geometric factor of Gottesman's eq. (14.33): `∑_{j ≤ m} Q ^ j ≤ (1 − Q)⁻¹` for
`0 ≤ Q < 1`. -/
theorem geom_sum_le_inv {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q < 1) (m : ℕ) :
    ∑ j ∈ range (m + 1), Q ^ j ≤ (1 - Q)⁻¹ := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m + 1) hQ0 hQ
  rw [← range_eq_Ico, pow_zero] at h
  simpa [one_div] using h

/-- **No postselected preparation.** With `r = 0`, the family is the malignant family of the
unique (empty) selection. -/
theorem postFamily_zero (A : Fin 0 × Fin (m + 1) → Finset α)
    (M : (Fin 0 → Fin (m + 1)) → Finset (Finset α)) :
    postFamily A M = M Fin.elim0 := by
  have hσ : ∀ σ : Fin 0 → Fin (m + 1), σ = Fin.elim0 := fun σ => funext fun k => k.elim0
  have he : ∀ σ : Fin 0 → Fin (m + 1), earlier σ = ∅ := fun σ => by
    ext x; exact x.1.elim0
  have hc : choiceSets (∅ : Finset (Fin 0 × Fin (m + 1))) A = {∅} := by
    simp [choiceSets]
  ext S
  simp only [postFamily, mem_union, mem_biUnion, mem_univ, true_and, mem_image, mem_product,
    he, hc, mem_singleton, Prod.exists]
  constructor
  · rintro (⟨σ, W, S', ⟨hW, rfl⟩, rfl⟩ | ⟨k, -⟩)
    · rw [union_empty, ← hσ σ]; exact hW
    · exact k.elim0
  · intro h
    exact Or.inl ⟨Fin.elim0, S, ∅, ⟨h, rfl⟩, union_empty S⟩

end FTQCLean.Tower.Post
