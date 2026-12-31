/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Measurement.LetterCount
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.EquivFin

/-!
# Choosing changes of coordinates for occupied qubits

A description of a fault fixes a word before the change of coordinates.
On a prescribed set of positions, the observation columns are independent
and the arguments of these columns are injective in the individual
choices. We obtain a bound for one description, a sharp criterion for
an arbitrary family of descriptions, and a choice with a second stage
depending on a later question.
-/

open Finset

namespace Reliability.LoanChoice

noncomputable section

variable {J D X : Type*} [Fintype J] [Fintype D]

/-- Every solution is determined by the choices off S. -/
def Determined (S : Finset J) (t : Finset (J → D)) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, (∀ j ∉ S, a j = b j) → a = b

/-- Count by keeping the entries outside S, and writing arbitrary
values inside S. No assumption on the form of the equations is needed. -/
theorem Determined.count [DecidableEq J] {S : Finset J} {t : Finset (J → D)} (h : Determined S t) :
    t.card * Fintype.card D ^ S.card ≤ Fintype.card (J → D) := by
  classical
  have he : Fintype.card D ^ S.card = Fintype.card (↥S → D) := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [he, ← card_univ (α := ↥S → D), ← card_product, ← card_univ]
  let paint (a : (J → D) × (↥S → D)) := fun j ↦
    if hj : j ∈ S then a.2 ⟨j, hj⟩ else a.1 j
  refine card_le_card_of_injOn paint (fun _ _ ↦ mem_univ _) ?_
  rintro ⟨a,u⟩ ha ⟨b,v⟩ hb hp
  refine Prod.ext (h _ (mem_product.mp ha).1 _ (mem_product.mp hb).1 ?_) ?_
  · intro j hj
    simpa [paint, hj] using congrFun hp j
  · funext j
    simpa [paint, j.property] using congrFun hp j.val

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A rank condition on the indicated columns only. -/
def Independent (F : Type*) [Field F] [Module F V] (S : Finset J) (A : J → V) : Prop :=
  ∀ w : J → F, (∀ j ∉ S, w j = 0) → (∑ j, w j • A j) = 0 → w = 0

omit [Fintype D] in
/-- In a sum of contributions depending on separate choices, a rank
condition and injectivity suffice. Other columns may be completely
unrestricted. -/
theorem Independent.determined {A : J → V} {S : Finset J} (h : Independent F S A)
    (f : J → D → F) (hf : ∀ j ∈ S, Function.Injective (f j))
    (y : V) {t : Finset (J → D)} (ht : ∀ a ∈ t, ∑ j, f j (a j) • A j = y) :
    Determined S t := by
  intro a ha b hb he
  let w := fun j ↦ f j (a j) - f j (b j)
  have hz : w = 0 := by
    refine h w (fun j hj ↦ by simp [w, he j hj]) ?_
    simp only [w, sub_smul, sum_sub_distrib, ht a ha, ht b hb, sub_self]
  funext j
  by_cases hj : j ∈ S
  · exact hf j hj (sub_eq_zero.mp (congrFun hz j))
  exact he j hj

/-- A single nonzero returned symbol is injective for either of
the two actions on nonzero changes of scale. -/
theorem scale {z : F} (hz : z ≠ 0) :
    Function.Injective (fun a : Fˣ ↦ (a : F) * z) ∧
    Function.Injective (fun a : Fˣ ↦ ((a⁻¹ : Fˣ) : F) * z) := by
  constructor
  · exact fun _ _ he ↦ Units.ext (mul_right_cancel₀ hz he)
  · exact fun _ _ he ↦ inv_injective (Units.ext (mul_right_cancel₀ hz he))

variable [Nonempty D]

omit [Fintype J] in
/-- Avoid an entire list. Each member can use its own positions. -/
theorem choose [Finite J] {s : Finset X} (t : X → Finset (J → D)) (S : X → Finset J)
    (h : ∀ x ∈ s, Determined (S x) (t x)) {n : ℕ} (hn : ∀ x ∈ s, n ≤ (S x).card)
    (hs : s.card < Fintype.card D ^ n) : ∃ a : J → D, ∀ x ∈ s, a ∉ t x := by
  classical
  let := Fintype.ofFinite J
  have bound : (s.biUnion t).card * Fintype.card D ^ n ≤
      s.card * Fintype.card (J → D) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply le_trans (b := ∑ _x ∈ s, Fintype.card (J → D))
    · apply sum_le_sum
      intro x hx
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos
        (hn x hx))).trans (h x hx).count
    simp
  by_contra! hall
  have hu : s.biUnion t = univ := eq_univ_of_forall fun a ↦ mem_biUnion.mpr (hall a)
  rw [hu, card_univ, mul_comm] at bound
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hs Fintype.card_pos)) bound

omit [Fintype J] in
/-- The count is best possible even if the determining positions are
common to all events. -/
theorem sharp [Finite J] [Fintype X] (S : Finset J) :
    (∀ t : X → Finset (J → D), (∀ x, Determined S (t x)) →
      ∃ a : J → D, ∀ x, a ∉ t x) ↔ Fintype.card X < Fintype.card D ^ S.card := by
  classical
  refine ⟨?_, ?_⟩
  · intro h
    by_contra! hle
    have hc : Fintype.card (↥S → D) ≤ Fintype.card X := by
      rwa [Fintype.card_fun, Fintype.card_coe]
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let d := Function.invFun e
    have hd : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
    let := Fintype.ofFinite J
    let t : X → Finset (J → D) := fun x ↦ {a : J → D | ∀ j : ↥S, a j.val = d x j}
    have ht (x : X) : Determined S (t x) := by
      intro a ha b hb he
      funext j
      by_cases hj : j ∈ S
      · exact ((mem_filter.mp ha).2 ⟨j, hj⟩).trans ((mem_filter.mp hb).2 ⟨j, hj⟩).symm
      exact he j hj
    obtain ⟨a, ha⟩ := h t ht
    let b := fun j : ↥S ↦ a j.val
    exact ha (e b) (mem_filter.mpr ⟨mem_univ _, fun j ↦ by rw [hd]⟩)
  · intro h t ht
    obtain ⟨a, ha⟩ := choose (s := univ) t (fun _ ↦ S) (fun x _ ↦ ht x)
      (n := S.card) (fun _ _ ↦ le_rfl) (by rwa [card_univ])
    exact ⟨a, fun x ↦ ha x (mem_univ _)⟩

omit [Fintype J] in
/-- Fixed choices are made before the question. The second list may
depend on those choices and on the question. Its cardinality is bounded
per question with no factor for the number of questions. -/
theorem later [Finite J] {I Q Y : Type*} [Finite I]
    (s : Finset X) (t : X → Finset (J → D)) (S : X → Finset J)
    (u : (J → D) → Q → Finset Y) (v : (J → D) → Q → Y → Finset (I → D))
    (U : (J → D) → Q → Y → Finset I) {n m : ℕ}
    (ht : ∀ x ∈ s, Determined (S x) (t x)) (hS : ∀ x ∈ s, n ≤ (S x).card)
    (hs : s.card < Fintype.card D ^ n)
    (hv : ∀ a q, ∀ y ∈ u a q, Determined (U a q y) (v a q y))
    (hU : ∀ a q, ∀ y ∈ u a q, m ≤ (U a q y).card)
    (hu : ∀ a q, (u a q).card < Fintype.card D ^ m) :
    ∃ (a : J → D) (b : Q → I → D), (∀ x ∈ s, a ∉ t x) ∧
        ∀ q, ∀ y ∈ u a q, b q ∉ v a q y := by
  obtain ⟨a, ha⟩ := choose t S ht hS hs
  choose b hb using fun q ↦ choose (v a q) (U a q) (hv a q) (hU a q) (hu a q)
  exact ⟨a, b, ha, hb⟩

end

end Reliability.LoanChoice
