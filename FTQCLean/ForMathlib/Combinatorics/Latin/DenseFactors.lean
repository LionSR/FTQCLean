/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.BipartiteEdgeColoring
import FTQCLean.ForMathlib.Combinatorics.MandatoryQuotas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Splitting a dense bipartite graph at prescribed degrees

New sufficient condition. On two sides of size `n`, prescribe a
balanced degree sequence for a subgraph. Whenever all prescribed
degrees and all residual degrees are at least `n/4`, a subgraph
with exactly those degrees exists. We assign every edge to one
endpoint by Hall's theorem. For the smaller of a vertex set and
its complement the product bound on the number of internal edges
already guarantees the required inequality.
-/

open Finset

namespace BipartiteEdgeColoring

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

private def incident (P : Finset (L × R)) : L ⊕ R → Finset (L × R) :=
  Sum.elim (fun x => P.filter (·.1 = x)) (fun y => P.filter (·.2 = y))

private def within (P : Finset (L × R)) (X : Finset (L ⊕ R)) :=
  P.filter fun e => Sum.inl e.1 ∈ X ∧ Sum.inr e.2 ∈ X

private theorem incident_sum (P : Finset (L × R)) (X : Finset (L ⊕ R)) :
    ∑ v ∈ X, #(incident P v) = #(X.biUnion (incident P)) + #(within P X) := by
  let A := P.filter fun e => e.1 ∈ X.toLeft
  let B := P.filter fun e => e.2 ∈ X.toRight
  have h₁ : A ∪ B = X.biUnion (incident P) := by
    ext e
    simp only [A, B, mem_union, mem_filter, mem_toLeft, mem_toRight, mem_biUnion]
    constructor
    · rintro (⟨he, hx⟩ | ⟨he, hy⟩)
      · exact ⟨_, hx, mem_filter.mpr ⟨he, rfl⟩⟩
      exact ⟨_, hy, mem_filter.mpr ⟨he, rfl⟩⟩
    rintro ⟨x | y, hx, hv⟩
    · obtain ⟨he, rfl⟩ := mem_filter.mp hv
      exact Or.inl ⟨he, hx⟩
    obtain ⟨he, rfl⟩ := mem_filter.mp hv
    exact Or.inr ⟨he, hx⟩
  have h₂ : A ∩ B = within P X := by
    ext
    simp [A, B, within, and_assoc, and_left_comm]
  rw [← h₁, ← h₂, card_union_add_card_inter]
  conv_lhs => rw [← toLeft_disjSum_toRight (u := X), sum_disjSum]
  exact congrArg₂ (· + ·) (sum_card_fiberwise_eq_card_filter P X.toLeft Prod.fst)
    (sum_card_fiberwise_eq_card_filter P X.toRight Prod.snd)

private theorem four_product (a b : ℕ) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  rcases le_total a b with h | h
  · nlinarith [Nat.mul_le_mul_right (b - a) h, Nat.sub_add_cancel h]
  nlinarith [Nat.mul_le_mul_right (a - b) h, Nat.sub_add_cancel h]

private theorem internal_bound {n : ℕ} {p : L ⊕ R → ℕ} (P : Finset (L × R))
    (hp : ∀ v, n ≤ 4 * p v) (X : Finset (L ⊕ R)) (hx : #X ≤ n) :
    #(within P X) ≤ ∑ v ∈ X, p v := by
  have hi : within P X ⊆ X.toLeft ×ˢ X.toRight := fun _ he =>
    mem_product.mpr ⟨mem_toLeft.mpr (mem_filter.mp he).2.1, mem_toRight.mpr (mem_filter.mp he).2.2⟩
  have hu := card_le_card hi
  rw [card_product] at hu
  have hm := four_product #X.toLeft #X.toRight
  rw [card_toLeft_add_card_toRight] at hm
  have hv : #X * n ≤ 4 * ∑ v ∈ X, p v := by
    rw [mul_sum]
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
      (sum_le_sum (s := X) fun v _ => hp v)
  have := Nat.mul_le_mul_left #X hx
  omega

variable [Fintype L] [Fintype R]

private theorem orientation {n : ℕ} (P : Finset (L × R)) (p q : L ⊕ R → ℕ)
    (hn : Fintype.card L + Fintype.card R ≤ 2 * n)
    (hp : ∀ v, n ≤ 4 * p v) (hq : ∀ v, n ≤ 4 * q v)
    (hd : ∀ v, #(incident P v) = p v + q v) (ht : ∑ v, p v = #P) :
    ∃ U : L ⊕ R → Finset (L × R), (∀ v, U v ⊆ incident P v) ∧ (∀ v, #(U v) = p v) ∧
      (∀ e j k, e ∈ U j → e ∈ U k → j = k) ∧ P = univ.biUnion U := by
  have hall (X : Finset (L ⊕ R)) : ∑ v ∈ X, p v ≤ #(X.biUnion (incident P)) := by
    rcases le_total #X n with hx | hx
    · have hh := incident_sum P X
      simp only [hd, sum_add_distrib] at hh
      have := internal_bound P hq X hx
      omega
    have hxc : #Xᶜ ≤ n := by rw [card_compl, Fintype.card_sum]; omega
    have hh : P \ X.biUnion (incident P) ⊆ within P Xᶜ := by
      intro e he
      obtain ⟨he, ho⟩ := mem_sdiff.mp he
      refine mem_filter.mpr ⟨he, mem_compl.mpr fun h => ho ?_, mem_compl.mpr fun h => ho ?_⟩
      · exact mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨he, rfl⟩⟩
      exact mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨he, rfl⟩⟩
    have hsub : X.biUnion (incident P) ⊆ P := by
      intro e he
      obtain ⟨v | v, _, h⟩ := mem_biUnion.mp he <;> exact (mem_filter.mp h).1
    have hw := (card_le_card hh).trans (internal_bound P hp _ hxc)
    have := card_sdiff_add_card_eq_card hsub
    have := sum_add_sum_compl X p
    omega
  obtain ⟨U, hu, hc, hi, _⟩ := exists_quota_cover (incident P) p ∅ hall (by simp)
  refine ⟨U, hu, hc, hi, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro e he
    obtain ⟨v | v, _, h⟩ := mem_biUnion.mp he <;> exact (mem_filter.mp (hu _ h)).1
  rw [card_biUnion (t := U) (fun v _ w _ h =>
    disjoint_left.mpr fun _ he hf => h (hi _ _ _ he hf))]
  simp only [hc, ht, le_refl]

omit [Fintype L] [Fintype R] in
theorem degL_sdiff {P Q : Finset (L × R)} (h : Q ⊆ P) (x : L) :
    degL (P \ Q) x + degL Q x = degL P x := by
  unfold degL
  rw [show (P \ Q).filter (·.1 = x) = P.filter (·.1 = x) \ Q.filter (·.1 = x) by
    ext; simp; tauto]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

omit [Fintype L] [Fintype R] in
theorem degR_sdiff {P Q : Finset (L × R)} (h : Q ⊆ P) (y : R) :
    degR (P \ Q) y + degR Q y = degR P y := by
  unfold degR
  rw [show (P \ Q).filter (·.2 = y) = P.filter (·.2 = y) \ Q.filter (·.2 = y) by
    ext; simp; tauto]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

omit [Fintype R] [DecidableEq R] in
theorem sum_degL (P : Finset (L × R)) : ∑ x, degL P x = #P := by
  simpa [degL] using sum_card_fiberwise_eq_card_filter P univ Prod.fst

omit [Fintype L] [DecidableEq L] in
theorem sum_degR (P : Finset (L × R)) : ∑ y, degR P y = #P := by
  simpa [degR] using sum_card_fiberwise_eq_card_filter P univ Prod.snd

/-- **Prescribed dense factors.** The parameter `n` bounds the
average size of the two parts. No regularity assumption on the
input graph or the degree requirements is needed. -/
theorem exists_dense_factor {n : ℕ} (P : Finset (L × R)) (a : L → ℕ) (b : R → ℕ)
    (hn : Fintype.card L + Fintype.card R ≤ 2 * n) (he : ∑ x, a x = ∑ y, b y)
    (ha : ∀ x, n ≤ 4 * a x ∧ 4 * a x + n ≤ 4 * degL P x)
    (hb : ∀ y, n ≤ 4 * b y ∧ 4 * b y + n ≤ 4 * degR P y) :
    ∃ Q ⊆ P, (∀ x, degL Q x = a x) ∧ ∀ y, degR Q y = b y := by
  let p := Sum.elim a (fun y => degR P y - b y)
  let q := Sum.elim (fun x => degL P x - a x) b
  have hp : ∀ v, n ≤ 4 * p v := by
    rintro (x | y)
    · exact (ha x).1
    change n ≤ 4 * (degR P y - b y)
    have := hb y
    omega
  have hq : ∀ v, n ≤ 4 * q v := by
    rintro (x | y)
    · change n ≤ 4 * (degL P x - a x)
      have := ha x
      omega
    exact (hb y).1
  have hd : ∀ v, #(incident P v) = p v + q v := by
    rintro (x | y)
    · change degL P x = a x + (degL P x - a x)
      have := ha x
      omega
    change degR P y = degR P y - b y + b y
    have := hb y
    omega
  have ht : ∑ v, p v = #P := by
    rw [Fintype.sum_sum_type]
    change ∑ x, a x + ∑ y, (degR P y - b y) = #P
    rw [he, ← sum_add_distrib, ← sum_degR]
    exact sum_congr rfl fun y _ => by have := hb y; omega
  obtain ⟨U, hu, hc, hi, heq⟩ := orientation P p q hn hp hq hd ht
  let Q := P.filter fun e => e ∈ U (.inl e.1)
  have hQ : Q ⊆ P := filter_subset _ _
  refine ⟨Q, hQ, fun x => ?_, fun y => ?_⟩
  · have hf : Q.filter (·.1 = x) = U (.inl x) := by
      ext e
      constructor
      · intro h
        obtain ⟨h0, rfl⟩ := mem_filter.mp h
        exact (mem_filter.mp h0).2
      intro h
      obtain ⟨hh, rfl⟩ := mem_filter.mp (hu _ h)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh, h⟩, rfl⟩
    rw [degL, hf, hc]
    rfl
  have hf : (P \ Q).filter (·.2 = y) = U (.inr y) := by
    ext e
    constructor
    · intro h
      obtain ⟨h0, rfl⟩ := mem_filter.mp h
      obtain ⟨hh, ho⟩ := mem_sdiff.mp h0
      obtain ⟨x | z, _, hm⟩ := mem_biUnion.mp (heq ▸ hh : e ∈ univ.biUnion U)
      · obtain ⟨_, rfl⟩ := mem_filter.mp (hu _ hm)
        exact (ho (mem_filter.mpr ⟨hh, hm⟩)).elim
      obtain ⟨_, rfl⟩ := mem_filter.mp (hu _ hm)
      exact hm
    intro h
    obtain ⟨hh, rfl⟩ := mem_filter.mp (hu _ h)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hh, fun he => ?_⟩, rfl⟩
    have := hi _ _ _ (mem_filter.mp he).2 h
    contradiction
  have hm := degR_sdiff hQ y
  rw [show degR (P \ Q) y = degR P y - b y from (congrArg card hf).trans (hc _)] at hm
  have := hb y
  omega

end BipartiteEdgeColoring
