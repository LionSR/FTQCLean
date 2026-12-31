/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# A finite incidence estimate for the comparison of two readings

Label a list by affine functions on the space of coefficients. Count the
coefficient vectors at which many functions take the same value away from
a distinguished label. The denominator depends on the maximum multiplicity
of any one of the other labels.
-/

open Matrix Finset

namespace Reliability.Letters

noncomputable section

variable {K ι X : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι]

/-- Evaluation of an affine label in the field. -/
def evaluate (v : ι → K) (a : (ι → K) × K) : K := v ⬝ᵥ a.1 + a.2

/-- A nonzero dot product equation holds on at most a reciprocal field fraction. -/
theorem affine_fibre (a : ι → K) (c : K) (ha : a ≠ 0) :
    #{v : ι → K | v ⬝ᵥ a = c} * Fintype.card K ≤ Fintype.card (ι → K) := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let s : Finset (ι → K) := {v : ι → K | v ⬝ᵥ a = c}
  change s.card * Fintype.card K ≤ _
  rw [← card_univ (α := K), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p ↦ p.1 + Pi.single i p.2)
    (fun _ _ ↦ mem_univ _) ?_
  rintro ⟨v,x⟩ hv ⟨w,y⟩ hw h
  have hv' : v ⬝ᵥ a = c := (mem_filter.mp (mem_product.mp hv).1).2
  have hw' : w ⬝ᵥ a = c := (mem_filter.mp (mem_product.mp hw).1).2
  change v + Pi.single i x = w + Pi.single i y at h
  have ht := congrArg (fun z ↦ z ⬝ᵥ a) h
  simp only [add_dotProduct, single_dotProduct, hv', hw', add_right_inj] at ht
  have he := mul_right_cancel₀ hi ht
  subst y
  exact Prod.ext (add_right_cancel h) rfl

/-- Two distinct labels agree at a fraction at most one over the field size. -/
theorem affine_collision (a b : (ι → K) × K) :
    (∑ v : ι → K, if a ≠ b ∧ evaluate v a = evaluate v b then 1 else 0) *
          Fintype.card K ≤ Fintype.card (ι → K) := by
  rw [← card_filter]
  by_cases h : a.1 = b.1
  · have hn (v : ι → K) : ¬ (a ≠ b ∧ evaluate v a = evaluate v b) := by
      rintro ⟨hne, he⟩
      unfold evaluate at he
      rw [h] at he
      exact hne (Prod.ext h (add_left_cancel he))
    simp [hn]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (affine_fibre (a.1 - b.1) (b.2 - a.2) (sub_ne_zero.mpr h))
  intro v hv
  have he := (mem_filter.mp hv).2.2
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rw [dotProduct_sub, sub_eq_sub_iff_add_eq_add, add_comm b.2]
  exact he

variable (s : Finset X) (p : X → (ι → K) × K) (a : (ι → K) × K)

/-- The number of ordered pairs with different labels and equal readings. -/
def collisions (v : ι → K) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, if p x ≠ p y ∧ evaluate v (p x) = evaluate v (p y) then 1 else 0

theorem collisions_sum :
    (∑ v, collisions s p v) * Fintype.card K ≤
      s.card * (s.card * Fintype.card (ι → K)) := by
  unfold collisions
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ _x ∈ s, s.card * Fintype.card (ι → K) := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [sum_comm, sum_mul]
      calc
        _ ≤ ∑ _y ∈ s, Fintype.card (ι → K) :=
          sum_le_sum fun y _ ↦ affine_collision (p x) (p y)
        _ = _ := by simp
    _ = _ := by simp

/-- A reading distinct from that of the designated label with at least
`h` occurrences. The label of a point in the list need not be distinct. -/
def exceptional (h : ℕ) (v : ι → K) : Prop :=
  ∃ b : K, b ≠ evaluate v a ∧ h ≤ #{x ∈ s | evaluate v (p x) = b}

variable {s p a}

omit [DecidableEq ι] [Fintype K] in
theorem collisions_lower {g h : ℕ}
    (hm : ∀ t, t ≠ a → #{x ∈ s | p x = t} ≤ g)
    {v : ι → K} (hv : exceptional s p a h v) :
    h * (h - g) ≤ collisions s p v := by
  obtain ⟨b, hb, hh⟩ := hv
  let t := {x ∈ s | evaluate v (p x) = b}
  have ht : t ⊆ s := filter_subset _ _
  have bound (x : X) (hx : x ∈ t) :
      h - g ≤ ∑ y ∈ s,
        if p x ≠ p y ∧ evaluate v (p x) = evaluate v (p y) then 1 else 0 := by
    have hex := (mem_filter.mp hx).2
    have hne : p x ≠ a := by
      intro he
      exact hb (hex.symm.trans (congrArg (evaluate v) he))
    rw [← card_filter]
    have low : h - g ≤ #{y ∈ t | ¬ p y = p x} := by
      have hu : #{y ∈ t | p y = p x} ≤ g :=
        (card_le_card (filter_subset_filter _ ht)).trans (hm _ hne)
      have hd := card_filter_add_card_filter_not (s := t) (fun y ↦ p y = p x)
      change h ≤ t.card at hh
      omega
    refine low.trans (card_le_card ?_)
    intro y hy
    obtain ⟨hyt, hym⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ht hyt, Ne.symm hym, hex.trans (mem_filter.mp hyt).2.symm⟩
  calc
    _ ≤ t.card * (h - g) := Nat.mul_le_mul_right _ hh
    _ = ∑ _x ∈ t, (h - g) := by simp
    _ ≤ ∑ x ∈ t, ∑ y ∈ s,
          if p x ≠ p y ∧ evaluate v (p x) = evaluate v (p y) then 1 else 0 :=
      sum_le_sum bound
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ Nat.zero_le _)

/-- Finite counting form of the comparison estimate. -/
theorem exceptional_count {g : ℕ}
    (hm : ∀ t, t ≠ a → #{x ∈ s | p x = t} ≤ g)
    (h : ℕ) (b : Finset (ι → K))
    (hb : ∀ v ∈ b, exceptional s p a h v) :
    b.card * (h * (h - g)) * Fintype.card K ≤
      s.card * (s.card * Fintype.card (ι → K)) := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (collisions_sum s p)
  calc
    _ = ∑ _v ∈ b, h * (h - g) := by simp
    _ ≤ ∑ v ∈ b, collisions s p v :=
      sum_le_sum fun v hv ↦ collisions_lower hm (hb v hv)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

end

end Reliability.Letters
