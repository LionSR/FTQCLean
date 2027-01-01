/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.AlternatingTriples
import FTQCLean.Binary.Tricolor.SumFreeBound

/-!
# Finite-length bound for binary lines with no mixed triples

Apply low-degree orthogonality to all letters of all lines
simultaneously. Each line contributes an alternating determinant.
The extra factor of three on the left is lost if one chooses
one ordering of the labels at each line before applying the
tri-colored sum-free bound.
-/

open Finset Module LinearCode

namespace F2

variable {I ρ : Type*} {f : I × Fin 3 → ρ → F2}

/-- A union of lines whose only additive triples are the six
permutations of each line's three nonzero points. -/
def LineMatching (f : I × Fin 3 → ρ → F2) : Prop :=
  ∀ i j k a b c, f (i, a) + f (j, b) = f (k, c) ↔
    i = j ∧ i = k ∧ (a ≠ b ∧ a ≠ c ∧ b ≠ c)

namespace LineMatching

open Tricolor Alternating

variable [Fintype I] [Fintype ρ] {a b c : ℕ}

theorem orthogonal (h : LineMatching f) (ht : Fintype.card ρ < a + b + c)
    {u v w : I × Fin 3 → F2} (hu : u ∈ (low f a).dual)
    (hv : v ∈ (low f b).dual) (hw : w ∈ (low f c).dual) :
    ∑ i, det (fun x => u (i, x)) (fun x => v (i, x)) (fun x => w (i, x)) = 0 := by
  classical
  have hh := orthogonal_add ht hu hv hw
  unfold LineMatching at h
  simp only [Fintype.sum_prod_type, h, ite_and, mul_ite, mul_zero, mul_one,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte] at hh
  simpa only [← det_sum, ite_and, mul_ite, mul_zero, mul_one, sum_ite_irrel,
    sum_const_zero] using hh

/-- The simultaneous bound for all three columns on every line,
with arbitrary degree cutoffs. -/
theorem volume_bound (h : LineMatching f) (ht : Fintype.card ρ < a + b + c) :
    3 * Fintype.card I ≤ (∑ d ∈ range a, (Fintype.card ρ).choose d) +
      (∑ d ∈ range b, (Fintype.card ρ).choose d) + ∑ d ∈ range c, (Fintype.card ρ).choose d := by
  have he := global_bound (low f a).dual (low f b).dual (low f c).dual
    fun _ hu _ hv _ hw => h.orthogonal ht hu hv hw
  have hz (t : ℕ) : 3 * Fintype.card I ≤
      finrank F2 (low f t).dual + ∑ d ∈ range t, (Fintype.card ρ).choose d := by
    have hj := (low f t).finrank_dual_add_finrank
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at hj
    exact hj.ge.trans (Nat.add_le_add_left (rank_low f t) _)
  have := hz a
  have := hz b
  have := hz c
  omega

end LineMatching

end F2
