/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BoseArcs
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Conics and hyperovals: the arc bounds are sharp

The arc bounds of `FTQCLean.Classical.BoseArcs` are attained.

* **Conics** (`Arc.isArc_conic`). Over any field the points `(1, t, t²)` of the conic `y² = xz`,
  together with its point at infinity `(0, 0, 1)`, form an arc: the scalar triple product of
  three affine points is the Vandermonde determinant `(t - s)(u - s)(u - t)`, and with the point
  at infinity it is `t - s`. Over `GF(q)` this is a `(q + 1)`-arc, so Bose's bound
  `Arc.card_le_of_odd` is sharp for odd `q`.
* **Hyperovals** (`Arc.isArc_hyperoval`). In characteristic `2` the *nucleus* `(0, 1, 0)` can be
  added: with two conic points it gives `±(s² - t²) = ±(s - t)²` or `±1`. Over `GF(2^m)` this is
  a `(q + 2)`-arc, so `Arc.card_le` is sharp for even `q`
  (`Arc.exists_arc_card_eq_add_two`). Equivalently, the `[q + 2, 3, q]` MDS codes exist for even
  `q`, while for odd `q` the longest have length `q + 1`.

## References

* B. Segre, *Ovals in a finite projective plane*, Canad. J. Math. 7 (1955).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 11, §5–7.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford (1998), §8.
-/

open Matrix

namespace Arc

universe u

variable {K : Type u} [Field K]

/-- The points of the conic `y² = xz`: `(1, t, t²)` and the point at infinity `(0, 0, 1)`. -/
def conic : Option K → Fin 3 → K
  | some t => ![1, t, t ^ 2]
  | none => ![0, 0, 1]

/-- The conic together with its nucleus `(0, 1, 0)`. -/
def hyperoval : Option (Option K) → Fin 3 → K
  | some p => conic p
  | none => ![0, 1, 0]

theorem triple_conic (s t u : K) :
    conic (some s) ⬝ᵥ conic (some t) ⨯₃ conic (some u) = (t - s) * (u - s) * (u - t) := by
  simp only [conic, cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

theorem triple_inf (s t : K) : conic none ⬝ᵥ conic (some s) ⨯₃ conic (some t) = t - s := by
  simp only [conic, cross_apply, dotProduct, Fin.sum_univ_three]
  simp

/-- Move the third vector of a triple product to the front. -/
theorem triple_rotate (u v w : Fin 3 → K) : u ⬝ᵥ v ⨯₃ w = w ⬝ᵥ u ⨯₃ v := by
  rw [triple_product_permutation, triple_product_permutation]

/-- **The conic is an arc.** -/
theorem isArc_conic : IsArc (conic (K := K)) := by
  intro i j k hij hjk hik
  rcases i with _ | s <;> rcases j with _ | t <;> rcases k with _ | u
  · exact absurd rfl hij
  · exact absurd rfl hij
  · exact absurd rfl hik
  · rw [triple_inf]
    exact sub_ne_zero.2 fun h => hjk (by rw [h])
  · exact absurd rfl hjk
  · rw [triple_product_permutation, triple_inf]
    exact sub_ne_zero.2 fun h => hik (by rw [h])
  · rw [triple_rotate, triple_inf]
    exact sub_ne_zero.2 fun h => hij (by rw [h])
  · rw [triple_conic]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine sub_ne_zero.2 fun h => ?_
    · exact hij (by rw [h])
    · exact hik (by rw [h])
    · exact hjk (by rw [h])

/-- The nucleus `(0, 1, 0)` together with two points of the conic, in characteristic `2`. -/
theorem triple_nucleus (h2 : ringChar K = 2) {p p' : Option K} (hpp : p ≠ p') :
    hyperoval none ⬝ᵥ conic p ⨯₃ conic p' ≠ 0 := by
  have : CharP K 2 := ringChar.of_eq h2
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rcases p with _ | s <;> rcases p' with _ | t
  · exact absurd rfl hpp
  · simp [hyperoval, conic, cross_apply, dotProduct, Fin.sum_univ_three]
  · simp [hyperoval, conic, cross_apply, dotProduct, Fin.sum_univ_three]
  · have hst : s - t ≠ 0 := sub_ne_zero.2 fun h => hpp (by rw [h])
    have : hyperoval none ⬝ᵥ conic (some s) ⨯₃ conic (some t) = (s - t) ^ 2 := by
      simp only [hyperoval, conic, cross_apply, dotProduct, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_one, zero_add, add_zero]
      linear_combination (s * t - t ^ 2) * htwo
    rw [this]
    exact pow_ne_zero 2 hst

/-- **In characteristic `2` the conic with its nucleus is an arc** (a hyperoval). -/
theorem isArc_hyperoval (h2 : ringChar K = 2) : IsArc (hyperoval (K := K)) := by
  intro i j k hij hjk hik
  rcases i with _ | p <;> rcases j with _ | p' <;> rcases k with _ | p''
  · exact absurd rfl hij
  · exact absurd rfl hij
  · exact absurd rfl hik
  · exact triple_nucleus h2 fun h => hjk (by rw [h])
  · exact absurd rfl hjk
  · rw [triple_product_permutation (hyperoval (some p))]
    exact triple_nucleus h2 fun h => hik (by rw [h])
  · rw [triple_rotate (hyperoval (some p))]
    exact triple_nucleus h2 fun h => hij (by rw [h])
  · exact isArc_conic p p' p'' (fun h => hij (by rw [h])) (fun h => hjk (by rw [h]))
      (fun h => hik (by rw [h]))

/-- **Bose's bound is sharp:** over a finite field the conic is a `(q + 1)`-arc. -/
theorem exists_arc_card_eq_add_one [Fintype K] :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → Fin 3 → K), IsArc g ∧
      Fintype.card ι = Fintype.card K + 1 :=
  ⟨Option K, inferInstance, conic, isArc_conic, Fintype.card_option⟩

/-- **The `q + 2` bound is sharp in characteristic `2`:** the hyperoval is a `(q + 2)`-arc. -/
theorem exists_arc_card_eq_add_two [Fintype K] (h2 : ringChar K = 2) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → Fin 3 → K), IsArc g ∧
      Fintype.card ι = Fintype.card K + 2 :=
  ⟨Option (Option K), inferInstance, hyperoval, isArc_hyperoval h2, by
    simp only [Fintype.card_option]⟩

end Arc
