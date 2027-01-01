/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.BoseArcs
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Conics and hyperovals: the arc bounds are sharp

The arc bounds of `FTQCLean.Classical.Algebraic.BoseArcs` are attained.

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
* **Codes** (`Arc.le_hammingNorm_code`, `Arc.finrank_code`). The words `(f · g_i)_i` of an arc
  `g` form a `[n, 3, n - 2]` MDS code: a nonzero functional vanishes at no three points of an arc.
  Hence `[q + 1, 3, q - 1]` codes exist over every `GF(q)` (`Arc.exists_mds_three`) and
  `[q + 2, 3, q]` codes over `GF(2^m)` (`Arc.exists_mds_three_of_char_two`).

## References

* B. Segre, *Ovals in a finite projective plane*, Canad. J. Math. 7 (1955).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 11, §5–7.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford (1998), §8.
-/

open Matrix Finset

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

/-! ### From arcs to MDS codes -/

section Code

variable {ι : Type*} [Fintype ι]

/-- The code of an arc: the words `(f · g_i)_i` for linear functionals `f`. -/
noncomputable def code (g : ι → Fin 3 → K) : LinearCode K ι :=
  LinearMap.range (Matrix.mulVecLin (Matrix.of g))

theorem eq_zero_of_card_lt [DecidableEq K] {g : ι → Fin 3 → K} (hg : IsArc g) {f : Fin 3 → K}
    (h : 2 < #(Finset.univ.filter fun i => g i ⬝ᵥ f = 0)) : f = 0 := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  refine eq_zero_of_three (x := g a) (y := g b) (z := g c) ?_ ?_ ?_ (hg a b c hab hbc hac)
  · rwa [dotProduct_comm]
  · rwa [dotProduct_comm]
  · rwa [dotProduct_comm]

/-- **The code of an arc is MDS:** its nonzero words have weight at least `n - 2`. -/
theorem le_hammingNorm_code [DecidableEq K] {g : ι → Fin 3 → K} (hg : IsArc g) {x : ι → K}
    (hx : x ∈ code g) (hx0 : x ≠ 0) : Fintype.card ι - 2 ≤ hammingNorm x := by
  classical
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hx
  have hf : f ≠ 0 := fun h => hx0 (by rw [h, map_zero])
  have hle : #(Finset.univ.filter fun i => g i ⬝ᵥ f = 0) ≤ 2 := by
    by_contra h
    exact hf (eq_zero_of_card_lt hg (by omega))
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun i => g i ⬝ᵥ f = 0
  rw [Finset.card_univ] at hsplit
  have : hammingNorm (Matrix.mulVecLin (Matrix.of g) f) =
      #(Finset.univ.filter fun i => ¬ g i ⬝ᵥ f = 0) := by
    simp only [hammingNorm, Matrix.mulVecLin_apply]
    rfl
  rw [this]
  omega

/-- **The code of an arc with at least three points has dimension `3`.** -/
theorem finrank_code {g : ι → Fin 3 → K} (hg : IsArc g) (h3 : 3 ≤ Fintype.card ι) :
    Module.finrank K (code g) = 3 := by
  classical
  have hinj : Function.Injective (Matrix.mulVecLin (Matrix.of g)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine eq_zero_of_card_lt hg ?_
    have : (Finset.univ.filter fun i => g i ⬝ᵥ f = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => by
        have := congrFun hf i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using this
    rw [this, Finset.card_univ]
    omega
  rw [code, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- **`[q + 2, 3, q]` MDS codes exist in characteristic `2`.** -/
theorem exists_mds_three_of_char_two [Fintype K] [DecidableEq K] (h2 : ringChar K = 2) :
    ∃ C : LinearCode K (Option (Option K)), Module.finrank K C = 3 ∧
      ∀ x ∈ C, x ≠ 0 → Fintype.card K ≤ hammingNorm x := by
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  refine ⟨code hyperoval, finrank_code (isArc_hyperoval h2) ?_, fun x hx hx0 => ?_⟩
  · simp only [Fintype.card_option]
    omega
  · have := le_hammingNorm_code (isArc_hyperoval h2) hx hx0
    simp only [Fintype.card_option] at this
    omega

/-- **`[q + 1, 3, q - 1]` MDS codes exist over every finite field.** -/
theorem exists_mds_three [Fintype K] [DecidableEq K] (hq : 2 ≤ Fintype.card K) :
    ∃ C : LinearCode K (Option K), Module.finrank K C = 3 ∧
      ∀ x ∈ C, x ≠ 0 → Fintype.card K - 1 ≤ hammingNorm x := by
  refine ⟨code conic, finrank_code isArc_conic ?_, fun x hx hx0 => ?_⟩
  · simp only [Fintype.card_option]
    omega
  · have := le_hammingNorm_code isArc_conic hx hx0
    simp only [Fintype.card_option] at this
    omega

end Code

end Arc
