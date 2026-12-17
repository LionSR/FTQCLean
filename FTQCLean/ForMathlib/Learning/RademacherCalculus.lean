/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Khintchine

/-!
# Structural properties of Rademacher averages

For a finite nonempty index set `A` and vectors `t : A → ℝⁿ`, write
`R(t) = ∑_ε max_{a ∈ A} ∑ᵢ εᵢ tₐ i` (an unnormalized Rademacher average; the signs
`εᵢ = ±1` are encoded by `x : Fin n → Bool`).

* `RadCalc.rad_add`: `R(t + s) ≤ R(t) + R(s)` for the Minkowski sum of two classes.
* `RadCalc.rad_smul`: `R(c t) = c R(t)` for `c ≥ 0`.
* `RadCalc.rad_neg`: `R(-t) = R(t)`, by the symmetry of the signs; so
  `RadCalc.rad_smul_abs`: `R(c t) = |c| R(t)`.
* `RadCalc.rad_shift`: shifting every vector by a fixed `v` does not change `R`.
* `RadCalc.rad_conv` (**convex hulls**): replacing the class by any finite set of convex
  combinations of its members does not increase `R`. This is the key step of the margin
  bounds for boosting and voting classifiers.

## References

* P. Bartlett, S. Mendelson, *Rademacher and Gaussian complexities: risk bounds and structural
  results*, J. Mach. Learn. Res. 3 (2002), Theorem 12.
* R. Schapire, Y. Freund, P. Bartlett, W. S. Lee, *Boosting the margin*, Ann. Statist. 26 (1998).
-/

open Finset Khintchine

namespace RadCalc

variable {n : ℕ} {ι κ : Type*}

/-- The (unnormalized) Rademacher average of the class `t` indexed by `A`. -/
noncomputable def R (A : Finset ι) (hA : A.Nonempty) (t : ι → Fin n → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, A.sup' hA fun a => ∑ i, sgn (x i) * t a i

variable {A : Finset ι} (hA : A.Nonempty)

/-- **Subadditivity** over the Minkowski sum. -/
theorem rad_add {B : Finset κ} (hB : B.Nonempty) (t : ι → Fin n → ℝ) (s : κ → Fin n → ℝ) :
    R (A ×ˢ B) (hA.product hB) (fun p i => t p.1 i + s p.2 i) ≤ R A hA t + R B hB s := by
  unfold R
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => sup'_le _ _ fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  have e : ∑ i, sgn (x i) * (t p.1 i + s p.2 i) =
      ∑ i, sgn (x i) * t p.1 i + ∑ i, sgn (x i) * s p.2 i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact add_le_add (le_sup' (fun a => ∑ i, sgn (x i) * t a i) h1)
    (le_sup' (fun b => ∑ i, sgn (x i) * s b i) h2)

/-- **Positive homogeneity.** -/
theorem rad_smul (t : ι → Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    R A hA (fun a i => c * t a i) = c * R A hA t := by
  unfold R
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [apply_sup'_eq_sup'_comp hA (fun y => c * y) (fun y z => mul_max_of_nonneg y z hc)]
  congr 1
  funext a
  simp only [Function.comp, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Flip all signs. -/
def flip (x : Fin n → Bool) : Fin n → Bool := fun i => !x i

theorem flip_flip (x : Fin n → Bool) : flip (flip x) = x := by funext i; simp [flip]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sum_flip {M : Type*} [AddCommMonoid M] (F : (Fin n → Bool) → M) :
    ∑ x, F (flip x) = ∑ x, F x :=
  Equiv.sum_comp (Function.Involutive.toPerm _ flip_flip) F

/-- **Symmetry.** -/
theorem rad_neg (t : ι → Fin n → ℝ) : R A hA (fun a i => -t a i) = R A hA t := by
  unfold R
  rw [← sum_flip]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  funext a
  exact sum_congr rfl fun i _ => by simp only [flip, sgn_not]; ring

/-- **Homogeneity.** -/
theorem rad_smul_abs (t : ι → Fin n → ℝ) (c : ℝ) :
    R A hA (fun a i => c * t a i) = |c| * R A hA t := by
  rcases le_total 0 c with hc | hc
  · rw [rad_smul hA t hc, abs_of_nonneg hc]
  · rw [abs_of_nonpos hc, ← rad_smul hA t (neg_nonneg.2 hc), ← rad_neg hA]
    congr 1
    funext a i
    ring

/-- Rademacher sums of a fixed vector average to zero. -/
theorem sum_sgn (v : Fin n → ℝ) : ∑ x : Fin n → Bool, ∑ i, sgn (x i) * v i = 0 := by
  have h := sum_flip (fun x : Fin n → Bool => ∑ i, sgn (x i) * v i)
  simp only [flip, sgn_not, neg_mul, sum_neg_distrib] at h
  linarith

/-- **Shift invariance.** -/
theorem rad_shift (t : ι → Fin n → ℝ) (v : Fin n → ℝ) :
    R A hA (fun a i => t a i + v i) = R A hA t := by
  unfold R
  have e : ∀ x : Fin n → Bool, (A.sup' hA fun a => ∑ i, sgn (x i) * (t a i + v i)) =
      (A.sup' hA fun a => ∑ i, sgn (x i) * t a i) + ∑ i, sgn (x i) * v i := by
    intro x
    rw [apply_sup'_eq_sup'_comp hA (fun y => y + ∑ i, sgn (x i) * v i)
      (fun y z => (max_add_add_right y z _).symm)]
    congr 1
    funext a
    simp only [Function.comp, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl fun x _ => e x, sum_add_distrib, sum_sgn, add_zero]

/-- **Convex hulls do not increase the Rademacher average.** -/
theorem rad_conv (t : ι → Fin n → ℝ) (Λ : Finset (ι → ℝ)) (hΛ : Λ.Nonempty)
    (hpos : ∀ l ∈ Λ, ∀ a ∈ A, 0 ≤ l a) (hsum : ∀ l ∈ Λ, ∑ a ∈ A, l a = 1) :
    R Λ hΛ (fun l i => ∑ a ∈ A, l a * t a i) ≤ R A hA t := by
  unfold R
  refine sum_le_sum fun x _ => sup'_le _ _ fun l hl => ?_
  set M := A.sup' hA fun a => ∑ i, sgn (x i) * t a i
  have e : ∑ i, sgn (x i) * ∑ a ∈ A, l a * t a i = ∑ a ∈ A, l a * ∑ i, sgn (x i) * t a i := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  rw [e]
  calc ∑ a ∈ A, l a * ∑ i, sgn (x i) * t a i ≤ ∑ a ∈ A, l a * M :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
          (le_sup' (fun a => ∑ i, sgn (x i) * t a i) ha) (hpos l hl a ha)
    _ = M := by rw [← sum_mul, hsum l hl, one_mul]

end RadCalc
