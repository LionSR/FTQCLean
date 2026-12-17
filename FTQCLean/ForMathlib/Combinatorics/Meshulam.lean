/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Meshulam's theorem: cap sets in `𝔽₃^d` have density `O(1/d)`

A *cap set* `A ⊆ 𝔽₃^d` has no nontrivial solution of `x + y + z = 0` (no three-term progression).
Meshulam's theorem (Roth's density increment argument in `𝔽₃^d`) gives `|A| ≤ 4 · 3^d / d`.

The Fourier analysis is done with real numbers only. With `c(t) = Re ω^t` (`ω = e^{2πi/3}`) set
`Q(ξ) = ∑_{x,y ∈ A} c(ξ·(x-y)) = |Â(ξ)|²` and `C(ξ) = ∑_{x,y,z ∈ A} c(ξ·(x+y+z)) = Re Â(ξ)³`.

* Orthogonality (`sum_c`) gives `∑_ξ Q = 3^d |A|` and, for a cap set, `∑_ξ C = 3^d |A|`, while
  `Q(0) = |A|²`, `C(0) = |A|³`.
* `C(ξ)² ≤ Q(ξ)³` (`C_sq_le`, the polynomial identity behind `|Re z³| ≤ |z|³`).
* If `|A|² ≥ 2·3^d`, some `ξ ≠ 0` has `Q(ξ) ≥ (α|A|/2)²` (`exists_large`), and then some coset of
  the hyperplane `ξ^⊥` meets `A` with density `≥ α + α²/3` (`exists_increment`).
* The coset part is a cap set in dimension `d - 1` (`restrict`); induction on `d` with the
  potential `d ≤ 4/α` finishes the proof.

## Main results

* `Meshulam.meshulam`: `d |A| ≤ 4 · 3^d` for a cap set `A ⊆ 𝔽₃^d`.
* `Meshulam.card_le_of_capFree`: `|A| ≤ 4 · 3^d / d`.
-/

open Finset Module

namespace Meshulam

variable {d : ℕ}

lemma zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  match t with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

lemma three_mul (t : ZMod 3) : t + t + t = 0 := by
  rcases zmod3_cases t with rfl | rfl | rfl <;> rfl

/-- The real part of the character `t ↦ ω^t` of `ℤ/3`, `ω = e^{2πi/3}`. -/
noncomputable def c (t : ZMod 3) : ℝ := if t = 0 then 1 else -1 / 2

lemma c_zero : c 0 = 1 := by simp [c]
lemma c_one : c 1 = -1 / 2 := by simp [c, show (1 : ZMod 3) ≠ 0 by decide]
lemma c_two : c 2 = -1 / 2 := by simp [c, show (2 : ZMod 3) ≠ 0 by decide]

lemma c_sum (u : ZMod 3) : c u + c (u + 1) + c (u + 2) = 0 := by
  rcases zmod3_cases u with rfl | rfl | rfl
  · rw [zero_add, zero_add, c_zero, c_one, c_two]; norm_num
  · rw [show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) + 2 = 0 from rfl, c_zero, c_one,
      c_two]; norm_num
  · rw [show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) + 2 = 1 from rfl, c_zero, c_one,
      c_two]; norm_num

lemma card_univ : (#(univ : Finset (Fin d → ZMod 3)) : ℝ) = 3 ^ d := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl

/-- Orthogonality: `∑_ξ c(ξ · s) = 3^d [s = 0]`. -/
lemma sum_c (s : Fin d → ZMod 3) :
    ∑ ξ : Fin d → ZMod 3, c (ξ ⬝ᵥ s) = if s = 0 then 3 ^ d else 0 := by
  split_ifs with hs
  · subst hs; simp only [dotProduct_zero, c_zero, sum_const, nsmul_eq_mul, mul_one]
    exact card_univ
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra h; push Not at h; exact hs (funext h)
    set e : Fin d → ZMod 3 := Pi.single i (s i)⁻¹
    have he : ∀ ξ : Fin d → ZMod 3, (ξ + e) ⬝ᵥ s = ξ ⬝ᵥ s + 1 := by
      intro ξ
      rw [add_dotProduct, single_dotProduct, inv_mul_cancel₀ hi]
    have h1 : ∑ ξ : Fin d → ZMod 3, c (ξ ⬝ᵥ s) = ∑ ξ : Fin d → ZMod 3, c (ξ ⬝ᵥ s + 1) :=
      (Fintype.sum_equiv (Equiv.addRight e) (fun ξ => c ((ξ + e) ⬝ᵥ s)) (fun ξ => c (ξ ⬝ᵥ s))
        (fun ξ => rfl)).symm.trans (by simp_rw [he])
    have h2 : ∑ ξ : Fin d → ZMod 3, c (ξ ⬝ᵥ s) = ∑ ξ : Fin d → ZMod 3, c (ξ ⬝ᵥ s + 2) := by
      have : ∀ ξ : Fin d → ZMod 3, (ξ + e + e) ⬝ᵥ s = ξ ⬝ᵥ s + 2 := by
        intro ξ; rw [he, he, add_assoc]; rfl
      exact (Fintype.sum_equiv ((Equiv.addRight e).trans (Equiv.addRight e))
        (fun ξ => c ((ξ + e + e) ⬝ᵥ s)) (fun ξ => c (ξ ⬝ᵥ s)) (fun ξ => rfl)).symm.trans
        (by simp_rw [this])
    have h3 : ∑ ξ : Fin d → ZMod 3, (c (ξ ⬝ᵥ s) + c (ξ ⬝ᵥ s + 1) + c (ξ ⬝ᵥ s + 2)) = 0 := by
      simp_rw [c_sum]; exact sum_const_zero
    rw [sum_add_distrib, sum_add_distrib] at h3
    linarith

/-- `A` contains no nontrivial solution of `x + y + z = 0` (a *cap set*). -/
def CapFree (A : Finset (Fin d → ZMod 3)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ x = z

lemma vec_three (v : Fin d → ZMod 3) : v + v + v = 0 := funext fun i => three_mul (v i)

/-- The energy-type sum `Q(ξ) = |Â(ξ)|²`. -/
noncomputable def Q (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, c (ξ ⬝ᵥ (x - y))

/-- The cubic sum `C(ξ) = Re Â(ξ)³`. -/
noncomputable def C (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, c (ξ ⬝ᵥ (x + y + z))

lemma Q_zero (A : Finset (Fin d → ZMod 3)) : Q A 0 = #A ^ 2 := by
  simp [Q, c_zero, sq]

lemma C_zero (A : Finset (Fin d → ZMod 3)) : C A 0 = #A ^ 3 := by
  simp [C, c_zero, pow_succ]; ring

lemma sum_Q (A : Finset (Fin d → ZMod 3)) : ∑ ξ, Q A ξ = 3 ^ d * #A := by
  calc ∑ ξ, Q A ξ = ∑ x ∈ A, ∑ y ∈ A, ∑ ξ : Fin d → ZMod 3, c (ξ ⬝ᵥ (x - y)) := by
        simp only [Q]
        rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ x ∈ A, ∑ y ∈ A, if x = y then (3 : ℝ) ^ d else 0 := by
        simp_rw [sum_c, sub_eq_zero]
    _ = 3 ^ d * #A := by
        rw [sum_congr rfl fun x hx => (show (∑ y ∈ A, if x = y then (3 : ℝ) ^ d else 0) = 3 ^ d by
          rw [sum_ite_eq, ite_eq_left hx]), sum_const, nsmul_eq_mul, mul_comm]

lemma sum_C {A : Finset (Fin d → ZMod 3)} (hA : CapFree A) : ∑ ξ, C A ξ = 3 ^ d * #A := by
  calc ∑ ξ, C A ξ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ ξ : Fin d → ZMod 3, c (ξ ⬝ᵥ (x + y + z)) := by
        simp only [C]
        rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
    _ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if x + y + z = 0 then (3 : ℝ) ^ d else 0 := by
        simp_rw [sum_c]
    _ = ∑ x ∈ A, (3 : ℝ) ^ d := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_eq_single x]
        · rw [sum_eq_single x]
          · rw [ite_eq_left (vec_three x)]
          · intro z hz hzx; refine ite_eq_right fun h => ?_; exact hzx (hA x hx x hx z hz h).2.symm
          · intro h; exact absurd hx h
        · intro y hy hyx
          refine sum_eq_zero fun z hz => ?_
          refine ite_eq_right fun h => ?_; exact hyx (hA x hx y hy z hz h).1.symm
        · intro h; exact absurd hx h
    _ = 3 ^ d * #A := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The hyperplane counts `a_j(ξ) = #{x ∈ A : ξ · x = j}`. -/
noncomputable def a (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) (j : ZMod 3) : ℝ :=
  #{x ∈ A | ξ ⬝ᵥ x = j}

lemma sum_by_value (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) (g : ZMod 3 → ℝ) :
    ∑ x ∈ A, g (ξ ⬝ᵥ x) = ∑ j, a A ξ j * g j := by
  rw [← sum_fiberwise A (fun x => ξ ⬝ᵥ x) (fun x => g (ξ ⬝ᵥ x))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2, sum_const, nsmul_eq_mul, a]

lemma univ_zmod3 : (univ : Finset (ZMod 3)) = {0, 1, 2} := rfl

lemma sum3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := by
  rw [univ_zmod3, sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

lemma sum_a (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) : ∑ j, a A ξ j = #A := by
  have := sum_by_value A ξ (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at this
  rw [← this]

lemma Q_eq (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) :
    Q A ξ = ∑ i, ∑ j, a A ξ i * a A ξ j * c (i - j) := by
  simp only [Q, dotProduct_sub]
  rw [sum_congr rfl fun x _ => sum_by_value A ξ (fun t => c (ξ ⬝ᵥ x - t))]
  rw [sum_comm, ← sum_congr rfl fun j _ => (sum_by_value A ξ (fun t => a A ξ j * c (t - j))).symm]
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma C_eq (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) :
    C A ξ = ∑ i, ∑ j, ∑ k, a A ξ i * a A ξ j * a A ξ k * c (i + j + k) := by
  simp only [C, dotProduct_add]
  have h1 : ∀ x y, ∑ z ∈ A, c (ξ ⬝ᵥ x + ξ ⬝ᵥ y + ξ ⬝ᵥ z) =
      ∑ k, a A ξ k * c (ξ ⬝ᵥ x + ξ ⬝ᵥ y + k) := fun x y =>
    sum_by_value A ξ (fun t => c (ξ ⬝ᵥ x + ξ ⬝ᵥ y + t))
  simp_rw [h1]
  have h2 : ∀ x, ∑ y ∈ A, ∑ k, a A ξ k * c (ξ ⬝ᵥ x + ξ ⬝ᵥ y + k) =
      ∑ j, a A ξ j * ∑ k, a A ξ k * c (ξ ⬝ᵥ x + j + k) := fun x =>
    sum_by_value A ξ (fun t => ∑ k, a A ξ k * c (ξ ⬝ᵥ x + t + k))
  simp_rw [h2]
  rw [sum_by_value A ξ (fun t => ∑ j, a A ξ j * ∑ k, a A ξ k * c (t + j + k))]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => by ring

/-- The arithmetic of `ℤ/3` needed to expand the sums. -/
lemma zmod3_facts :
    (0 : ZMod 3) - 1 = 2 ∧ (0 : ZMod 3) - 2 = 1 ∧ (1 : ZMod 3) - 0 = 1 ∧ (1 : ZMod 3) - 1 = 0 ∧
    (1 : ZMod 3) - 2 = 2 ∧ (2 : ZMod 3) - 0 = 2 ∧ (2 : ZMod 3) - 1 = 1 ∧ (2 : ZMod 3) - 2 = 0 ∧
    (0 : ZMod 3) - 0 = 0 ∧ (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) + 2 = 0 ∧ (2 : ZMod 3) + 1 = 0 ∧
    (2 : ZMod 3) + 2 = 1 := by decide

lemma Q_poly (f : ZMod 3 → ℝ) :
    ∑ i, ∑ j, f i * f j * c (i - j) =
      f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 - f 0 * f 1 - f 1 * f 2 - f 0 * f 2 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, -⟩ := zmod3_facts
  simp only [sum3, e1, e2, e3, e4, e5, e6, e7, e8, e9, c_zero, c_one, c_two]
  ring

lemma C_poly (f : ZMod 3 → ℝ) :
    ∑ i, ∑ j, ∑ k, f i * f j * f k * c (i + j + k) =
      3 / 2 * (f 0 ^ 3 + f 1 ^ 3 + f 2 ^ 3 + 6 * f 0 * f 1 * f 2) - (f 0 + f 1 + f 2) ^ 3 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, e1, e2, e3, e4⟩ := zmod3_facts
  simp only [sum3, add_zero, zero_add, e1, e2, e3, e4, c_zero, c_one, c_two]
  ring

/-- `(Re z³)² ≤ |z|⁶`, i.e. `C(ξ)² ≤ Q(ξ)³`. -/
lemma C_sq_le (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) : C A ξ ^ 2 ≤ Q A ξ ^ 3 := by
  rw [C_eq, Q_eq, C_poly, Q_poly]
  set x := a A ξ 0; set y := a A ξ 1; set z := a A ξ 2
  have key : (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - x * z) ^ 3 -
      (3 / 2 * (x ^ 3 + y ^ 3 + z ^ 3 + 6 * x * y * z) - (x + y + z) ^ 3 / 2) ^ 2 =
      27 / 4 * (y - z) ^ 2 * ((x - (y + z) / 2) ^ 2 - (y - z) ^ 2 / 4) ^ 2 := by ring
  nlinarith [mul_nonneg (sq_nonneg (y - z)) (sq_nonneg ((x - (y + z) / 2) ^ 2 - (y - z) ^ 2 / 4))]

lemma Q_nonneg (A : Finset (Fin d → ZMod 3)) (ξ : Fin d → ZMod 3) : 0 ≤ Q A ξ := by
  rw [Q_eq, Q_poly]
  nlinarith [sq_nonneg (a A ξ 0 - a A ξ 1), sq_nonneg (a A ξ 1 - a A ξ 2),
    sq_nonneg (a A ξ 0 - a A ξ 2)]

/-- **Large Fourier coefficient**: a cap set with `|A|² ≥ 2·3^d` has a nonzero `ξ` with
`Q(ξ) ≥ (|A|²/(2·3^d))²`, i.e. `|Â(ξ)| ≥ α|A|/2`. -/
lemma exists_large {A : Finset (Fin d → ZMod 3)} (hA : CapFree A)
    (hbig : 2 * 3 ^ d ≤ (#A : ℝ) ^ 2) :
    ∃ ξ ≠ 0, (#A ^ 2 / (2 * 3 ^ d)) ^ 2 ≤ Q A ξ := by
  set X : ℝ := 3 ^ d
  have hX : 0 < X := by positivity
  have hA0 : 0 < (#A : ℝ) := by
    by_contra h
    have : (#A : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [this] at hbig; linarith
  set β := (#A : ℝ) ^ 2 / (2 * X)
  have hβ : 0 < β := by positivity
  by_contra h
  push Not at h
  have habs : ∀ ξ ∈ univ.erase (0 : Fin d → ZMod 3), |C A ξ| ≤ β * Q A ξ := by
    intro ξ hξ
    have hQ := Q_nonneg A ξ
    have hlt := (h ξ (ne_of_mem_erase hξ)).le
    have h3 : Q A ξ ^ 3 ≤ (β * Q A ξ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlt (sq_nonneg (Q A ξ))
      nlinarith
    exact abs_le_of_sq_le_sq ((C_sq_le A ξ).trans h3) (mul_nonneg hβ.le hQ)
  have hsC := sum_C hA
  have hsQ := sum_Q A
  rw [← add_sum_erase _ _ (mem_univ 0), C_zero] at hsC
  rw [← add_sum_erase _ _ (mem_univ 0), Q_zero] at hsQ
  have h1 : -(∑ ξ ∈ univ.erase 0, C A ξ) ≤ ∑ ξ ∈ univ.erase 0, |C A ξ| := by
    rw [← sum_neg_distrib]; exact sum_le_sum fun ξ _ => neg_le_abs _
  have h2 : ∑ ξ ∈ univ.erase 0, |C A ξ| ≤ β * ∑ ξ ∈ univ.erase 0, Q A ξ := by
    rw [mul_sum]; exact sum_le_sum habs
  have e1 : β * (X * #A) = (#A : ℝ) ^ 3 / 2 := by
    simp only [β]; field_simp
  have h3 : X * #A ≤ (#A : ℝ) ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_right hbig hA0.le
    nlinarith
  have h4 : 0 < β * (#A : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Density increment**: from a large coefficient, some hyperplane coset `{ξ · x = j}` meets
`A` in at least `|A|/3 + |A|²/(9·3^d)` points. -/
lemma exists_increment {A : Finset (Fin d → ZMod 3)} {ξ : Fin d → ZMod 3}
    (hQ : (#A ^ 2 / (2 * 3 ^ d)) ^ 2 ≤ Q A ξ) :
    ∃ j, (#A : ℝ) / 3 + #A ^ 2 / (9 * 3 ^ d) ≤ a A ξ j := by
  set X : ℝ := 3 ^ d
  have hX : 0 < X := by positivity
  obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset (ZMod 3)) (a A ξ) univ_nonempty
  have hs := sum_a A ξ
  rw [sum3] at hs
  rw [Q_eq, Q_poly] at hQ
  have hD : 0 ≤ a A ξ j - #A / 3 ∧
      Q A ξ ≤ 18 * (a A ξ j - #A / 3) ^ 2 := by
    rw [Q_eq, Q_poly]
    have h0 := hj 0 (mem_univ _); have h1 := hj 1 (mem_univ _); have h2 := hj 2 (mem_univ _)
    rcases zmod3_cases j with rfl | rfl | rfl
    · constructor
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    · constructor
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h2)]
    · constructor
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)]
  refine ⟨j, ?_⟩
  obtain ⟨hD0, hDQ⟩ := hD
  rw [Q_eq, Q_poly] at hDQ
  have hsq : ((#A : ℝ) ^ 2 / (9 * X)) ^ 2 ≤ (a A ξ j - #A / 3) ^ 2 := by
    have e : ((#A : ℝ) ^ 2 / (9 * X)) ^ 2 = ((#A : ℝ) ^ 2 / (2 * X)) ^ 2 * (4 / 81) := by
      field_simp; ring
    rw [e]
    nlinarith [sq_nonneg ((#A : ℝ) ^ 2 / (2 * X))]
  have := (pow_le_pow_iff_left₀ (by positivity) hD0 two_ne_zero).mp hsq
  linarith

/-- **Passing to a hyperplane**: the part of a cap set in the coset `{ξ · x = j}` is (an affine
copy of) a cap set in dimension one less. -/
lemma restrict {A : Finset (Fin (d + 1) → ZMod 3)} (hA : CapFree A) {ξ : Fin (d + 1) → ZMod 3}
    (hξ : ξ ≠ 0) (j : ZMod 3) :
    ∃ A' : Finset (Fin d → ZMod 3), CapFree A' ∧ (#A' : ℝ) = a A ξ j := by
  obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by
    by_contra h; push Not at h; exact hξ (funext h)
  let f : (Fin (d + 1) → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun x => ξ ⬝ᵥ x
      map_add' := fun x y => dotProduct_add ξ x y
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hf : ∀ x, f x = ξ ⬝ᵥ x := fun _ => rfl
  set x₁ : Fin (d + 1) → ZMod 3 := Pi.single i (ξ i)⁻¹
  have hx₁ : f x₁ = 1 := by rw [hf, dotProduct_single, mul_inv_cancel₀ hi]
  have hsurj : Function.Surjective f := fun t => ⟨t • x₁, by rw [map_smul, hx₁, smul_eq_mul,
    mul_one]⟩
  have hrank : finrank (ZMod 3) (LinearMap.ker f) = d := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at this
    omega
  let e : LinearMap.ker f ≃ₗ[ZMod 3] (Fin d → ZMod 3) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hrank, Module.finrank_fin_fun])
  have hπ : ∀ x, x - f x • x₁ ∈ LinearMap.ker f := fun x => by
    rw [LinearMap.mem_ker, map_sub, map_smul, hx₁, smul_eq_mul, mul_one, sub_self]
  let g : (Fin (d + 1) → ZMod 3) → (Fin d → ZMod 3) := fun x => e ⟨x - f x • x₁, hπ x⟩
  have hinj : Set.InjOn g ({x ∈ A | ξ ⬝ᵥ x = j} : Finset _) := by
    intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    have h1 := congrArg Subtype.val (e.injective hxy)
    simp only at h1
    rw [hf, hf, hx.2, hy.2] at h1
    exact sub_left_injective h1
  refine ⟨({x ∈ A | ξ ⬝ᵥ x = j} : Finset _).image g, ?_, ?_⟩
  · intro u hu v hv w hw huvw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    rw [mem_filter] at hx hy hz
    have h0 : (⟨x - f x • x₁, hπ x⟩ : LinearMap.ker f) + ⟨y - f y • x₁, hπ y⟩ +
        ⟨z - f z • x₁, hπ z⟩ = 0 := by
      apply e.injective
      rw [map_add, map_add, map_zero]; exact huvw
    have h1 := congrArg Subtype.val h0
    simp only [Submodule.coe_add, Submodule.coe_zero] at h1
    rw [hf, hf, hf, hx.2, hy.2, hz.2] at h1
    have h2 : x + y + z = 0 := by
      have e3 : x + y + z = (x - j • x₁) + (y - j • x₁) + (z - j • x₁) + (j + j + j) • x₁ := by
        rw [add_smul, add_smul]; abel
      rw [e3, h1, three_mul, zero_smul, zero_add]
    obtain ⟨rfl, rfl⟩ := hA x hx.1 y hy.1 z hz.1 h2
    exact ⟨rfl, rfl⟩
  · rw [card_image_of_injOn hinj, a]

lemma sq_le_three_pow (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.lt_pow_self (n := n) (a := 3) (by norm_num)
    have e : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [e, pow_succ 3 n]
    omega

lemma card_le (A : Finset (Fin d → ZMod 3)) : (#A : ℝ) ≤ 3 ^ d := by
  rw [← card_univ]; exact_mod_cast card_le_univ A

/-- **Meshulam's theorem**: a cap set `A ⊆ 𝔽₃^d` satisfies `d |A| ≤ 4 · 3^d`. -/
theorem meshulam : ∀ {d : ℕ} {A : Finset (Fin d → ZMod 3)}, CapFree A → (d : ℝ) * #A ≤ 4 * 3 ^ d
  | 0, A, _ => by simp
  | d + 1, A, hA => by
    set x : ℝ := (#A : ℝ)
    set X : ℝ := 3 ^ (d + 1)
    have hX : 0 < X := by positivity
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    have hxX : x ≤ X := card_le A
    by_cases hbig : 2 * 3 ^ (d + 1) ≤ (#A : ℝ) ^ 2
    · obtain ⟨ξ, hξ, hQ⟩ := exists_large hA hbig
      obtain ⟨j, hj⟩ := exists_increment hQ
      obtain ⟨A', hA', hcard⟩ := restrict hA hξ j
      have ih := meshulam hA'
      rw [hcard] at ih
      set x' := a A ξ j
      have hX3 : (3 : ℝ) ^ d = X / 3 := by simp only [X]; rw [pow_succ]; ring
      rw [hX3] at ih
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast
      by_contra hlt
      push Not at hlt
      -- `d x > 4X - x`
      have h1 : 4 * X - x < d * x := by linarith
      have h2 : (4 * X - x) * (3 * X + x) < d * x * (3 * X + x) :=
        mul_lt_mul_of_pos_right h1 (by linarith)
      have h3 : d * x * (3 * X + x) ≤ d * x' * (9 * X) := by
        have : x * (3 * X + x) ≤ x' * (9 * X) := by
          have e : x * (3 * X + x) = (x / 3 + x ^ 2 / (9 * X)) * (9 * X) := by
            field_simp; ring
          rw [e]; exact mul_le_mul_of_nonneg_right hj (by positivity)
        have := mul_le_mul_of_nonneg_left this hd0
        linarith
      have h4 : d * x' * (9 * X) ≤ 4 * (X / 3) * (9 * X) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      nlinarith
    · push Not at hbig
      have hsq : ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X := by
        simp only [X]; exact_mod_cast sq_le_three_pow (d + 1)
      have h1 : (((d + 1 : ℕ) : ℝ) * x) ^ 2 ≤ (4 * X) ^ 2 := by
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
        nlinarith
      have := abs_le_of_sq_le_sq h1 (by positivity)
      push_cast at this ⊢
      exact (le_abs_self _).trans this

/-- **Meshulam's theorem**: a cap set in `𝔽₃^d`, `d ≥ 1`, has at most `4 · 3^d / d` elements. -/
theorem card_le_of_capFree {A : Finset (Fin d → ZMod 3)} (hA : CapFree A) (hd : 1 ≤ d) :
    (#A : ℝ) ≤ 4 * 3 ^ d / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd0, mul_comm]
  exact meshulam hA

end Meshulam
