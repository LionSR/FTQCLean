/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-!
# The Möbius function of a pi type

This gives a formula for the Möbius function on a pi type, analogous to `mu_prod_mu` for
binary products. It is a TODO in `Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`.

* `MuPi.piProd g` : the pointwise product `(a, b) ↦ ∏ i, g i (a i) (b i)`.
* `MuPi.piProd_mul_piProd` : `piProd` is multiplicative, by `Finset.prod_univ_sum` and
  `Pi.Icc_eq`.
* `MuPi.mu_pi` : `μ_{Π α i}(a, b) = ∏ i, μ_{α i}(a i, b i)`.
* `MuPi.mu_nat` : the Möbius function of the chain `ℕ`.
* `MuPi.mu_pi_nat` : the Möbius function of `ι → ℕ` (finite multisets ordered by inclusion).
  Arithmetic functions on squarefree supports reduce to this case.
-/

open Finset IncidenceAlgebra

namespace MuPi

variable {𝕜 ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]

section Def
variable [CommRing 𝕜] [∀ i, Preorder (α i)]

/-- The pointwise product `(a, b) ↦ ∏ i, g i (a i) (b i)` of incidence algebra elements. -/
def piProd (g : ∀ i, IncidenceAlgebra 𝕜 (α i)) : IncidenceAlgebra 𝕜 (∀ i, α i) :=
  ⟨fun a b => ∏ i, g i (a i) (b i), fun a b hab => by
    rw [Pi.le_def] at hab
    push Not at hab
    obtain ⟨i, hi⟩ := hab
    exact prod_eq_zero (mem_univ i) (apply_eq_zero_of_not_le hi _)⟩

omit [DecidableEq ι] in
@[simp] lemma piProd_apply (g : ∀ i, IncidenceAlgebra 𝕜 (α i)) (a b : ∀ i, α i) :
    piProd g a b = ∏ i, g i (a i) (b i) := rfl

end Def

variable [CommRing 𝕜] [∀ i, PartialOrder (α i)] [∀ i, LocallyFiniteOrder (α i)]
  [∀ i, DecidableEq (α i)]

lemma piProd_mul_piProd (f g : ∀ i, IncidenceAlgebra 𝕜 (α i)) :
    piProd f * piProd g = piProd (fun i => f i * g i) := by
  ext a b -
  simp only [IncidenceAlgebra.mul_apply, piProd_apply]
  rw [Pi.Icc_eq, prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← prod_mul_distrib]

omit [DecidableEq ι] [∀ i, LocallyFiniteOrder (α i)] in
lemma piProd_one : piProd (fun i => (1 : IncidenceAlgebra 𝕜 (α i))) = 1 := by
  ext a b -
  rw [piProd_apply, IncidenceAlgebra.one_apply]
  simp only [IncidenceAlgebra.one_apply]
  rw [prod_boole]
  congr 1
  exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩

omit [DecidableEq ι] [∀ i, LocallyFiniteOrder (α i)] [∀ i, DecidableEq (α i)] in
lemma piProd_zeta [∀ i, DecidableLE (α i)] [DecidableLE (∀ i, α i)] :
    piProd (fun i => (zeta 𝕜 : IncidenceAlgebra 𝕜 (α i))) = zeta 𝕜 := by
  ext a b hab
  rw [piProd_apply, zeta_apply, ite_eq_left hab]
  exact prod_eq_one fun i _ => by rw [zeta_apply, ite_eq_left (hab i)]

/-- **The Möbius function of a product**: for a finite family of locally finite partial
orders, `μ(a, b) = ∏ i, μ(a i, b i)`. -/
theorem mu_pi : piProd (fun i => (mu 𝕜 : IncidenceAlgebra 𝕜 (α i))) = mu 𝕜 := by
  classical
  refine left_inv_eq_right_inv ?_ zeta_mul_mu
  rw [← piProd_zeta, piProd_mul_piProd]
  simp only [mu_mul_zeta]
  exact piProd_one

theorem mu_pi_apply (a b : ∀ i, α i) :
    (mu 𝕜 : IncidenceAlgebra 𝕜 (∀ i, α i)) a b = ∏ i, mu 𝕜 (a i) (b i) := by
  rw [← mu_pi]
  rfl

/-- The Möbius function of the chain `ℕ`. -/
theorem mu_nat (a b : ℕ) :
    (mu 𝕜 : IncidenceAlgebra 𝕜 ℕ) a b = if b = a then 1 else if b = a + 1 then -1 else 0 := by
  rcases lt_trichotomy b a with h | rfl | h
  · rw [apply_eq_zero_of_not_le (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h1 := sum_Icc_mu_right (𝕜 := 𝕜) a (c + 1)
    rw [Finset.sum_Icc_succ_top (by omega)] at h1
    have h2 := sum_Icc_mu_right (𝕜 := 𝕜) a c
    rw [h2, ite_eq_right (show ¬a = c + 1 by omega)] at h1
    rw [ite_eq_right (show ¬c + 1 = a by omega)]
    split_ifs with hc
    · obtain rfl : c = a := by omega
      simp only [↓reduceIte] at h1
      linear_combination h1
    · rw [ite_eq_right (show ¬a = c by omega)] at h1
      linear_combination h1

/-- **Möbius function of `ι → ℕ`** (exponent vectors, i.e. finite multisets): `μ(a, b)` is
`(-1)^#{i | b i = a i + 1}` if `b - a` is a `0/1` vector, and `0` otherwise. -/
theorem mu_pi_nat (a b : ι → ℕ) :
    (mu 𝕜 : IncidenceAlgebra 𝕜 (ι → ℕ)) a b =
      ∏ i, if b i = a i then 1 else if b i = a i + 1 then -1 else 0 := by
  rw [mu_pi_apply]
  exact prod_congr rfl fun i _ => mu_nat _ _

end MuPi
