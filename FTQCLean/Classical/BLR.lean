/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# The Blum–Luby–Rubinfeld linearity test

The *Hadamard code* encodes `a ∈ 𝔽₂ⁿ` as the table of the linear function `x ↦ a ⬝ x`. The
**BLR test** checks a table `f : 𝔽₂ⁿ → 𝔽₂` at three points: pick `x, y` at random and accept if
`f x + f y = f (x + y)`. Linear functions always pass. Conversely (`BLR.card_mul_le`), with
`N = 2ⁿ`, some linear function `x ↦ a ⬝ x` disagrees with `f` on at most `R / N` points, where
`R` is the number of rejected pairs: if the test rejects with probability `ε`, then `f` is
`ε`-close to the Hadamard code. This is the prototype of a locally testable code.

The Hadamard code is also **locally decodable** (`BLR.card_selfCorrect_ne_le`): if `f` is
`δ`-close to `ℓ`, then for every `x` the two-query guess `f (x + y) - f y` equals `ℓ x` for all
but a `2δ` fraction of `y`. By Parseval it is also **list decodable**: at most `1 / (4 ε²)`
linear functions agree with `f` on a `1/2 + ε` fraction of points (`BLR.card_mul_sq_le`).

**Proof of the test.** Write `σ : 𝔽₂ → ℤ` for `0 ↦ 1, 1 ↦ -1`, which is a homomorphism to
`{±1}`, and put `F x = σ (f x)` and `S a = ∑ₓ F x σ (a ⬝ x)` (the unnormalised Fourier
coefficient). Characters are orthogonal: `∑ₐ σ (a ⬝ x)` is `N` at `x = 0` and `0` elsewhere
(`BLR.sum_sigma_dotProduct`), which gives Parseval `∑ₐ S a² = N²` and

`∑ₐ S a³ = N ∑_{x,y} F x F y F (x + y) = N (N² - 2 R)`.

Bounding `S a³ ≤ (max S) S a²` gives `N² - 2 R ≤ N max S`, and `S a = N - 2 d a` where `d a` is
the number of disagreements between `f` and `x ↦ a ⬝ x`.

## References

* M. Blum, M. Luby and R. Rubinfeld, *Self-testing/correcting with applications to numerical
  problems*, J. Comput. Syst. Sci. 47, 549 (1993).
* M. Bellare, D. Coppersmith, J. Håstad, M. Kiwi and M. Sudan, *Linearity testing in
  characteristic two*, IEEE Trans. Inf. Theory 42, 1781 (1996).
* R. O'Donnell, *Analysis of Boolean Functions*, §1.6.
-/

open Finset

namespace BLR

/-- The sign character `0 ↦ 1`, `1 ↦ -1` of `𝔽₂`. -/
def sigma (u : F2) : ℤ := if u = 0 then 1 else -1

theorem sigma_add (u v : F2) : sigma (u + v) = sigma u * sigma v := by
  revert u v; decide

theorem sigma_mul_self (u : F2) : sigma u * sigma u = 1 := by
  revert u; decide

theorem sigma_one_add (u : F2) : sigma (1 + u) = - sigma u := by
  revert u; decide

/-- `σ u` is `1 - 2 [u ≠ 0]`. -/
theorem sigma_eq (u : F2) : sigma u = 1 - 2 * (if u ≠ 0 then 1 else 0) := by
  revert u; decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonality of the characters of `𝔽₂ⁿ`. -/
theorem sum_sigma_dotProduct (x : ι → F2) :
    ∑ a : ι → F2, sigma (a ⬝ᵥ x) = if x = 0 then (Fintype.card (ι → F2) : ℤ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [sigma]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have hxi : x i = 1 := by
      revert hi; generalize x i = u; revert u; decide
    have h1 : ∑ a : ι → F2, sigma ((a + Pi.single i 1) ⬝ᵥ x) = ∑ a : ι → F2, sigma (a ⬝ᵥ x) :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ (fun _ => rfl)
    have h2 : ∑ a : ι → F2, sigma ((a + Pi.single i 1) ⬝ᵥ x) =
        - ∑ a : ι → F2, sigma (a ⬝ᵥ x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [add_dotProduct, single_dotProduct, one_mul, hxi, add_comm, sigma_one_add]
    omega

/-- The sign table of `f`. -/
def sign (f : (ι → F2) → F2) (x : ι → F2) : ℤ := sigma (f x)

/-- The unnormalised Fourier coefficient `∑ₓ (-1)^(f x + a ⬝ x)`. -/
def coeff (f : (ι → F2) → F2) (a : ι → F2) : ℤ := ∑ x, sign f x * sigma (a ⬝ᵥ x)

/-- The number of points where `f` disagrees with the linear function `x ↦ a ⬝ x`. -/
def dist (f : (ι → F2) → F2) (a : ι → F2) : ℕ := #{x | f x ≠ a ⬝ᵥ x}

/-- The number of pairs `(x, y)` rejected by the BLR test. -/
def rejections (f : (ι → F2) → F2) : ℕ := #{p : (ι → F2) × (ι → F2) | f p.1 + f p.2 ≠ f (p.1 + p.2)}

omit [Fintype ι] [DecidableEq ι] in
/-- In characteristic two, `u + v = 0` exactly when `u = v`. -/
theorem add_eq_zero_iff (u v : ι → F2) : u + v = 0 ↔ u = v := by
  rw [add_eq_zero_iff_eq_neg]
  have : -v = v := funext fun i => ZMod.neg_eq_self_mod_two (v i)
  rw [this]

omit [DecidableEq ι] in
/-- Orthogonality in the form used below: `∑ₐ σ (a ⬝ (u + v)) = N [u = v]`. -/
theorem sum_sigma_add [DecidableEq ι] (u v : ι → F2) :
    ∑ a : ι → F2, sigma (a ⬝ᵥ (u + v)) = if u = v then (Fintype.card (ι → F2) : ℤ) else 0 := by
  rw [sum_sigma_dotProduct]
  simp only [add_eq_zero_iff]

/-- Summing against `σ (a ⬝ (h u + v))` over `a` and `v` evaluates `v` at `h u`. -/
theorem sum_sum_sum_sigma {α : Type*} [Fintype α] (g : α → (ι → F2) → ℤ) (h : α → ι → F2) :
    ∑ a : ι → F2, ∑ u, ∑ v, g u v * sigma (a ⬝ᵥ (h u + v)) =
      Fintype.card (ι → F2) * ∑ u, g u (h u) := by
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_sigma_add, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [mul_comm]

/-- The Fourier coefficient counts disagreements: `S a = N - 2 d a`. -/
theorem coeff_eq (f : (ι → F2) → F2) (a : ι → F2) :
    coeff f a = Fintype.card (ι → F2) - 2 * dist f a := by
  have : ∀ x, sign f x * sigma (a ⬝ᵥ x) = 1 - 2 * (if f x ≠ a ⬝ᵥ x then 1 else 0) := by
    intro x
    rw [sign, ← sigma_add, sigma_eq]
    congr 3
    apply propext
    generalize f x = u; generalize a ⬝ᵥ x = v; revert u v; decide
  simp_rw [coeff, this, Finset.sum_sub_distrib, ← Finset.mul_sum, dist, Finset.sum_boole]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem sign_mul_self (f : (ι → F2) → F2) (x : ι → F2) : sign f x * sign f x = 1 :=
  sigma_mul_self _

/-- Parseval: `∑ₐ S a² = N²`. -/
theorem sum_coeff_sq (f : (ι → F2) → F2) :
    ∑ a, coeff f a ^ 2 = (Fintype.card (ι → F2) : ℤ) ^ 2 := by
  have h : ∀ a, coeff f a ^ 2 =
      ∑ x, ∑ y, sign f x * sign f y * sigma (a ⬝ᵥ (id x + y)) := by
    intro a
    rw [sq, coeff, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [id, dotProduct_add, sigma_add]; ring
  simp_rw [h]
  rw [sum_sum_sum_sigma (fun x y => sign f x * sign f y) id]
  simp [sign_mul_self, sq]

/-- The cubic Fourier identity: `∑ₐ S a³ = N ∑_{x,y} F x F y F (x + y)`. -/
theorem sum_coeff_cube (f : (ι → F2) → F2) :
    ∑ a, coeff f a ^ 3 = Fintype.card (ι → F2) *
      ∑ p : (ι → F2) × (ι → F2), sign f p.1 * sign f p.2 * sign f (p.1 + p.2) := by
  have h : ∀ a, coeff f a ^ 3 = ∑ p : (ι → F2) × (ι → F2), ∑ z,
      sign f p.1 * sign f p.2 * sign f z * sigma (a ⬝ᵥ ((p.1 + p.2) + z)) := by
    intro a
    rw [pow_succ, sq, coeff, Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [dotProduct_add, dotProduct_add, sigma_add, sigma_add]; ring
  have key := sum_sum_sum_sigma
    (fun (p : (ι → F2) × (ι → F2)) (z : ι → F2) => sign f p.1 * sign f p.2 * sign f z)
    (fun p => p.1 + p.2)
  rw [Finset.sum_congr rfl fun a _ => h a]
  exact key

omit [Fintype ι] [DecidableEq ι] in
/-- A pair contributes `+1` if accepted and `-1` if rejected. -/
theorem sign_triple (f : (ι → F2) → F2) (x y : ι → F2) :
    sign f x * sign f y * sign f (x + y) = 1 - 2 * (if f x + f y ≠ f (x + y) then 1 else 0) := by
  rw [sign, sign, sign, ← sigma_add, ← sigma_add, sigma_eq]
  congr 3
  apply propext
  generalize f x = u; generalize f y = v; generalize f (x + y) = w; revert u v w; decide

/-- The sum of `F x F y F (x + y)` is `N² - 2 R`. -/
theorem sum_sign_triple (f : (ι → F2) → F2) :
    ∑ p : (ι → F2) × (ι → F2), sign f p.1 * sign f p.2 * sign f (p.1 + p.2) =
      (Fintype.card (ι → F2) : ℤ) ^ 2 - 2 * rejections f := by
  simp_rw [sign_triple, Finset.sum_sub_distrib, ← Finset.mul_sum, rejections, Finset.sum_boole]
  simp [sq]

/-- **BLR linearity test.** Some linear function disagrees with `f` on at most `R / N` points,
where `R` counts the pairs `(x, y)` with `f x + f y ≠ f (x + y)`. -/
theorem card_mul_le (f : (ι → F2) → F2) :
    ∃ a : ι → F2, Fintype.card (ι → F2) * dist f a ≤ rejections f := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (coeff f) Finset.univ_nonempty
  refine ⟨a, ?_⟩
  set N : ℤ := (Fintype.card (ι → F2) : ℤ)
  have hcube : ∑ b, coeff f b ^ 3 ≤ coeff f a * N ^ 2 := by
    rw [← sum_coeff_sq f, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (ha b (Finset.mem_univ _)) (sq_nonneg _)
  rw [sum_coeff_cube, sum_sign_triple, coeff_eq] at hcube
  have hN : 0 < N := by positivity
  have : N * (N ^ 2 - 2 * rejections f) ≤ N * (N * (N - 2 * dist f a)) := by nlinarith
  have := le_of_mul_le_mul_left this hN
  have : (Fintype.card (ι → F2) * dist f a : ℤ) ≤ rejections f := by nlinarith
  exact_mod_cast this

/-- **List decoding of the Hadamard code.** At most `N² / t²` linear functions agree with `f`
on `(N + t) / 2` or more points, that is, disagree on at most `(N - t) / 2`. -/
theorem card_mul_sq_le (f : (ι → F2) → F2) (t : ℕ) :
    #{a | 2 * dist f a + t ≤ Fintype.card (ι → F2)} * t ^ 2 ≤ Fintype.card (ι → F2) ^ 2 := by
  have h : ∀ a ∈ ({a | 2 * dist f a + t ≤ Fintype.card (ι → F2)} : Finset _),
      ((t : ℤ) ^ 2) ≤ coeff f a ^ 2 := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [coeff_eq]
    have : (t : ℤ) ≤ Fintype.card (ι → F2) - 2 * dist f a := by omega
    exact pow_le_pow_left₀ (by positivity) this 2
  have := Finset.card_nsmul_le_sum _ _ _ h
  have h2 : ∑ a ∈ ({a | 2 * dist f a + t ≤ Fintype.card (ι → F2)} : Finset _), coeff f a ^ 2 ≤
      ∑ a, coeff f a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [sum_coeff_sq, nsmul_eq_mul] at *
  exact_mod_cast this.trans h2

/-- Linear functions pass the test with certainty. -/
theorem rejections_dotProduct (a : ι → F2) : rejections (fun x => a ⬝ᵥ x) = 0 := by
  simp [rejections, dotProduct_add]

/-- **Local decoding of the Hadamard code.** If `f` disagrees with `x ↦ a ⬝ x` on `d` points,
then for every `x` the guess `f (x + y) + f y` is wrong for at most `2 d` choices of `y`. -/
theorem card_selfCorrect_ne_le (f : (ι → F2) → F2) (a x : ι → F2) :
    #{y | f (x + y) + f y ≠ a ⬝ᵥ x} ≤ 2 * dist f a := by
  calc #{y | f (x + y) + f y ≠ a ⬝ᵥ x}
      ≤ #(({y | f (x + y) ≠ a ⬝ᵥ (x + y)} : Finset _) ∪ ({y | f y ≠ a ⬝ᵥ y} : Finset _)) := by
        refine Finset.card_le_card fun y => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        intro hy
        by_contra hc
        push Not at hc
        rw [hc.1, hc.2, dotProduct_add] at hy
        apply hy
        generalize a ⬝ᵥ x = u; generalize a ⬝ᵥ y = v; revert u v; decide
    _ ≤ #({y | f (x + y) ≠ a ⬝ᵥ (x + y)} : Finset _) + #({y | f y ≠ a ⬝ᵥ y} : Finset _) :=
        Finset.card_union_le _ _
    _ = 2 * dist f a := by
        rw [two_mul, dist]
        congr 1
        exact Finset.card_bij (fun y _ => x + y) (by simp)
          (fun _ _ _ _ h => add_left_cancel h)
          (fun z hz => ⟨z - x, by simpa using hz, by abel⟩)

end BLR
