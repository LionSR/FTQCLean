/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.BigOperators

/-!
# `k`-wise independent hash families and one-time authentication

Over a finite field `F` with `q` elements, the polynomials of degree `< k`,
`h_c(x) = ∑_{j<k} c_j x^j` for `c ∈ F^k`, form a **`k`-wise independent** family: for any `k`
distinct points `x₁, …, x_k` and any target values `u₁, …, u_k`, exactly one `c` has
`h_c(xᵢ) = uᵢ` for all `i` (`KWiseIndependence.card_interp`), i.e. for uniform `c` the values
`h_c(x₁), …, h_c(x_k)` are independent and uniform. (The Vandermonde matrix of distinct points is
invertible.)

For `k = 2` this is the **Carter–Wegman** strongly universal family `x ↦ a x + b`. Used as a
one-time message authentication code with secret key `(a, b)` and tag `t = a m + b`:

* `KWiseIndependence.card_impersonate`: a forger who sends `(m, t)` without seeing anything is
  accepted by exactly `q` of the `q²` keys (success probability `1/q`);
* `KWiseIndependence.card_substitute`: after seeing a valid pair `(m, t)`, a substituted pair
  `(m', t')` with `m' ≠ m` is accepted by exactly one of the `q` keys consistent with `(m, t)`
  (success probability `1/q`).

## References

* J. L. Carter, M. N. Wegman, *Universal classes of hash functions*, JCSS 18 (1979).
* M. N. Wegman, J. L. Carter, *New hash functions and their use in authentication and set
  equality*, JCSS 22 (1981).
-/

open Finset Matrix

namespace KWiseIndependence

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

/-- The polynomial hash `h_c(x) = ∑_{j<k} c_j x^j`. -/
def h (c : Fin k → F) (x : F) : F := ∑ j, c j * x ^ (j : ℕ)

omit [Fintype F] [DecidableEq F] in
lemma h_eq_mulVec (c : Fin k → F) (x : Fin k → F) (i : Fin k) :
    h c (x i) = (vandermonde x *ᵥ c) i := by
  simp only [h, mulVec, dotProduct, vandermonde, of_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- **`k`-wise independence.** For distinct points there is exactly one hash function in the
family taking prescribed values at them. -/
theorem card_interp {x : Fin k → F} (hx : Function.Injective x) (u : Fin k → F) :
    (univ.filter fun c : Fin k → F => ∀ i, h c (x i) = u i).card = 1 := by
  set V := vandermonde x
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  rw [card_eq_one]
  refine ⟨V⁻¹ *ᵥ u, ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton, h_eq_mulVec]
  constructor
  · intro hc
    have : V *ᵥ c = u := funext hc
    rw [← this, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · rintro rfl i
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

omit [Field F] [DecidableEq F] in
/-- The family has `q^k` members. -/
theorem card_family : Fintype.card (Fin k → F) = Fintype.card F ^ k := by simp

/-! ### The Carter–Wegman one-time MAC (`k = 2`) -/

/-- The tag `a m + b` of message `m` under key `(a, b)`, encoded as `c = ![b, a]`. -/
def tag (c : Fin 2 → F) (m : F) : F := h c m

omit [Fintype F] [DecidableEq F] in
lemma tag_eq (c : Fin 2 → F) (m : F) : tag c m = c 0 + c 1 * m := by
  simp [tag, h, Fin.sum_univ_two]

/-- **Impersonation.** Exactly `q` of the `q²` keys accept any given pair `(m, t)`. -/
theorem card_impersonate (m t : F) :
    (univ.filter fun c : Fin 2 → F => tag c m = t).card = Fintype.card F := by
  rw [← card_univ]
  refine card_bij (fun c _ => c 1) (fun _ _ => mem_univ _) (fun c₁ h₁ c₂ h₂ he => ?_)
    (fun a _ => ⟨![t - a * m, a], ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and, tag_eq] at h₁ h₂
    funext i
    fin_cases i
    · change c₁ 0 = c₂ 0
      have : c₁ 0 = t - c₁ 1 * m := by rw [← h₁]; ring
      rw [this, he, ← h₂]
      ring
    · exact he
  · simp only [mem_filter, mem_univ, true_and, tag_eq]
    simp
  · simp

/-- **Substitution.** For `m ≠ m'`, exactly one key is consistent with both `(m, t)` and
`(m', t')`; together with `card_impersonate`, after observing `(m, t)` the forger succeeds with
probability `1/q`. -/
theorem card_substitute {m m' : F} (hm : m ≠ m') (t t' : F) :
    (univ.filter fun c : Fin 2 → F => tag c m = t ∧ tag c m' = t').card = 1 := by
  have hx : Function.Injective ![m, m'] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  rw [← card_interp hx ![t, t']]
  congr 1
  refine filter_congr fun c _ => ?_
  simp [tag, Fin.forall_fin_two]

end KWiseIndependence
