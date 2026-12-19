/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExactSynthesis.GridProblem

/-!
# The field norm and the Euclidean algorithm of `ℤ[ω]`

Arithmetic of the ring `ℤ[ω]`, `ω = e^{iπ/4}`, behind the norm equation `|t|² = ξ` of the
synthesis of Clifford + `R_{π/8}` circuits (Gottesman, Theorem 15.2; Ross–Selinger,
`arXiv:1403.2975`, Appendix C).

* `ZOmega.fieldNorm x ∈ ℤ` is the norm of `x` from `ℚ(ω)` to `ℚ`: the product of the four
  conjugates `x`, `x†`, `x•`, `x•†` (`fieldNorm_eq_mul`). It is multiplicative, a sum of two
  squares, and vanishes only at `0`.
* `ℤ[ω]` is Euclidean for `fieldNorm` (`exists_div_mod`), hence a Bézout ring
  (`exists_bezout`), and its units are the elements of norm `1`.
* Every element `a + b√2` of `ℤ[√2]` with `a² - 2b² = 1` and `a > 0` is the square of a unit of
  `ℤ[√2]`, hence a norm `|t|²` (`exists_normSq_eq_of_norm_one`).
-/

namespace CliffordTExact

namespace ZOmega

/-- The norm of `x = a + bω + cω² + dω³` from `ℚ(ω)` to `ℚ`: with `|x|² = A + B√2`,
`A = a² + b² + c² + d²`, `B = ab + bc + cd - da`, it is `A² - 2B²`. -/
def fieldNorm (x : ZOmega) : ℤ :=
  (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) ^ 2 -
    2 * (x.a * x.b + x.b * x.c + x.c * x.d - x.d * x.a) ^ 2

/-- The field norm is the squared modulus of the relative norm `z₁² - i z₂²` to `ℤ[i]`, where
`x = z₁ + z₂ ω`, `z₁ = a + ci`, `z₂ = b + di`. -/
theorem fieldNorm_eq_sq_add_sq (x : ZOmega) :
    fieldNorm x = (x.a ^ 2 - x.c ^ 2 + 2 * x.b * x.d) ^ 2 +
      (2 * x.a * x.c - x.b ^ 2 + x.d ^ 2) ^ 2 := by
  unfold fieldNorm
  ring

theorem fieldNorm_nonneg (x : ZOmega) : 0 ≤ fieldNorm x := by
  rw [fieldNorm_eq_sq_add_sq]
  positivity

/-- The field norm is the product of the four conjugates. -/
theorem fieldNorm_eq_mul (x : ZOmega) :
    ((fieldNorm x : ℤ) : ZOmega) = x * (conj x * (bul x * bul (conj x))) := by
  rw [show ((fieldNorm x : ℤ) : ZOmega) = ⟨fieldNorm x, 0, 0, 0⟩ from rfl]
  ext <;> simp only [fieldNorm, mul_a, mul_b, mul_c, mul_d, conj_a, conj_b, conj_c, conj_d,
    bul_a, bul_b, bul_c, bul_d] <;> ring

theorem fieldNorm_mul (x y : ZOmega) : fieldNorm (x * y) = fieldNorm x * fieldNorm y := by
  simp only [fieldNorm, mul_a, mul_b, mul_c, mul_d]
  ring

theorem fieldNorm_one : fieldNorm 1 = 1 := by
  simp [fieldNorm]

theorem fieldNorm_zero : fieldNorm 0 = 0 := by
  simp [fieldNorm]

theorem fieldNorm_conj (x : ZOmega) : fieldNorm (conj x) = fieldNorm x := by
  simp only [fieldNorm, conj]
  ring

theorem fieldNorm_bul (x : ZOmega) : fieldNorm (bul x) = fieldNorm x := by
  simp only [fieldNorm, bul]
  ring

/-- The field norm of `a + b√2` is `(a² - 2b²)²`. -/
theorem fieldNorm_ofRI (a b : ℤ) : fieldNorm (ofRI a b 0 0) = (a ^ 2 - 2 * b ^ 2) ^ 2 := by
  simp only [fieldNorm, ofRI]
  ring

/-- The field norm of a rational integer is its fourth power. -/
theorem fieldNorm_intCast (n : ℤ) : fieldNorm (n : ZOmega) = n ^ 4 := by
  change fieldNorm ⟨n, 0, 0, 0⟩ = n ^ 4
  simp only [fieldNorm]
  ring

/-- `x` divides its field norm. -/
theorem dvd_fieldNorm (x : ZOmega) : x ∣ ((fieldNorm x : ℤ) : ZOmega) :=
  ⟨_, fieldNorm_eq_mul x⟩

-- SKEL unit=g15.sy_euclid size=S route=fieldNorm_eq_mul, toC of a conjugate is 0, toC_eq_zero
/-- The field norm vanishes only at `0`. -/
theorem fieldNorm_eq_zero_iff {x : ZOmega} : fieldNorm x = 0 ↔ x = 0 := by
  sorry

-- SKEL unit=g15.sy_euclid size=M route=round the coordinates of x y† y• y•† / N(y)
/-- **`ℤ[ω]` is norm-Euclidean**: division with a remainder of smaller field norm. -/
theorem exists_div_mod (x : ZOmega) {y : ZOmega} (hy : y ≠ 0) :
    ∃ q r : ZOmega, x = q * y + r ∧ fieldNorm r < fieldNorm y := by
  sorry

-- SKEL unit=g15.sy_euclid size=M route=Euclidean algorithm from exists_div_mod
/-- **Bézout**: any two elements of `ℤ[ω]` have a common divisor that is a combination of
them. -/
theorem exists_bezout (x y : ZOmega) :
    ∃ g r s : ZOmega, g = r * x + s * y ∧ g ∣ x ∧ g ∣ y := by
  sorry

-- SKEL unit=g15.sy_euclid size=S route=fieldNorm_mul; fieldNorm_eq_mul
/-- The units of `ℤ[ω]` are the elements of field norm `1`. -/
theorem isUnit_iff_fieldNorm_eq_one {x : ZOmega} : IsUnit x ↔ fieldNorm x = 1 := by
  sorry

-- SKEL unit=g15.sy_euclid size=M route=descent on a by the factor 3 - 2√2, normSq_lam
/-- **Totally positive units of `ℤ[√2]` are norms**: if `a² - 2b² = 1` and `a > 0`, then
`a + b√2 = |t|²` for some `t ∈ ℤ[ω]` (it is an even power of `1 + √2`). -/
theorem exists_normSq_eq_of_norm_one {a b : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 1) (ha : 0 < a) :
    ∃ t : ZOmega, normSq t = ofRI a b 0 0 := by
  sorry

end ZOmega

end CliffordTExact
