/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Exact.GridProblem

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

/-- `conj` is injective at `0`: `x† = 0` only for `x = 0`. -/
theorem eq_zero_of_conj_eq_zero {x : ZOmega} (h : conj x = 0) : x = 0 := by
  simp only [ZOmega.ext_iff, conj_a, conj_b, conj_c, conj_d, zero_a, zero_b, zero_c,
    zero_d] at h ⊢
  omega

/-- `bul` is injective at `0`: `x• = 0` only for `x = 0`. -/
theorem eq_zero_of_bul_eq_zero {x : ZOmega} (h : bul x = 0) : x = 0 := by
  rw [← bul_bul x, h]
  ext <;> simp

/-- The field norm vanishes only at `0`. -/
theorem fieldNorm_eq_zero_iff {x : ZOmega} : fieldNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ fieldNorm_zero⟩
  have h1 := congrArg toC (fieldNorm_eq_mul x)
  rw [h, Int.cast_zero, toC_zero, toC_mul, toC_mul, toC_mul] at h1
  rcases zero_eq_mul.1 h1 with h2 | h2
  · exact toC_eq_zero h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact eq_zero_of_conj_eq_zero (toC_eq_zero h3)
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact eq_zero_of_bul_eq_zero (toC_eq_zero h4)
  · exact eq_zero_of_conj_eq_zero (eq_zero_of_bul_eq_zero (toC_eq_zero h4))

/-- Rounding to a multiple of `n > 0`: every integer `z` lies within `n / 2` of some `n q`. -/
theorem exists_two_mul_sub_mul_le (z : ℤ) {n : ℤ} (hn : 0 < n) :
    ∃ q : ℤ, -n ≤ 2 * (z - n * q) ∧ 2 * (z - n * q) ≤ n := by
  have h1 := Int.emod_add_mul_ediv (2 * z + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * z + n) (by omega : 2 * n ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * z + n) (by omega : 0 < 2 * n)
  exact ⟨(2 * z + n) / (2 * n), by linarith, by linarith⟩

/-- On the cube `|uᵢ| ≤ n`, `A² - 2B²` with `A = Σ uᵢ²`, `B = u₁u₂ + u₂u₃ + u₃u₄ - u₄u₁` stays
below `16 n⁴`: either `A < 4n²`, or every `uᵢ = ±n` and then `B = ±2n² ≠ 0`. -/
theorem sq_sub_two_mul_sq_lt {u₁ u₂ u₃ u₄ n : ℤ} (hn : 0 < n) (h₁ : u₁ ^ 2 ≤ n ^ 2)
    (h₂ : u₂ ^ 2 ≤ n ^ 2) (h₃ : u₃ ^ 2 ≤ n ^ 2) (h₄ : u₄ ^ 2 ≤ n ^ 2) :
    (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) ^ 2 -
      2 * (u₁ * u₂ + u₂ * u₃ + u₃ * u₄ - u₄ * u₁) ^ 2 < 16 * n ^ 4 := by
  have hA : 0 ≤ u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2 := by positivity
  rcases lt_or_eq_of_le (show u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2 ≤ 4 * n ^ 2 by linarith)
    with h | h
  · have := pow_lt_pow_left₀ h hA two_ne_zero
    nlinarith [sq_nonneg (u₁ * u₂ + u₂ * u₃ + u₃ * u₄ - u₄ * u₁)]
  · have e₁ : u₁ ^ 2 = n ^ 2 := by linarith
    have e₂ : u₂ ^ 2 = n ^ 2 := by linarith
    have e₃ : u₃ ^ 2 = n ^ 2 := by linarith
    have e₄ : u₄ ^ 2 = n ^ 2 := by linarith
    have hn4 := pow_pos hn 4
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e₁ with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e₂ with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e₃ with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e₄ with rfl | rfl <;>
    ring_nf <;> linarith

/-- An element of `ℤ[ω]` whose coordinates are at most `n / 2` in absolute value has field norm
less than `n⁴`. -/
theorem fieldNorm_lt_of_coords {s : ZOmega} {n : ℤ} (hn : 0 < n)
    (ha : -n ≤ 2 * s.a ∧ 2 * s.a ≤ n) (hb : -n ≤ 2 * s.b ∧ 2 * s.b ≤ n)
    (hc : -n ≤ 2 * s.c ∧ 2 * s.c ≤ n) (hd : -n ≤ 2 * s.d ∧ 2 * s.d ≤ n) :
    fieldNorm s < n ^ 4 := by
  have key := sq_sub_two_mul_sq_lt hn (sq_le_sq' ha.1 ha.2) (sq_le_sq' hb.1 hb.2)
    (sq_le_sq' hc.1 hc.2) (sq_le_sq' hd.1 hd.2)
  have e : 16 * fieldNorm s = ((2 * s.a) ^ 2 + (2 * s.b) ^ 2 + (2 * s.c) ^ 2 + (2 * s.d) ^ 2) ^ 2 -
      2 * (2 * s.a * (2 * s.b) + 2 * s.b * (2 * s.c) + 2 * s.c * (2 * s.d) -
        2 * s.d * (2 * s.a)) ^ 2 := by
    unfold fieldNorm; ring
  linarith

/-- **`ℤ[ω]` is norm-Euclidean**: division with a remainder of smaller field norm. -/
theorem exists_div_mod (x : ZOmega) {y : ZOmega} (hy : y ≠ 0) :
    ∃ q r : ZOmega, x = q * y + r ∧ fieldNorm r < fieldNorm y := by
  have hn : 0 < fieldNorm y :=
    lt_of_le_of_ne (fieldNorm_nonneg y) (Ne.symm (mt fieldNorm_eq_zero_iff.1 hy))
  obtain ⟨y', hy'⟩ := dvd_fieldNorm y
  have hn3 : fieldNorm y' = fieldNorm y ^ 3 := by
    have h := congrArg fieldNorm hy'
    rw [fieldNorm_intCast, fieldNorm_mul] at h
    exact mul_left_cancel₀ hn.ne' (by rw [← h]; ring)
  obtain ⟨qa, ha⟩ := exists_two_mul_sub_mul_le (x * y').a hn
  obtain ⟨qb, hb⟩ := exists_two_mul_sub_mul_le (x * y').b hn
  obtain ⟨qc, hc⟩ := exists_two_mul_sub_mul_le (x * y').c hn
  obtain ⟨qd, hd⟩ := exists_two_mul_sub_mul_le (x * y').d hn
  refine ⟨⟨qa, qb, qc, qd⟩, x - ⟨qa, qb, qc, qd⟩ * y, by ring, ?_⟩
  have hs : (x - ⟨qa, qb, qc, qd⟩ * y) * y' =
      x * y' - ((fieldNorm y : ℤ) : ZOmega) * ⟨qa, qb, qc, qd⟩ := by
    rw [hy']; ring
  have hlt : fieldNorm ((x - ⟨qa, qb, qc, qd⟩ * y) * y') < fieldNorm y ^ 4 := by
    rw [hs, show ((fieldNorm y : ℤ) : ZOmega) = ⟨fieldNorm y, 0, 0, 0⟩ from rfl]
    refine fieldNorm_lt_of_coords hn ?_ ?_ ?_ ?_
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · simpa using hd
  rw [fieldNorm_mul, hn3] at hlt
  exact lt_of_mul_lt_mul_right (by linarith) (pow_pos hn 3).le

/-- **Bézout**: any two elements of `ℤ[ω]` have a common divisor that is a combination of
them. -/
theorem exists_bezout (x y : ZOmega) :
    ∃ g r s : ZOmega, g = r * x + s * y ∧ g ∣ x ∧ g ∣ y := by
  induction hN : (fieldNorm y).toNat using Nat.strong_induction_on generalizing x y with
  | _ N ih =>
    by_cases hy : y = 0
    · exact ⟨x, 1, 0, by ring, dvd_rfl, hy ▸ dvd_zero x⟩
    obtain ⟨q, r', rfl, hr'⟩ := exists_div_mod x hy
    obtain ⟨g, r, s, hg, hgy, hgr'⟩ :=
      ih _ (by rw [← hN]; exact (Int.toNat_lt_toNat (by linarith [fieldNorm_nonneg r'])).2 hr')
        y r' rfl
    exact ⟨g, s, r - s * q, by rw [hg]; ring, dvd_add (dvd_mul_of_dvd_right hgy q) hgr', hgy⟩

/-- The units of `ℤ[ω]` are the elements of field norm `1`. -/
theorem isUnit_iff_fieldNorm_eq_one {x : ZOmega} : IsUnit x ↔ fieldNorm x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := congrArg fieldNorm u.mul_inv
    rw [fieldNorm_mul, fieldNorm_one] at h
    exact Int.eq_one_of_mul_eq_one_right (fieldNorm_nonneg _) h
  · intro h
    have h1 := fieldNorm_eq_mul x
    rw [h, Int.cast_one] at h1
    exact IsUnit.of_mul_eq_one _ h1.symm

/-- **Totally positive units of `ℤ[√2]` are norms**: if `a² - 2b² = 1` and `a > 0`, then
`a + b√2 = |t|²` for some `t ∈ ℤ[ω]` (it is an even power of `1 + √2`). -/
theorem exists_normSq_eq_of_norm_one {a b : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 1) (ha : 0 < a) :
    ∃ t : ZOmega, normSq t = ofRI a b 0 0 := by
  induction hN : a.toNat using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h₁ : 0 < 3 * a + 4 * b := by nlinarith
      have h₂ : 3 * a + 4 * b < a := by nlinarith
      obtain ⟨t, ht⟩ := ih _ (by omega) (b := 2 * a + 3 * b) (by nlinarith) h₁ rfl
      refine ⟨t * ofRI 1 (-1) 0 0, ?_⟩
      rw [normSq_mul, ht, normSq_ofRI]
      ext <;> simp [ofRI] <;> ring
    · obtain rfl : a = 1 := by nlinarith
      exact ⟨1, by ext <;> simp [ofRI, normSq_eq]⟩
    · have h₁ : 0 < 3 * a - 4 * b := by nlinarith
      have h₂ : 3 * a - 4 * b < a := by nlinarith
      obtain ⟨t, ht⟩ := ih _ (by omega) (b := 3 * b - 2 * a) (by nlinarith) h₁ rfl
      refine ⟨t * ofRI 1 1 0 0, ?_⟩
      rw [normSq_mul, ht, normSq_lam]
      ext <;> simp [ofRI] <;> ring

end ZOmega

end CliffordTExact
