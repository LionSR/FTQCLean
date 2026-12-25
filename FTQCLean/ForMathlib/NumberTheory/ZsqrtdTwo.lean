/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# `ℤ[√2]` is norm-Euclidean

Division with remainder in `ℤ[√2]`: round the two coordinates of `x ȳ / N(y)` to the nearest
integers. The remainder `r` satisfies `|N(r)| ≤ |N(y)| / 2`, because `|s² - 2t²| ≤ 1/2` when
`|s|, |t| ≤ 1/2`. Hence `ℤ[√2]` is a Euclidean domain, a principal ideal domain and a Dedekind
domain. With the basis `1, √2` over `ℤ`, the absolute norm of the principal ideal `(x)` is
`|a² - 2b²|` for `x = a + b√2` (`Zsqrtd.absNorm_span_singleton_two`).

These are the arithmetic facts about `ℤ[√2]` used for the divisor sums of the unconditional
norm equation (Gottesman, Theorem 15.2 (i); see `docs/paper-gaps/thm15_2_clause_i.tex`).
-/

namespace Zsqrtd

/-- `2` is not the square of an integer. -/
theorem two_ne_mul_self (n : ℤ) : (2 : ℤ) ≠ n * n := by
  intro h
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> omega

theorem norm_eq_zero_iff_two {x : ℤ√2} : x.norm = 0 ↔ x = 0 :=
  norm_eq_zero two_ne_mul_self x

/-- Rounding `p / n` to the nearest integer, for `n ≠ 0`. -/
def roundDiv (p n : ℤ) : ℤ := Int.sign n * ((2 * p + |n|) / (2 * |n|))

theorem roundDiv_spec (p : ℤ) {n : ℤ} (hn : n ≠ 0) :
    -|n| ≤ 2 * (p - n * roundDiv p n) ∧ 2 * (p - n * roundDiv p n) ≤ |n| := by
  have ha : 0 < |n| := abs_pos.2 hn
  have h1 := Int.emod_add_mul_ediv (2 * p + |n|) (2 * |n|)
  have h2 := Int.emod_nonneg (2 * p + |n|) (by omega : 2 * |n| ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * p + |n|) (by omega : 0 < 2 * |n|)
  have key : n * roundDiv p n = |n| * ((2 * p + |n|) / (2 * |n|)) := by
    unfold roundDiv
    rcases lt_or_gt_of_ne hn with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]; ring
    · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]; ring
  rw [key]
  constructor <;> linarith

/-- The Euclidean quotient: the rounding of `x ȳ / N(y)`. -/
def quot (x y : ℤ√2) : ℤ√2 :=
  ⟨roundDiv (x * star y).re y.norm, roundDiv (x * star y).im y.norm⟩

theorem quot_zero (x : ℤ√2) : quot x 0 = 0 := by
  ext <;> simp [quot, roundDiv]

/-- The remainder of the rounding division has norm less than the divisor, in absolute
value: `|N(x - y q)| ≤ |N(y)| / 2`. -/
theorem natAbs_norm_sub_mul_quot_lt (x : ℤ√2) {y : ℤ√2} (hy : y ≠ 0) :
    (x - y * quot x y).norm.natAbs < y.norm.natAbs := by
  have hn : y.norm ≠ 0 := fun h => hy (norm_eq_zero_iff_two.1 h)
  set n := y.norm with hn_def
  set z := x * star y with hz
  obtain ⟨ha1, ha2⟩ := roundDiv_spec z.re hn
  obtain ⟨hb1, hb2⟩ := roundDiv_spec z.im hn
  set s := z.re - n * roundDiv z.re n
  set t := z.im - n * roundDiv z.im n
  have hrs : (x - y * quot x y) * star y = ⟨s, t⟩ := by
    have hyy : y * star y = (n : ℤ√2) := (norm_eq_mul_conj y).symm
    have : (x - y * quot x y) * star y = z - (n : ℤ√2) * quot x y := by
      rw [sub_mul, mul_comm y, mul_assoc, hyy, hz]; ring
    rw [this]
    change z - (n : ℤ√2) * ⟨roundDiv z.re n, roundDiv z.im n⟩ = ⟨s, t⟩
    ext <;> simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_intCast, Zsqrtd.im_intCast, s, t] <;> ring
  have hN : (x - y * quot x y).norm * n = s * s - 2 * t * t := by
    have := congrArg norm hrs
    rw [norm_mul, norm_conj] at this
    rw [this, norm_def]
  have hn2 : 0 < n ^ 2 := by positivity
  have habs : |(x - y * quot x y).norm * n| < n ^ 2 := by
    rw [hN, abs_lt]
    have hs : 4 * s ^ 2 ≤ n ^ 2 := by
      have := abs_le.2 ⟨ha1, ha2⟩
      rw [abs_mul, abs_two] at this
      nlinarith [sq_abs s, sq_abs n, abs_nonneg s]
    have ht : 4 * t ^ 2 ≤ n ^ 2 := by
      have := abs_le.2 ⟨hb1, hb2⟩
      rw [abs_mul, abs_two] at this
      nlinarith [sq_abs t, sq_abs n, abs_nonneg t]
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  rw [abs_mul, ← sq_abs n] at habs
  have hpos : 0 < |n| := abs_pos.2 hn
  have hlt : |(x - y * quot x y).norm| < |n| := by
    by_contra h
    push Not at h
    nlinarith
  zify
  exact hlt

theorem natAbs_norm_le_mul (x : ℤ√2) {y : ℤ√2} (hy : y ≠ 0) :
    x.norm.natAbs ≤ (x * y).norm.natAbs := by
  rw [norm_mul, Int.natAbs_mul]
  have : y.norm.natAbs ≠ 0 := by
    simpa [Int.natAbs_eq_zero] using fun h => hy (norm_eq_zero_iff_two.1 h)
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this)

/-- **`ℤ[√2]` is a Euclidean domain** for the absolute value of the norm. -/
instance instEuclideanDomainTwo : EuclideanDomain (ℤ√2) :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := quot
    remainder := fun x y => x - y * quot x y
    quotient_zero := quot_zero
    quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ norm)).wf
    remainder_lt := natAbs_norm_sub_mul_quot_lt
    mul_left_not_lt := fun a _ hb => not_lt_of_ge (natAbs_norm_le_mul a hb) }

/-- The coordinates `(a, b)` of `a + b√d`, as a `ℤ`-linear equivalence. -/
def equivFinTwo (d : ℤ) : ℤ√d ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.re, x.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp [zsmul_eq_mul]
  left_inv x := by simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The basis `1, √d` of `ℤ√d` over `ℤ`. -/
noncomputable def basisOneSqrtd (d : ℤ) : Module.Basis (Fin 2) ℤ (ℤ√d) :=
  Module.Basis.ofEquivFun (equivFinTwo d)

instance (d : ℤ) : Module.Free ℤ (ℤ√d) := Module.Free.of_basis (basisOneSqrtd d)

instance (d : ℤ) : Module.Finite ℤ (ℤ√d) := Module.Finite.of_basis (basisOneSqrtd d)

/-- The algebra norm of `ℤ√d` over `ℤ` is `a² - d b²`. -/
theorem algebraNorm_eq (d : ℤ) (x : ℤ√d) : Algebra.norm ℤ x = x.norm := by
  rw [Algebra.norm_eq_matrix_det (basisOneSqrtd d), Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, basisOneSqrtd, equivFinTwo,
    norm_def]

/-- The absolute norm of a principal ideal of `ℤ[√2]` is `|a² - 2b²|`. -/
theorem absNorm_span_singleton_two (x : ℤ√2) :
    Ideal.absNorm (Ideal.span {x}) = x.norm.natAbs := by
  rw [Ideal.absNorm_span_singleton, algebraNorm_eq]

instance (d : ℤ) : Infinite (ℤ√d) :=
  Infinite.of_injective (fun n : ℤ => (n : ℤ√d)) fun a b h => by
    simpa using congrArg Zsqrtd.re h

instance : Ring.HasFiniteQuotients (ℤ√2) := .of_module_finite ℤ _

end Zsqrtd
