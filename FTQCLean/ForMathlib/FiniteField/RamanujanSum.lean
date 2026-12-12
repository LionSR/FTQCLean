/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Ramanujan sums

For `q ≥ 1` the **Ramanujan sum** is the sum of the `n`-th powers of the primitive `q`-th roots
of unity:
`c_q(n) = ∑_{0 ≤ a < q, gcd(a, q) = 1} e(a n / q)`, where `e(x) = exp(2πi x)`.

* `sum_range_root_pow`: the full sum `∑_{a < q} e(a n / q)` is `q` if `q ∣ n` and `0` otherwise;
* `sum_divisors_ramanujan`: `∑_{d ∣ q} c_d(n) = ∑_{a < q} e(a n / q)` (group `a` by `gcd(a, q)`);
* `ramanujan_eq` (**Ramanujan's formula**): `c_q(n) = ∑_{d ∣ q, d ∣ n} μ(q / d) d`; in particular
  `c_q(n)` is an integer;
* `ramanujan_one`: the sum of the primitive `q`-th roots of unity is `μ(q)`;
* `ramanujan_zero`: `c_q(0) = φ(q)`;
* `c_mul`: `q ↦ c_q(n)` is multiplicative, since it is the Dirichlet convolution of `μ` with the
  multiplicative function `d ↦ d · [d ∣ n]`.

## References
* S. Ramanujan, *On certain trigonometrical sums and their applications in the theory of
  numbers*, Trans. Cambridge Philos. Soc. 22 (1918), 259–276.
-/

open Finset Complex
open scoped ArithmeticFunction.Moebius

namespace Ramanujan

/-- The root of unity `e(1/q) = exp(2πi/q)`. -/
noncomputable def root (q : ℕ) : ℂ := exp (2 * Real.pi * I / q)

theorem isPrimitiveRoot_root {q : ℕ} (hq : q ≠ 0) : IsPrimitiveRoot (root q) q :=
  isPrimitiveRoot_exp q hq

/-- The **Ramanujan sum** `c_q(n)`. -/
noncomputable def c (q n : ℕ) : ℂ :=
  ∑ a ∈ range q with q.Coprime a, root q ^ (a * n)

theorem root_pow_of_dvd {q g : ℕ} (hq : q ≠ 0) (hg : g ∣ q) : root q ^ g = root (q / g) := by
  have hg0 : g ≠ 0 := fun h => hq (Nat.eq_zero_of_zero_dvd (h ▸ hg))
  rw [root, root, ← exp_nat_mul, Nat.cast_div hg (by exact_mod_cast hg0)]
  congr 1
  have : (g : ℂ) ≠ 0 := by exact_mod_cast hg0
  have : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  field_simp

/-- **Orthogonality**: `∑_{a < q} e(a n / q) = q · [q ∣ n]`. -/
theorem sum_range_root_pow {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    ∑ a ∈ range q, root q ^ (a * n) = if q ∣ n then (q : ℂ) else 0 := by
  have hζ := isPrimitiveRoot_root hq
  have hpow : ∀ a, root q ^ (a * n) = (root q ^ n) ^ a := fun a => by rw [← pow_mul, mul_comm]
  simp only [hpow]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp
  · have hne : root q ^ n - 1 ≠ 0 := sub_ne_zero.mpr fun h1 => h ((hζ.pow_eq_one_iff_dvd n).mp h1)
    have hgeom := geom_sum_mul (root q ^ n) q
    have h1 : (root q ^ n) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [h1, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right hne

/-- Grouping `a < q` by `gcd(q, a)`: `∑_{a < q} e(a n / q) = ∑_{d ∣ q} c_d(n)`. -/
theorem sum_divisors_c {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    ∑ d ∈ q.divisors, c d n = ∑ a ∈ range q, root q ^ (a * n) := by
  rw [← Nat.sum_div_divisors]
  rw [← sum_fiberwise_of_maps_to (s := range q) (g := fun a => q.gcd a) (t := q.divisors)
    (fun a _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q a, hq⟩)]
  refine sum_congr rfl fun g hg => ?_
  have hgq : g ∣ q := Nat.dvd_of_mem_divisors hg
  have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
  obtain ⟨m, rfl⟩ := hgq
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hq (by simp [h])
  rw [Nat.mul_div_cancel_left m hg0, c]
  refine sum_nbij' (fun b => g * b) (fun a => a / g) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_range] at hb ⊢
    refine ⟨Nat.mul_lt_mul_of_pos_left hb.1 hg0, ?_⟩
    rw [Nat.gcd_mul_left, hb.2, mul_one]
  · intro a ha
    simp only [mem_filter, mem_range] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨b, rfl⟩ : g ∣ a := ha2 ▸ Nat.gcd_dvd_right _ _
    rw [Nat.mul_div_cancel_left b hg0]
    refine ⟨Nat.lt_of_mul_lt_mul_left ha1, ?_⟩
    rw [Nat.gcd_mul_left] at ha2
    exact (Nat.mul_eq_left hg0.ne').mp ha2
  · intro b _
    exact Nat.mul_div_cancel_left b hg0
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    exact Nat.mul_div_cancel' (ha.2 ▸ Nat.gcd_dvd_right _ _)
  · intro b _
    rw [mul_assoc, pow_mul (root (g * m)), root_pow_of_dvd hq (dvd_mul_right g m),
      Nat.mul_div_cancel_left m hg0, pow_mul]

/-- **Ramanujan's formula**: `c_q(n) = ∑_{d ∣ q} μ(q / d) · d · [d ∣ n]`. -/
theorem c_eq {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    c q n = ∑ d ∈ q.divisors, (μ (q / d) : ℂ) * if d ∣ n then (d : ℂ) else 0 := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := fun d => c d n)
    (g := fun d => if d ∣ n then (d : ℂ) else 0)).mp (fun d hd => by
      rw [sum_divisors_c hd.ne', sum_range_root_pow hd.ne']) q (Nat.pos_of_ne_zero hq)
  rw [← key, Nat.sum_divisorsAntidiagonal' (fun x y => μ x • if y ∣ n then (y : ℂ) else 0)]
  refine sum_congr rfl fun d _ => ?_
  rw [zsmul_eq_mul]

/-- Ramanujan sums are integers. -/
theorem c_eq_int {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    c q n = ((∑ d ∈ q.divisors with d ∣ n, μ (q / d) * d : ℤ) : ℂ) := by
  rw [c_eq hq, sum_filter]
  push_cast
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- The sum of the primitive `q`-th roots of unity is `μ(q)`. -/
theorem c_one {q : ℕ} (hq : q ≠ 0) : c q 1 = μ q := by
  rw [c_eq hq]
  rw [sum_eq_single 1]
  · simp
  · intro d _ hd1
    simp [Nat.dvd_one, hd1]
  · intro h
    exact absurd (Nat.one_mem_divisors.mpr hq) h

/-- `c_q(0) = φ(q)`. -/
theorem c_zero (q : ℕ) : c q 0 = q.totient := by
  rw [c, Nat.totient_eq_card_coprime]
  simp

/-- The multiplicative function `d ↦ d · [d ∣ n]`. -/
def divId (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ∣ n then (d : ℤ) else 0, by simp⟩

theorem divId_apply (n d : ℕ) : divId n d = if d ∣ n then (d : ℤ) else 0 := rfl

theorem isMultiplicative_divId (n : ℕ) : (divId n).IsMultiplicative := by
  refine ⟨by simp [divId_apply], fun {a b} hab => ?_⟩
  simp only [divId_apply]
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n
  · simp [ha, hb, hab.mul_dvd_of_dvd_of_dvd ha hb]
  · have : ¬a * b ∣ n := fun h => hb (dvd_of_mul_left_dvd h)
    simp only [this, hb, ↓reduceIte, mul_zero]
  · have : ¬a * b ∣ n := fun h => ha (dvd_of_mul_right_dvd h)
    simp only [this, ha, ↓reduceIte, zero_mul]
  · have : ¬a * b ∣ n := fun h => ha (dvd_of_mul_right_dvd h)
    simp only [this, ha, ↓reduceIte, zero_mul]

theorem c_eq_moebius_mul {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    c q n = ((μ * divId n) q : ℂ) := by
  rw [c_eq_int hq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun x y => μ x * divId n y),
    sum_filter]
  push_cast
  refine sum_congr rfl fun d _ => ?_
  split_ifs with h <;> simp [divId_apply, h]

/-- **Multiplicativity of Ramanujan sums** in `q`. -/
theorem c_mul {q₁ q₂ : ℕ} (h : q₁.Coprime q₂) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (n : ℕ) :
    c (q₁ * q₂) n = c q₁ n * c q₂ n := by
  rw [c_eq_moebius_mul (mul_ne_zero h₁ h₂), c_eq_moebius_mul h₁, c_eq_moebius_mul h₂,
    (ArithmeticFunction.isMultiplicative_moebius.mul
      (isMultiplicative_divId n)).map_mul_of_coprime h]
  push_cast
  ring

end Ramanujan
