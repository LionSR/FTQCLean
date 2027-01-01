/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The first-moment sum for lossless expansion of random lifts

Let `p, q, b` be natural numbers and `2 ≤ d < q`. In a random `b`-lift of the complete bipartite
graph `K_{p,q}` (`FTQCLean/Stabilizer/Expander/LiftedExpander/RandomLiftExpander.lean`) a set `S` of
`s` left vertices fails to have `(q - d) s` neighbours only if its neighbourhood lies in a set `T`
of `k = (q - d) s` right vertices, which has probability at most `(k / (q b))^{q s}`. Summing over
`S` and `T` (a first-moment, or union, bound) the expected number of bad sets of size `s` is at
most the term

`C(p b, s) · C(q b, k) · (k / (q b))^{q s}`  (`RandomLift.firstMomentTerm`).

This file bounds that term by `(p 3^q s / b)^s` and the sum over `1 ≤ s ≤ m` by `1/8` once
`8 p 3^q m ≤ b`. This is the standard counting argument for lossless expansion of random sparse
bipartite graphs (cf. the existence statement quoted in Fawzi–Grospellier–Leverrier,
arXiv:1808.03821v1, §2, Theorem `thm:exist`, `main.tex` lines 242–247, which cites
Richardson–Urbanke, *Modern Coding Theory*, Theorem 8.7; and its use for quantum expander codes
in Leverrier–Tillich–Zémor, arXiv:1504.00822, §2).

**Estimate.** With `k = (q - d) s` and `q s = k + d s`:

* `C(p b, s) ≤ (e p b / s)^s`;
* `C(q b, k) (k / (q b))^k ≤ k^k / k! ≤ e^k`;
* `(k / (q b))^{d s} ≤ (s / b)^{d s}`, since `k / (q b) ≤ s / b`.

Hence the term is at most `(e^{q - d + 1} p (s / b)^{d - 1})^s ≤ (3^q p s / b)^s`, using
`d ≥ 2`, `s ≤ b` and `e < 3`. If `8 p 3^q m ≤ b`, then `x = p 3^q / b` has `x s ≤ 1/8` for
`s ≤ m`, so `(x s)^s ≤ x · s 8^{-(s-1)} ≤ x`, and the sum over `1 ≤ s ≤ m` is at most
`m x ≤ 1/8`.

## Main statements

* `RandomLift.firstMomentTerm_le`: the term is at most `(p 3^q s / b)^s`.
* `RandomLift.sum_firstMomentTerm_le`: the sum over `1 ≤ s ≤ m` is at most `1/8`.
-/

open Finset Real

namespace RandomLift

/-- The first-moment term for sets of `s` left vertices of a `b`-lift of `K_{p,q}` with fewer
than `(q - d) s` neighbours: `C(p b, s) · C(q b, k) · (k / (q b))^{q s}` with `k = (q - d) s`
(number of sets `S`, times number of sets `T` of size `k`, times the bound on the probability that
the neighbourhood of `S` lies in `T`). -/
noncomputable def firstMomentTerm (p q d b s : ℕ) : ℝ :=
  ((p * b).choose s : ℝ) * ((q * b).choose ((q - d) * s) : ℝ) *
    ((((q - d) * s : ℕ) : ℝ) / ((q * b : ℕ) : ℝ)) ^ (q * s)

/-- **The first-moment term is at most `(p 3^q s / b)^s`** for `2 ≤ d < q` and `1 ≤ s ≤ b`
(see the module docstring for the computation). -/
theorem firstMomentTerm_le {p q d b s : ℕ} (hd : 2 ≤ d) (hdq : d < q) (hs : 1 ≤ s)
    (hsb : s ≤ b) :
    firstMomentTerm p q d b s ≤ ((p : ℝ) * 3 ^ q * s / b) ^ s := by
  unfold firstMomentTerm
  set k := (q - d) * s with hk
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqs : q * s = k + d * s := by rw [hk, ← add_mul, Nat.sub_add_cancel hdq.le]
  set r : ℝ := (k : ℝ) / ((q * b : ℕ) : ℝ) with hr
  set x : ℝ := (s : ℝ) / b with hx
  have hr0 : 0 ≤ r := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hbR]
    exact_mod_cast hsb
  have hrx : r ≤ x := by
    rw [hr, hx, hk, div_le_div_iff₀ (by push_cast; positivity) hbR]
    have hqd : ((q - d : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q d
    push_cast
    have : ((q - d : ℕ) : ℝ) * s * b ≤ q * s * b := by gcongr
    linarith
  have h1 : ((p * b).choose s : ℝ) ≤ (Real.exp 1 * ((p * b : ℕ) : ℝ) / s) ^ s := by
    calc ((p * b).choose s : ℝ)
        ≤ ((p * b : ℕ) : ℝ) ^ s / s.factorial := by
          exact_mod_cast Nat.choose_le_pow_div (α := ℝ) s (p * b)
      _ = (((p * b : ℕ) : ℝ) / s) ^ s * ((s : ℝ) ^ s / s.factorial) := by
          rw [div_pow]; field_simp
      _ ≤ (((p * b : ℕ) : ℝ) / s) ^ s * Real.exp s :=
          mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) s)
            (by positivity)
      _ = (Real.exp 1 * ((p * b : ℕ) : ℝ) / s) ^ s := by
          rw [show Real.exp (s : ℝ) = Real.exp 1 ^ s by rw [← Real.exp_natCast_mul, mul_one],
            ← mul_pow]
          congr 1; ring
  have h2 : ((q * b).choose k : ℝ) * r ^ k ≤ Real.exp k := by
    have hc := Nat.choose_le_pow_div (α := ℝ) k (q * b)
    have hqb : (0 : ℝ) < ((q * b : ℕ) : ℝ) := by push_cast; positivity
    calc ((q * b).choose k : ℝ) * r ^ k
        ≤ ((q * b : ℕ) : ℝ) ^ k / k.factorial * r ^ k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = (k : ℝ) ^ k / k.factorial := by
          rw [hr, div_pow]
          field_simp
      _ ≤ Real.exp k := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) k
  have h3 : r ^ (d * s) ≤ x ^ (d * s) := pow_le_pow_left₀ hr0 hrx _
  set e' : ℝ := Real.exp ((q - d : ℕ) : ℝ) with he'
  have hek : Real.exp k = e' ^ s := by
    rw [he', ← Real.exp_natCast_mul, hk]
    push_cast
    ring_nf
  have hbase : Real.exp 1 * ((p * b : ℕ) : ℝ) / s * e' * x ^ d ≤ (p : ℝ) * 3 ^ q * s / b := by
    have hxd : x ^ d = x ^ (d - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hxd1 : x ^ (d - 1) ≤ x := pow_le_of_le_one hx0 hx1 (by omega)
    have hee : Real.exp 1 * e' ≤ 3 ^ q := by
      rw [he', ← Real.exp_add]
      calc Real.exp (1 + ((q - d : ℕ) : ℝ)) ≤ Real.exp q := by
            rw [Real.exp_le_exp]
            have : ((q - d : ℕ) : ℝ) + 1 ≤ q := by
              exact_mod_cast (show q - d + 1 ≤ q by omega)
            linarith
        _ = Real.exp 1 ^ q := by rw [← Real.exp_natCast_mul, mul_one]
        _ ≤ 3 ^ q := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
    have heq : Real.exp 1 * ((p * b : ℕ) : ℝ) / s * e' * x ^ d =
        (Real.exp 1 * e') * p * x ^ (d - 1) := by
      rw [hxd, hx]
      push_cast
      field_simp
    have hrhs : (p : ℝ) * 3 ^ q * s / b = 3 ^ q * p * x := by
      rw [hx]
      ring
    rw [heq, hrhs]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    calc Real.exp 1 * e' * p * x ^ (d - 1) ≤ 3 ^ q * p * x ^ (d - 1) := by gcongr
      _ ≤ 3 ^ q * p * x := by gcongr
  calc ((p * b).choose s : ℝ) * ((q * b).choose k : ℝ) * r ^ (q * s)
      = ((p * b).choose s : ℝ) * (((q * b).choose k : ℝ) * r ^ k) * r ^ (d * s) := by
        rw [hqs, pow_add]
        ring
    _ ≤ (Real.exp 1 * ((p * b : ℕ) : ℝ) / s) ^ s * Real.exp k * x ^ (d * s) := by
        gcongr
    _ = (Real.exp 1 * ((p * b : ℕ) : ℝ) / s * e' * x ^ d) ^ s := by
        rw [hek, mul_pow, mul_pow, ← pow_mul, mul_comm d s]
    _ ≤ ((p : ℝ) * 3 ^ q * s / b) ^ s := pow_le_pow_left₀ (by positivity) hbase _

/-- **The first-moment sum is at most `1/8`**: for `2 ≤ d < q`, `1 ≤ m` and `8 p 3^q m ≤ b`,
`Σ_{s=1}^{m} C(p b, s) C(q b, (q - d) s) ((q - d) s / (q b))^{q s} ≤ 1/8`. Each term is at most
`(x s)^s ≤ x` with `x = p 3^q / b`, and `m x ≤ 1/8`. -/
theorem sum_firstMomentTerm_le {p q d b m : ℕ} (hd : 2 ≤ d) (hdq : d < q)
    (hb : 8 * (p * 3 ^ q) * m ≤ b) :
    ∑ s ∈ Icc 1 m, firstMomentTerm p q d b s ≤ 1 / 8 := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    refine le_of_eq_of_le (Finset.sum_eq_zero fun s hs ↦ ?_) (by norm_num)
    have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
    simp [firstMomentTerm, Nat.choose_eq_zero_of_lt (show 0 < s by omega)]
  set x : ℝ := (p : ℝ) * 3 ^ q / b with hx
  have hpos : 0 < p * 3 ^ q := by positivity
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  have hbpos : 0 < b := by
    have : 8 * (p * 3 ^ q) * m > 0 := by positivity
    omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hx0 : 0 ≤ x := by positivity
  have hxm : x * m ≤ 1 / 8 := by
    have hbR' : (8 * ((p : ℝ) * 3 ^ q) * m) ≤ b := by exact_mod_cast hb
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hbR]
    linarith
  have hterm : ∀ s ∈ Icc 1 m, firstMomentTerm p q d b s ≤ x := by
    intro s hs
    obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.1 hs
    have hsb : s ≤ b := by
      have : m ≤ 8 * (p * 3 ^ q) * m := Nat.le_mul_of_pos_left m (by positivity)
      omega
    refine (firstMomentTerm_le hd hdq hs1 hsb).trans ?_
    have hxs : (p : ℝ) * 3 ^ q * s / b = x * s := by rw [hx]; ring
    have hsR : (s : ℝ) ≤ m := by exact_mod_cast hsm
    have hxs8 : x * s ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hsR hx0).trans hxm
    have h8 : (s : ℝ) ≤ 8 ^ (s - 1) := by
      have : s - 1 < 8 ^ (s - 1) := Nat.lt_pow_self (by norm_num)
      exact_mod_cast (show s ≤ 8 ^ (s - 1) by omega)
    rw [hxs]
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h8
    calc (x * ((t + 1 : ℕ) : ℝ)) ^ (t + 1)
        = x * ((t + 1 : ℕ) : ℝ) * (x * ((t + 1 : ℕ) : ℝ)) ^ t := by ring
      _ ≤ x * (8 ^ t : ℝ) * (1 / 8) ^ t := by
          gcongr
      _ = x := by
          rw [mul_assoc, ← mul_pow]
          norm_num
  calc ∑ s ∈ Icc 1 m, firstMomentTerm p q d b s ≤ ∑ _s ∈ Icc 1 m, x :=
        Finset.sum_le_sum hterm
    _ = x * m := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    _ ≤ 1 / 8 := hxm

end RandomLift
