/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryPNT

/-!
# The elementary prime number theorem, part 2: the Tauberian argument

**Theorem** (`ElementaryPNT.tendsto_psi_div`). `ψ(x)/x → 1`, i.e. `R(x) = ψ(x) - x = o(x)`.

The proof is Erdős–Selberg's, entirely elementary, from Selberg's inequality
`|R(x)| log² x ≤ ∑_{n ≤ x} a(n) |R(x/n)| + O(x log x)` (`ElementaryPNT.abs_R_mul_log_sq_le`).

* `exists_good_point`: since `∑ R(m)/(m(m+1))` is bounded and `R` cannot change sign between
  consecutive integers while staying large, every block `(y, K y]`, `K = e^{60/α + 2}`, contains
  an integer `m` with `|R(m)| ≤ (α/2) m`.
* `good_interval`: by Selberg's short-interval bound, then `|R(t)| ≤ (3α/4) t` for
  `t ∈ [m, (1 + α/8) m]`.
* `exists_good_set`: the `n ≤ x` with `x/n` in such good intervals carry `a(n)/n`-mass
  `≥ α² log² x / 10000`, out of a total `log² x + O(log x)` (`sum_a_div_le`).
* `improve`: hence if `|R(y)| ≤ α y` eventually (`0 < α ≤ 6`), then
  `|R(x)| ≤ (α - α³/80000) x` eventually.
* `eventually_abs_R_le`: the infimum of the admissible `α` is `0`, since `α = 6` is admissible
  (Chebyshev) and the improvement would push any positive infimum lower.

## References

* A. Selberg, *An elementary proof of the prime-number theorem*, Ann. of Math. 50 (1949).
* P. Erdős, *On a new method in elementary number theory which leads to an elementary proof of
  the prime number theorem*, Proc. Nat. Acad. Sci. 35 (1949).
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, §22.15–22.17.
-/

open Finset Real ArithmeticFunction
open scoped Chebyshev

namespace ElementaryPNT

lemma R_succ (m : ℕ) : R ((m + 1 : ℕ) : ℝ) = R m + Λ (m + 1) - 1 := by
  rw [R_nat, R_nat, PsiLimit.P_succ]
  push_cast
  ring

/-- One step keeps the sign of `R` when `|R|` is large at both ends. -/
lemma sign_step {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 100 / a ^ 2 + 100 ≤ (m : ℝ))
    (h1 : a / 2 * m < |R m|) (h2 : a / 2 * ((m + 1 : ℕ) : ℝ) < |R ((m + 1 : ℕ) : ℝ)|) :
    (0 < R m ↔ 0 < R ((m + 1 : ℕ) : ℝ)) := by
  have hm0 : (100 : ℝ) ≤ m := by
    have : 0 ≤ 100 / a ^ 2 := by positivity
    linarith
  have hstep := R_succ m
  have hΛ0 : 0 ≤ Λ (m + 1) := vonMangoldt_nonneg
  have hΛ1 : Λ (m + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_le_log
  have hlog := VonMangoldtMertens.log_le_two_sqrt (x := ((m + 1 : ℕ) : ℝ)) (by positivity)
  push_cast at hstep hΛ1 hlog h2 ⊢
  -- `a m ≥ 1` and `a m > 2 √(m+1)`
  have ham2 : 100 ≤ a ^ 2 * m := by
    have := mul_le_mul_of_nonneg_left hm (sq_nonneg a)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this
    nlinarith [sq_nonneg a]
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ m + 1 by positivity)
  have hs0 := Real.sqrt_nonneg ((m : ℝ) + 1)
  have ham : 2 * Real.sqrt ((m : ℝ) + 1) < a * m := by
    have h4 : (2 * Real.sqrt ((m : ℝ) + 1)) ^ 2 < (a * m) ^ 2 := by
      rw [mul_pow, hsq, mul_pow]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h4
  have ham1 : 1 < a * m := by nlinarith
  constructor
  · intro hR
    by_contra hR'
    push Not at hR'
    rw [abs_of_nonpos hR'] at h2
    rw [abs_of_pos hR] at h1
    nlinarith
  · intro hR
    by_contra hR'
    push Not at hR'
    rw [abs_of_nonpos hR'] at h1
    rw [abs_of_pos hR] at h2
    nlinarith

/-- `|∑_{M₁ < m ≤ M₂} R(m)/(m(m+1))| ≤ 26`. -/
lemma abs_sum_R_div_Ioc_le {M₁ M₂ : ℕ} (h1 : 1 ≤ M₁) (h12 : M₁ ≤ M₂) :
    |∑ m ∈ Ioc M₁ M₂, R m / (m * (m + 1))| ≤ 26 := by
  have e := sum_Ioc_consecutive (fun m : ℕ => R m / (m * (m + 1))) (Nat.zero_le M₁) h12
  have hA := abs_sum_R_div_le M₁ h1
  have hB := abs_sum_R_div_le M₂ (h1.trans h12)
  have : ∑ m ∈ Ioc M₁ M₂, R m / (m * (m + 1)) =
      ∑ m ∈ Ioc 0 M₂, R m / (m * (m + 1)) - ∑ m ∈ Ioc 0 M₁, R m / (m * (m + 1)) := by
    rw [← e]; ring
  rw [this]
  rw [abs_le] at hA hB ⊢
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

/-- `∑_{M₁ < m ≤ M₂} 1/(m+1) ≥ log (M₂ + 2) - log 2 - log (M₁ + 1)`. -/
lemma sum_inv_succ_Ioc_ge {M₁ M₂ : ℕ} (h12 : M₁ ≤ M₂) :
    Real.log (M₂ + 2) - Real.log 2 - Real.log (M₁ + 1) ≤ ∑ m ∈ Ioc M₁ M₂, (1 : ℝ) / (m + 1) := by
  have e := sum_Ioc_consecutive (fun m : ℕ => (1 : ℝ) / (m + 1)) (Nat.zero_le M₁) h12
  have hA := PsiLimit.sum_le_log M₁
  have hB := PsiLimit.log_le_sum M₂
  have : ∑ m ∈ Ioc M₁ M₂, (1 : ℝ) / (m + 1) =
      ∑ m ∈ Ioc 0 M₂, (1 : ℝ) / (m + 1) - ∑ m ∈ Ioc 0 M₁, (1 : ℝ) / (m + 1) := by
    rw [← e]; ring
  rw [this]
  linarith

/-- **Good points**: for `y ≥ 100/a² + 100`, some integer `m ∈ (y, K y]`, `K = e^{60/a + 2}`,
has `|R(m)| ≤ (a/2) m`. Otherwise `R` would keep one sign on `(y, K y]` (`sign_step`), and
`∑ R(m)/(m(m+1))` over this range would exceed `26` in absolute value. -/
theorem exists_good_point {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 100 / a ^ 2 + 100 ≤ y) :
    ∃ m : ℕ, y < m ∧ (m : ℝ) ≤ Real.exp (60 / a + 2) * y ∧ |R m| ≤ a / 2 * m := by
  by_contra h
  push Not at h
  set K := Real.exp (60 / a + 2) with hKdef
  have h100 : (100 : ℝ) ≤ y := by
    have : 0 ≤ 100 / a ^ 2 := by positivity
    linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hK4 : 4 ≤ K := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have h60 : 0 < 60 / a := by positivity
    exact h1.trans (Real.exp_le_exp.2 (by linarith))
  set M₁ := ⌊y⌋₊ with hM₁
  set M₂ := ⌊K * y⌋₊ with hM₂
  have hM₁1 : 1 ≤ M₁ := Nat.le_floor (by push_cast; linarith)
  have hM₁y : (M₁ : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyM₁ : y < M₁ + 1 := Nat.lt_floor_add_one y
  have hM₂y : K * y < M₂ + 1 := Nat.lt_floor_add_one _
  have h12 : M₁ + 1 ≤ M₂ := by
    rw [hM₂]
    refine Nat.le_floor ?_
    push_cast
    nlinarith
  -- every `m ∈ (M₁, M₂]` is in range
  have hin : ∀ m : ℕ, M₁ + 1 ≤ m → m ≤ M₂ → y < m ∧ (m : ℝ) ≤ K * y := by
    intro m hm1 hm2
    constructor
    · have : ((M₁ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast at this
      linarith
    · exact (Nat.cast_le.2 hm2).trans (Nat.floor_le (by positivity))
  have hbig : ∀ m : ℕ, M₁ + 1 ≤ m → m ≤ M₂ → a / 2 * m < |R m| := fun m hm1 hm2 =>
    h m (hin m hm1 hm2).1 (hin m hm1 hm2).2
  -- constant sign
  have hsign : ∀ m : ℕ, M₁ + 1 ≤ m → m ≤ M₂ → (0 < R m ↔ 0 < R ((M₁ + 1 : ℕ) : ℝ)) := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; exact Iff.rfl
    | succ k hk ih =>
      intro hk2
      have hky := (hin k hk (by omega)).1
      have := sign_step ha (m := k) (by linarith) (hbig k hk (by omega)) (hbig (k + 1) (by omega)
        hk2)
      rw [← this]
      exact ih (by omega)
  -- the two cases
  have hmass : a / 2 * ∑ m ∈ Ioc M₁ M₂, (1 : ℝ) / (m + 1) ≤
      |∑ m ∈ Ioc M₁ M₂, R m / (m * (m + 1))| := by
    rw [mul_sum]
    by_cases hs : 0 < R ((M₁ + 1 : ℕ) : ℝ)
    · refine le_trans ?_ (le_abs_self _)
      refine sum_le_sum fun m hm => ?_
      have hm := mem_Ioc.1 hm
      have hpos := (hsign m (by omega) hm.2).2 hs
      have hb := hbig m (by omega) hm.2
      rw [abs_of_pos hpos] at hb
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [le_div_iff₀ (by positivity)]
      calc a / 2 * (1 / ((m : ℝ) + 1)) * (m * (m + 1)) = a / 2 * m := by field_simp
        _ ≤ R m := hb.le
    · refine le_trans ?_ (neg_le_abs _)
      rw [← sum_neg_distrib]
      refine sum_le_sum fun m hm => ?_
      have hm := mem_Ioc.1 hm
      have hneg : ¬ 0 < R m := fun hp => hs ((hsign m (by omega) hm.2).1 hp)
      push Not at hneg
      have hb := hbig m (by omega) hm.2
      rw [abs_of_nonpos hneg] at hb
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [← neg_div, le_div_iff₀ (by positivity)]
      calc a / 2 * (1 / ((m : ℝ) + 1)) * (m * (m + 1)) = a / 2 * m := by field_simp
        _ ≤ -R m := hb.le
  have hup := abs_sum_R_div_Ioc_le hM₁1 (by omega : M₁ ≤ M₂)
  have hlow := sum_inv_succ_Ioc_ge (by omega : M₁ ≤ M₂)
  -- `∑ 1/(m+1) ≥ 60/a`
  have hlogK : Real.log K = 60 / a + 2 := Real.log_exp _
  have hl1 : Real.log (K * y) ≤ Real.log (M₂ + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl2 : Real.log (M₁ + 1) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) hy0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by positivity) hy0.ne', hlogK] at hl1
  have hlog2 := Real.log_two_lt_d9
  have hsum : 60 / a ≤ ∑ m ∈ Ioc M₁ M₂, (1 : ℝ) / (m + 1) := by linarith
  have : a / 2 * (60 / a) ≤ 26 := by
    calc a / 2 * (60 / a) ≤ a / 2 * ∑ m ∈ Ioc M₁ M₂, (1 : ℝ) / (m + 1) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 26 := hmass.trans hup
  have e : a / 2 * (60 / a) = 30 := by field_simp; ring
  linarith

/-- **Good intervals**: if `m ≥ e^{2256/a}` and `|R(m)| ≤ (a/2) m`, then `|R(t)| ≤ (3a/4) t` for
`t ∈ [m, (1 + a/8) m]`, by the short-interval bound for `ψ`. -/
theorem good_interval {a : ℝ} (ha : 0 < a) {m t : ℝ} (hm : Real.exp (2256 / a) ≤ m)
    (hRm : |R m| ≤ a / 2 * m) (hmt : m ≤ t) (ht : t ≤ (1 + a / 8) * m) :
    |R t| ≤ 3 * a / 4 * t := by
  have hm1 : 1 ≤ m := (Real.one_le_exp (by positivity)).trans hm
  have ht0 : 0 < t := by linarith
  have hlt : 2256 / a ≤ Real.log t := by
    rw [← Real.log_exp (2256 / a)]
    exact Real.log_le_log (Real.exp_pos _) (hm.trans hmt)
  have hlt0 : 0 < Real.log t := lt_of_lt_of_le (by positivity) hlt
  have halog : 2256 ≤ a * Real.log t := by
    have := mul_le_mul_of_nonneg_left hlt ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have hinc := psi_sub_mul_log_le hm1 hmt
  have hup : ψ t - ψ m ≤ 2 * (t - m) + a / 8 * t := by
    have h282 : 282 * t ≤ a / 8 * t * Real.log t := by nlinarith
    have : (ψ t - ψ m - 2 * (t - m) - a / 8 * t) * Real.log t ≤ 0 := by nlinarith
    have := (mul_nonpos_iff.1 this)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  have hlow : ψ m ≤ ψ t := Chebyshev.psi_mono hmt
  rw [abs_le] at hRm ⊢
  unfold R at hRm ⊢
  constructor <;> nlinarith

/-- The block lower bound in the form `∑_{v/(1+δ) < n ≤ v} a(n)/n ≥ δ log v - 252`. -/
lemma block_mass {δ v : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 1 ≤ v / (1 + δ)) :
    δ * Real.log v - 252 ≤ ∑ n ∈ Ioc ⌊v / (1 + δ)⌋₊ ⌊v⌋₊, a n / n := by
  have h1δ : 0 < 1 + δ := by linarith
  have hv0 : 0 < v := by
    have e : v = v / (1 + δ) * (1 + δ) := by field_simp
    rw [e]
    positivity
  have hv1 : v / (1 + δ) ≤ v := div_le_self hv0.le (by linarith)
  have h := sum_a_div_Ioc_ge hv hv1
  refine le_trans ?_ h
  rw [le_div_iff₀ hv0]
  have hlv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have hlδ : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  rw [Real.log_div hv0.ne' h1δ.ne']
  have e : 2 * (v / (1 + δ)) * (Real.log v - Real.log (1 + δ)) =
      2 * v * Real.log v / (1 + δ) - 2 * v * Real.log (1 + δ) / (1 + δ) := by ring
  rw [e]
  have h2 : 2 * v * Real.log v / (1 + δ) ≤ 2 * v * Real.log v - δ * v * Real.log v := by
    rw [div_le_iff₀ h1δ]
    nlinarith [mul_nonneg hv0.le hlv, mul_nonneg (mul_nonneg hv0.le hlv) hδ.le]
  have h3 : 0 ≤ 2 * v * Real.log (1 + δ) / (1 + δ) := by positivity
  nlinarith

/-- **The good set**: if `R` is small on a set of `y` of positive logarithmic density, then
`|R(x/n)| ≤ (3α/4)(x/n)` on a set `G` of `n ≤ x` carrying `a(n)/n`-mass `≫ α² log² x`.
The blocks `(y₂ Lʲ, y₂ Lʲ⁺¹]`, `L = K (1 + α/8)`, `j < J ≈ log x / (2 log L)`, each contain a good
interval (`exists_good_point`, `good_interval`), which corresponds to a block of `n`. -/
theorem exists_good_set {α : ℝ} (hα : 0 < α) (hα6 : α ≤ 6) {y₂ x : ℝ}
    (hy₂ : 100 / α ^ 2 + 100 ≤ y₂) (hy₂' : Real.exp (2256 / α) ≤ y₂) (hx1 : 1 ≤ x)
    (hx : 4 * Real.log y₂ + 10000 / α ≤ Real.log x) :
    ∃ G ⊆ Ioc 0 ⌊x⌋₊, (∀ n ∈ G, y₂ ≤ x / n ∧ |R (x / n)| ≤ 3 * α / 4 * (x / n)) ∧
      α ^ 2 * Real.log x ^ 2 / 10000 ≤ ∑ n ∈ G, a n / n := by
  set δ := α / 8 with hδdef
  set K := Real.exp (60 / α + 2) with hKdef
  set L := K * (1 + δ) with hLdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef]; linarith
  have hx0 : 0 < x := by linarith
  have hy100 : 100 ≤ y₂ := by
    have : 0 ≤ 100 / α ^ 2 := by positivity
    linarith
  have hy0 : 0 < y₂ := by linarith
  have hly : 0 ≤ Real.log y₂ := Real.log_nonneg (by linarith)
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  have hK0 : 0 < K := Real.exp_pos _
  have hL1 : 1 ≤ L := by rw [hLdef]; nlinarith
  have hL0 : 0 < L := by linarith
  have hlogK : Real.log K = 60 / α + 2 := Real.log_exp _
  have hlogL : Real.log L = Real.log K + Real.log (1 + δ) :=
    Real.log_mul hK0.ne' (by linarith)
  have hlδ : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith); linarith
  have hlδ0 : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hLpos : 0 < Real.log L := by
    rw [hlogL, hlogK]; have : 0 < 60 / α := by positivity
    linarith
  have hLle : Real.log L ≤ 78 / α := by
    rw [hlogL, hlogK]
    have h18 : 3 ≤ 18 / α := by rw [le_div_iff₀ hα]; linarith
    have : 60 / α + 18 / α = 78 / α := by ring
    linarith
  have hlx : 2 * Real.log L ≤ Real.log x := by
    have : 156 / α ≤ 10000 / α := div_le_div_of_nonneg_right (by norm_num) hα.le
    have h2 : 2 * (78 / α) = 156 / α := by ring
    linarith
  set J := ⌊Real.log x / (2 * Real.log L)⌋₊ with hJdef
  have hz1 : 1 ≤ Real.log x / (2 * Real.log L) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hJle : (J : ℝ) * Real.log L ≤ Real.log x / 2 := by
    have := Nat.floor_le (show 0 ≤ Real.log x / (2 * Real.log L) by positivity)
    rw [← hJdef] at this
    have e : Real.log x / (2 * Real.log L) * Real.log L = Real.log x / 2 := by
      field_simp
    calc (J : ℝ) * Real.log L ≤ Real.log x / (2 * Real.log L) * Real.log L :=
          mul_le_mul_of_nonneg_right this hLpos.le
      _ = _ := e
  have hJge : Real.log x / (4 * Real.log L) ≤ J := by
    have h1 := Nat.lt_floor_add_one (Real.log x / (2 * Real.log L))
    have h2 : (1 : ℝ) ≤ J := by
      rw [hJdef]; exact_mod_cast Nat.le_floor (by exact_mod_cast hz1)
    rw [← hJdef] at h1
    have e : Real.log x / (4 * Real.log L) = Real.log x / (2 * Real.log L) / 2 := by
      field_simp; ring
    rw [e]
    linarith
  -- `y₂ L^J ≤ x`, and `log (y₂ Lʲ) = log y₂ + j log L`
  have hlogpow : ∀ j : ℕ, Real.log (y₂ * L ^ j) = Real.log y₂ + j * Real.log L := fun j => by
    rw [Real.log_mul hy0.ne' (pow_pos hL0 j).ne', Real.log_pow]
  have hyLJ : y₂ * L ^ J ≤ x := by
    rw [← Real.log_le_log_iff (by positivity) hx0, hlogpow]
    have : 0 ≤ 10000 / α := by positivity
    linarith
  -- good points
  have hpt : ∀ j : ℕ, ∃ m : ℕ, y₂ * L ^ j < m ∧ (m : ℝ) ≤ K * (y₂ * L ^ j) ∧
      |R m| ≤ α / 2 * m := fun j =>
    exists_good_point hα (le_trans hy₂ (le_mul_of_one_le_right hy0.le (one_le_pow₀ hL1)))
  choose m hm1 hm2 hm3 using hpt
  set B : ℕ → Finset ℕ := fun j => Ioc ⌊x / m j / (1 + δ)⌋₊ ⌊x / m j⌋₊ with hBdef
  have hmpos : ∀ j, (0 : ℝ) < m j := fun j =>
    lt_of_lt_of_le (by positivity) (hm1 j).le
  have hm1' : ∀ j, (m j : ℝ) * (1 + δ) ≤ y₂ * L ^ (j + 1) := fun j => by
    calc (m j : ℝ) * (1 + δ) ≤ K * (y₂ * L ^ j) * (1 + δ) :=
          mul_le_mul_of_nonneg_right (hm2 j) (by linarith)
      _ = y₂ * L ^ (j + 1) := by rw [hLdef, pow_succ]; ring
  -- membership facts
  have hmem : ∀ j n, n ∈ B j → 0 < n ∧ (m j : ℝ) ≤ x / n ∧ x / n < (m j) * (1 + δ) := by
    intro j n hn
    simp only [hBdef, mem_Ioc] at hn
    have hu := Nat.lt_of_floor_lt hn.1
    have hv := (Nat.le_floor_iff (by positivity)).1 hn.2
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hn; omega
      · exact h
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine ⟨hn0, ?_, ?_⟩
    · rw [le_div_iff₀ hn0']
      rw [le_div_iff₀ (hmpos j)] at hv
      linarith
    · rw [div_lt_iff₀ hn0']
      rw [div_div, div_lt_iff₀ (by have := hmpos j; positivity)] at hu
      linarith
  have hgood : ∀ j n, n ∈ B j → y₂ ≤ x / n ∧ |R (x / n)| ≤ 3 * α / 4 * (x / n) := by
    intro j n hn
    obtain ⟨-, h1, h2⟩ := hmem j n hn
    have hyj : y₂ ≤ m j := le_trans (le_mul_of_one_le_right hy0.le (one_le_pow₀ hL1))
      (hm1 j).le
    refine ⟨hyj.trans h1, good_interval hα (hy₂'.trans hyj) (hm3 j) h1 ?_⟩
    rw [hδdef] at h2
    linarith
  refine ⟨(range J).biUnion B, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hn
    obtain ⟨hn0, h1, -⟩ := hmem j n hj
    refine mem_Ioc.2 ⟨hn0, Nat.le_floor ?_⟩
    have hmj1 : (1 : ℝ) ≤ m j := le_trans (by linarith) (le_trans
      (le_mul_of_one_le_right hy0.le (one_le_pow₀ hL1)) (hm1 j).le)
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [le_div_iff₀ hn0'] at h1
    nlinarith
  · intro n hn
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hn
    exact hgood j n hj
  · -- disjointness
    have hdisj : (↑(range J) : Set ℕ).PairwiseDisjoint B := by
      intro j _ j' _ hne
      refine disjoint_left.2 fun n hn hn' => ?_
      obtain ⟨-, h1, h2⟩ := hmem j n hn
      obtain ⟨-, h1', h2'⟩ := hmem j' n hn'
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : y₂ * L ^ (j + 1) ≤ y₂ * L ^ j' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 h) hy0.le
        linarith [hm1' j, hm1 j']
      · have : y₂ * L ^ (j' + 1) ≤ y₂ * L ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 h) hy0.le
        linarith [hm1' j', hm1 j]
    rw [sum_biUnion hdisj]
    -- each block has mass at least `δ log x / 4`
    have hblock : ∀ j ∈ range J, δ * Real.log x / 4 ≤ ∑ n ∈ B j, a n / n := by
      intro j hj
      have hjJ : j + 1 ≤ J := mem_range.1 hj
      have hYj : y₂ * L ^ (j + 1) ≤ x :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hjJ) hy0.le) hyLJ
      have hu1 : 1 ≤ x / m j / (1 + δ) := by
        rw [div_div, le_div_iff₀ (by have := hmpos j; positivity)]
        linarith [hm1' j]
      have hbm := block_mass hδ0 hδ1 hu1
      -- `log (x / m j) ≥ log x / 2 - log y₂`
      have hlv : Real.log x / 2 - Real.log y₂ ≤ Real.log (x / m j) := by
        rw [Real.log_div hx0.ne' (hmpos j).ne']
        have : Real.log (m j) ≤ Real.log (y₂ * L ^ J) := by
          refine Real.log_le_log (hmpos j) ?_
          have h1 : (m j : ℝ) ≤ (m j) * (1 + δ) := le_mul_of_one_le_right (hmpos j).le (by linarith)
          exact h1.trans ((hm1' j).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hL1 hjJ) hy0.le))
        rw [hlogpow] at this
        linarith
      have hδx : δ * Real.log y₂ + 252 ≤ δ * Real.log x / 4 := by
        have h1 : 4 * Real.log y₂ + 1008 / δ ≤ Real.log x := by
          have : 1008 / δ ≤ 10000 / α := by
            rw [hδdef, div_div_eq_mul_div]
            exact div_le_div_of_nonneg_right (by norm_num) hα.le
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hδ0.le
        rw [mul_add, mul_div_cancel₀ _ hδ0.ne'] at h2
        linarith
      nlinarith
    calc α ^ 2 * Real.log x ^ 2 / 10000 ≤ J * (δ * Real.log x / 4) := by
          have hlx0 : 0 ≤ Real.log x := by linarith
          have h1 : α * Real.log x / 78 ≤ Real.log x / Real.log L := by
            rw [div_le_div_iff₀ (by norm_num) hLpos]
            have := mul_le_mul_of_nonneg_left hLle (mul_nonneg hα.le hlx0)
            rw [show α * Real.log x * (78 / α) = 78 * Real.log x by field_simp] at this
            linarith
          have h2 : Real.log x / Real.log L / 4 ≤ J := by
            have e : Real.log x / (4 * Real.log L) = Real.log x / Real.log L / 4 := by
              field_simp
            linarith
          have h3 : α * Real.log x / 312 ≤ J := by linarith
          have h4 : 0 ≤ δ * Real.log x / 4 := by positivity
          calc α ^ 2 * Real.log x ^ 2 / 10000 ≤ α * Real.log x / 312 * (δ * Real.log x / 4) := by
                rw [hδdef]
                have : 0 ≤ α ^ 2 * Real.log x ^ 2 := by positivity
                nlinarith
            _ ≤ J * (δ * Real.log x / 4) := mul_le_mul_of_nonneg_right h3 h4
      _ = ∑ j ∈ range J, δ * Real.log x / 4 := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range J, ∑ n ∈ B j, a n / n := sum_le_sum hblock

/-- **The improvement step**: if `|R(y)| ≤ α y` for all large `y` (`0 < α ≤ 6`), then
`|R(x)| ≤ (α - α³/80000) x` for all large `x`. Selberg's inequality bounds `|R(x)| log² x` by
`∑ a(n) |R(x/n)|`; on the good set the bound `α x/n` improves to `(3α/4) x/n`. -/
theorem improve {α y₀ : ℝ} (hα : 0 < α) (hα6 : α ≤ 6) (hy₀ : 1 ≤ y₀)
    (hR : ∀ y, y₀ ≤ y → |R y| ≤ α * y) :
    ∃ y₁, ∀ x, y₁ ≤ x → |R x| ≤ (α - α ^ 3 / 80000) * x := by
  set y₂ := max y₀ (max (100 / α ^ 2 + 100) (Real.exp (2256 / α))) with hy₂def
  have hy₂0 : y₀ ≤ y₂ := le_max_left _ _
  have hy₂1 : 100 / α ^ 2 + 100 ≤ y₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hy₂2 : Real.exp (2256 / α) ≤ y₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hy₂pos : 1 ≤ y₂ := hy₀.trans hy₂0
  set C₁ := 430 * α + 756 * y₂ + 1323 with hC₁
  set T := max 1 (max (4 * Real.log y₂ + 10000 / α) (80000 * C₁ / α ^ 3)) with hT
  refine ⟨Real.exp T, fun x hx => ?_⟩
  have hlx : T ≤ Real.log x := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hlx1 : 1 ≤ Real.log x := (le_max_left _ _).trans hlx
  have hlx2 : 4 * Real.log y₂ + 10000 / α ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlx
  have hlx3 : 80000 * C₁ / α ^ 3 ≤ Real.log x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlx
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp T
    have : 0 ≤ T := le_trans (by norm_num) (le_max_left _ _)
    linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨G, hGsub, hGgood, hGmass⟩ := exists_good_set hα hα6 hy₂1 hy₂2 hx1 hlx2
  set N := ⌊x⌋₊ with hN
  -- pointwise bound
  have hpt : ∀ n ∈ Ioc 0 N, a n * |R (x / n)| ≤
      a n * (α * x / n + 6 * y₂) - if n ∈ G then a n * (α / 4 * (x / n)) else 0 := by
    intro n hn
    have hn := mem_Ioc.1 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.2 hn.2).trans (Nat.floor_le hx0.le)
    have hxn1 : 1 ≤ x / n := by rw [le_div_iff₀ hn0]; linarith
    have hxn0 : 0 ≤ x / n := by linarith
    have ha0 := a_nonneg n
    have e : α * x / n = α * (x / n) := by ring
    split_ifs with hG
    · have := (hGgood n hG).2
      have : |R (x / n)| ≤ α * x / n + 6 * y₂ - α / 4 * (x / n) := by
        rw [e]; nlinarith
      nlinarith
    · rw [sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ ha0
      by_cases hy : y₂ ≤ x / n
      · have := hR _ (hy₂0.trans hy)
        rw [e]; nlinarith
      · push Not at hy
        have := abs_R_le hxn1
        rw [e]; nlinarith
  have hsum : ∑ n ∈ Ioc 0 N, a n * |R (x / n)| ≤
      α * x * ∑ n ∈ Ioc 0 N, a n / n + 6 * y₂ * A N - α * x / 4 * ∑ n ∈ G, a n / n := by
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.2 hGsub, A]
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    · congr 1
      · refine sum_congr rfl fun n _ => by ring
      · refine sum_congr rfl fun n _ => by ring
    · refine sum_congr rfl fun n _ => by ring
  have hsel := abs_R_mul_log_sq_le hx1
  have hS := sum_a_div_le hx1
  have hA := A_le hx1
  rw [← hN] at hS hA hsel
  have hlx0 : 0 < Real.log x := by linarith
  -- assemble
  have hbr : 130 * α * Real.log x + 300 * α + 12 * y₂ * Real.log x + 744 * y₂ +
      294 * Real.log x + 1029 ≤ C₁ * Real.log x := by
    rw [hC₁]; nlinarith
  have hC₁le : C₁ * Real.log x ≤ α ^ 3 / 80000 * Real.log x ^ 2 := by
    have h1 : 80000 * C₁ ≤ α ^ 3 * Real.log x := by
      rw [div_le_iff₀ (by positivity)] at hlx3
      linarith
    nlinarith
  have hmain : |R x| * Real.log x ^ 2 ≤ (α - α ^ 3 / 80000) * x * Real.log x ^ 2 := by
    have hGm := mul_le_mul_of_nonneg_left hGmass (show 0 ≤ α * x / 4 by positivity)
    have hS' := mul_le_mul_of_nonneg_left hS (show 0 ≤ α * x by positivity)
    have hA' := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6 * y₂ by positivity)
    have hbr' := mul_le_mul_of_nonneg_left (hbr.trans hC₁le) hx0.le
    nlinarith
  have hl2 : 0 < Real.log x ^ 2 := by positivity
  exact le_of_mul_le_mul_right (by linarith) hl2

/-- **`R(x) = o(x)`**: for every `ε > 0`, eventually `|ψ(x) - x| ≤ ε x`. Let `L` be the infimum
of the admissible `α ∈ (0, 6]`; if `L > 0`, improving an admissible `α < L + L³/80000` gives an
admissible `α - α³/80000 < L`. -/
theorem eventually_abs_R_le {ε : ℝ} (hε : 0 < ε) : ∃ y₁, ∀ x, y₁ ≤ x → |R x| ≤ ε * x := by
  set S : Set ℝ := {α | 0 < α ∧ α ≤ 6 ∧ ∃ y₀, 1 ≤ y₀ ∧ ∀ y, y₀ ≤ y → |R y| ≤ α * y} with hS
  have h6 : (6 : ℝ) ∈ S := ⟨by norm_num, le_rfl, 1, le_rfl, fun y hy => abs_R_le hy⟩
  have hne : S.Nonempty := ⟨6, h6⟩
  have hbdd : BddBelow S := ⟨0, fun α hα => hα.1.le⟩
  set L := sInf S with hLdef
  have hL0 : 0 ≤ L := le_csInf hne fun α hα => hα.1.le
  -- `L = 0`
  have hL : L = 0 := by
    by_contra hne0
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne0)
    have hL3 : 0 < L ^ 3 / 80000 := by positivity
    obtain ⟨α, hαS, hαlt⟩ := exists_lt_of_csInf_lt hne
      (show sInf S < L + L ^ 3 / 80000 by rw [← hLdef]; linarith)
    obtain ⟨hα0, hα6, y₀, hy₀, hR⟩ := hαS
    obtain ⟨y₁, hy₁⟩ := improve hα0 hα6 hy₀ hR
    have hLα : L ≤ α := csInf_le hbdd ⟨hα0, hα6, y₀, hy₀, hR⟩
    have hα3 : α ^ 3 / 80000 < α := by
      have : α ^ 2 ≤ 36 := by nlinarith
      nlinarith
    have hnew : α - α ^ 3 / 80000 ∈ S := by
      have h3 : 0 ≤ α ^ 3 / 80000 := by positivity
      refine ⟨by linarith, by linarith, max 1 y₁, le_max_left _ _, fun y hy => ?_⟩
      exact hy₁ y ((le_max_right _ _).trans hy)
    have := csInf_le hbdd hnew
    rw [← hLdef] at this
    have : L ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ hL0 hLα 3
    linarith
  obtain ⟨α, hαS, hαlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < ε by rw [← hLdef, hL]; exact hε)
  obtain ⟨hα0, -, y₀, hy₀, hR⟩ := hαS
  refine ⟨y₀, fun x hx => (hR x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hαlt.le (by linarith)

/-- **The prime number theorem** (Chebyshev's `ψ` form): `ψ(x)/x → 1`. -/
theorem tendsto_psi_div : Filter.Tendsto (fun x => ψ x / x) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y₁, hy₁⟩ := eventually_abs_R_le (half_pos hε)
  refine ⟨max 1 y₁, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have h := hy₁ x ((le_max_right _ _).trans hx)
  rw [Real.dist_eq]
  have e : ψ x / x - 1 = R x / x := by rw [R]; field_simp
  rw [e, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
  have : ε / 2 * x < ε * x := by nlinarith
  linarith

end ElementaryPNT
