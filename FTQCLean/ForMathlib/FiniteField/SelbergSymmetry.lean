/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.VonMangoldtMertens
import FTQCLean.ForMathlib.FiniteField.MertensFirst

/-!
# Selberg's symmetry formula

`∑_{n ≤ N} Λ(n) log n + ∑_{mn ≤ N} Λ(m) Λ(n) = 2 N log N + O(N)`

(Selberg, 1949), the key input to the elementary proofs of the prime number theorem by Selberg
and Erdős; equivalently `ψ(N) log N + ∑_{n ≤ N} Λ(n) ψ(N/n) = 2 N log N + O(N)`. The error
constants here are explicit (`124 N` and `130 N`).

## Proof

* **Selberg's identity** `μ * log² = Λ log + Λ * Λ` (`moebius_mul_log_sq`): `log` is a derivation
  for Dirichlet convolution on `ζ * Λ = log`, giving `log² = log * Λ + ζ * (Λ log)`.
* Hence `∑_{n ≤ N} (Λ log + Λ * Λ)(n) = ∑_{d ≤ N} μ(d) Q(N/d)` with `Q(y) = ∑_{m ≤ y} log² m`,
  and `Q(y) = φ(y) + O(1 + log² y)` for `φ(t) = t log² t - 2t log t + 2t` (mean value theorem).
* `∑ μ(d) φ(N/d) = N (A₂ - 2A₁ + 2A₀)`, where `A_k = ∑_{d ≤ N} μ(d)/d · log^k(N/d)`:
  * `|A₀| ≤ 1` (`ElementaryEstimates.abs_sum_moebius_div_le`);
  * `A₁ = O(1)`, from `∑_{d ≤ N} μ(d)/d · H(N/d) = 1` and `H(y) = log y + γ + O(1/y)`;
  * `A₂ = 2 log N + O(1)`, from `∑_{d ≤ N} μ(d)/d · S(N/d) = ∑_{n ≤ N} Λ(n)/n = log N + O(1)` and
    `S(y) = ∑_{m ≤ y} log m / m = (log y)²/2 + c + O((1 + log y)/y)`.
* The constants `γ` and `c` come from `exists_const`: if `|b(M+1) - b(M)| ≤ g(M) - g(M+1)` then
  `b` converges with `|b(M) - lim b| ≤ g(M)`; the limit is the infimum of `b + g`.
* The error `∑_{d ≤ N} (1 + log²(N/d)) = O(N)` uses `log² u ≤ 16 √u` and `∑_{d ≤ N} d^{-1/2} ≤ 2√N`.

## Main results

* `SelbergSymmetry.sum_conv`: summing a Dirichlet convolution.
* `SelbergSymmetry.moebius_mul_log_sq`: Selberg's identity.
* `SelbergSymmetry.abs_sum_moebius_log_le`, `SelbergSymmetry.abs_sum_moebius_log_sq_sub_le`.
* `SelbergSymmetry.selberg_symmetry`, `SelbergSymmetry.selberg_symmetry_psi`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Chebyshev

namespace SelbergSymmetry

/-- Summing a Dirichlet convolution: `∑_{n ≤ N} ∑_{dm = n} f(d) g(m) = ∑_{d ≤ N} f(d) G(N/d)`. -/
lemma sum_conv (f g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 =
      ∑ d ∈ Ioc 0 N, f d * ∑ m ∈ Ioc 0 (N / d), g m := by
  simp_rw [Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
  rw [sum_comm' (t' := Ioc 0 N) (s' := fun d => {n ∈ Ioc 0 N | d ∣ n})]
  · refine sum_congr rfl fun d hd => ?_
    rw [mem_Ioc] at hd
    rw [mul_sum]
    have himg : {n ∈ Ioc 0 N | d ∣ n} = (Ioc 0 (N / d)).image (fun m => d * m) := by
      ext n
      simp only [mem_filter, mem_Ioc, mem_image]
      constructor
      · rintro ⟨⟨hn0, hnN⟩, m, rfl⟩
        refine ⟨m, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hn0), ?_⟩, rfl⟩
        · rw [Nat.le_div_iff_mul_le hd.1, mul_comm]; exact hnN
      · rintro ⟨m, ⟨hm0, hmN⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd.1 hm0, ?_⟩, dvd_mul_right d m⟩
        rw [Nat.le_div_iff_mul_le hd.1, mul_comm] at hmN; exact hmN
    rw [himg, sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd.1 h]
    refine sum_congr rfl fun m _ => ?_
    rw [Nat.mul_div_cancel_left m hd.1]
  · intro n d
    simp only [mem_Ioc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hdn, -⟩
      exact ⟨⟨⟨hn0, hnN⟩, hdn⟩, Nat.pos_of_dvd_of_pos hdn hn0, (Nat.le_of_dvd hn0 hdn).trans hnN⟩
    · rintro ⟨⟨⟨hn0, hnN⟩, hdn⟩, -⟩
      exact ⟨⟨hn0, hnN⟩, hdn, hn0.ne'⟩

/-- `log² = log * Λ + ζ * (Λ log)`. -/
lemma log_sq_eq : log.pmul log = log * Λ + (ζ : ArithmeticFunction ℝ) * pmul Λ log := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.add_apply, pmul_apply, coe_zeta_mul_apply, mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => log a * Λ b), ← sum_add_distrib]
  have e : ∀ d ∈ n.divisors, log (n / d) * Λ d + pmul Λ log d = Λ d * Real.log n := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdn hn).ne'
    rw [pmul_apply, log_apply, log_apply, Nat.cast_div hdn hd0,
      Real.log_div (by exact_mod_cast hn.ne') hd0]
    ring
  rw [sum_congr rfl e, ← sum_mul, vonMangoldt_sum, log_apply]

/-- **Selberg's identity**: `μ * log² = Λ log + Λ * Λ`. -/
theorem moebius_mul_log_sq :
    (μ : ArithmeticFunction ℝ) * log.pmul log = pmul Λ log + Λ * Λ := by
  rw [log_sq_eq, mul_add, ← mul_assoc, moebius_mul_log_eq_vonMangoldt, ← mul_assoc,
    coe_moebius_mul_coe_zeta, one_mul, add_comm]

/-- If `|b(M+1) - b(M)| ≤ g(M) - g(M+1)` with `g ≥ 0`, then `b` converges to some `c` with
`|b(M) - c| ≤ g(M)`. -/
lemma exists_const (b g : ℕ → ℝ) (hg : ∀ M, 1 ≤ M → 0 ≤ g M)
    (hb : ∀ M, 1 ≤ M → |b (M + 1) - b M| ≤ g M - g (M + 1)) :
    ∃ c, ∀ M, 1 ≤ M → |b M - c| ≤ g M := by
  set u : ℕ → ℝ := fun k => b (k + 1) + g (k + 1)
  set l : ℕ → ℝ := fun k => b (k + 1) - g (k + 1)
  have hu : Antitone u := antitone_nat_of_succ_le fun k => by
    have := (abs_le.mp (hb (k + 1) (by omega))).2
    simp only [u]; linarith
  have hl : Monotone l := monotone_nat_of_le_succ fun k => by
    have := (abs_le.mp (hb (k + 1) (by omega))).1
    simp only [l]; linarith
  have hlu : ∀ k, l k ≤ u k := fun k => by
    have := hg (k + 1) (by omega); simp only [l, u]; linarith
  have hbdd : BddBelow (Set.range u) := ⟨l 0, by
    rintro _ ⟨k, rfl⟩; exact (hl (Nat.zero_le k)).trans (hlu k)⟩
  refine ⟨⨅ k, u k, fun M hM => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h1 : ⨅ k, u k ≤ u k := ciInf_le hbdd k
  have h2 : l k ≤ ⨅ k, u k := le_ciInf fun j => by
    rcases le_total k j with h | h
    · exact (hl h).trans (hlu j)
    · exact (hlu k).trans (hu h)
  rw [abs_le]; simp only [u, l] at h1 h2; constructor <;> linarith

/-- `1/(M+1) ≤ log(M+1) - log M ≤ 1/M`. -/
lemma log_succ_bounds {M : ℕ} (hM : 1 ≤ M) :
    1 / ((M : ℝ) + 1) ≤ Real.log ((M : ℝ) + 1) - Real.log M ∧
      Real.log ((M : ℝ) + 1) - Real.log M ≤ 1 / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← Real.log_div (by positivity) hM0.ne']
  have hq : (0 : ℝ) < ((M : ℝ) + 1) / M := by positivity
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hq
    rw [inv_div] at this
    calc 1 / ((M : ℝ) + 1) = 1 - M / ((M : ℝ) + 1) := by field_simp; ring
      _ ≤ _ := this
  · have := Real.log_le_sub_one_of_pos hq
    calc _ ≤ ((M : ℝ) + 1) / M - 1 := this
      _ = 1 / M := by field_simp; ring

/-- The harmonic sum `H(M) = ∑_{m ≤ M} 1/m`. -/
noncomputable def H (M : ℕ) : ℝ := ∑ m ∈ Ioc 0 M, (1 : ℝ) / m

/-- `S(M) = ∑_{m ≤ M} log m / m`. -/
noncomputable def S (M : ℕ) : ℝ := ∑ m ∈ Ioc 0 M, Real.log m / m

/-- `Q(M) = ∑_{m ≤ M} log² m`. -/
noncomputable def Q (M : ℕ) : ℝ := ∑ m ∈ Ioc 0 M, Real.log m ^ 2

lemma H_succ (M : ℕ) : H (M + 1) = H M + 1 / ((M : ℝ) + 1) := by
  rw [H, H, sum_Ioc_succ_top (Nat.zero_le M)]; push_cast; ring

lemma S_succ (M : ℕ) : S (M + 1) = S M + Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) := by
  rw [S, S, sum_Ioc_succ_top (Nat.zero_le M)]; push_cast; ring

lemma Q_succ (M : ℕ) : Q (M + 1) = Q M + Real.log ((M : ℝ) + 1) ^ 2 := by
  rw [Q, Q, sum_Ioc_succ_top (Nat.zero_le M)]; push_cast; ring

/-- Euler's constant, in the form `|H(M) - log M - γ| ≤ 1/M`, `0 ≤ γ ≤ 2`. -/
lemma exists_gamma : ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 2 ∧
    ∀ M, 1 ≤ M → |H M - Real.log M - γ| ≤ 1 / M := by
  obtain ⟨γ, hγ⟩ := exists_const (fun M => H M - Real.log M) (fun M => 1 / (M : ℝ))
    (fun M _ => by positivity) (fun M hM => by
      have hb := log_succ_bounds hM
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
      rw [H_succ]; push_cast
      have e : 1 / (M : ℝ) - 1 / ((M : ℝ) + 1) = 1 / M - 1 / (M + 1) := rfl
      rw [abs_le]; constructor <;> linarith)
  have h1 := hγ 1 le_rfl
  simp only [H, Nat.cast_one, Real.log_one, sub_zero, div_one] at h1
  have e1 : ∑ m ∈ Ioc (0 : ℕ) 1, (1 : ℝ) / (m : ℝ) = 1 := by simp
  rw [e1, abs_le] at h1
  exact ⟨γ, by linarith, by linarith, hγ⟩

lemma S_step (x L0 δ : ℝ) (hx : 1 ≤ x) (hL0 : 0 ≤ L0) (hδ1 : x * δ ≤ 1)
    (hδ2 : 1 ≤ (x + 1) * δ) :
    |(L0 + δ) / (x + 1) - ((L0 + δ) ^ 2 / 2 - L0 ^ 2 / 2)| ≤
      (3 + L0) / x - (3 + (L0 + δ)) / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 ≤ δ := by nlinarith
  have hxx : 0 < x * (x + 1) := by positivity
  have hr : (3 + L0) / x - (3 + (L0 + δ)) / (x + 1) = (3 + L0 - x * δ) / (x * (x + 1)) := by
    field_simp; ring
  have he : (L0 + δ) / (x + 1) - ((L0 + δ) ^ 2 / 2 - L0 ^ 2 / 2) =
      (x * L0 * (1 - (x + 1) * δ) + x * δ - x * (x + 1) * δ ^ 2 / 2) / (x * (x + 1)) := by
    field_simp; ring
  rw [hr, he, abs_div, abs_of_pos hxx, div_le_div_iff_of_pos_right hxx]
  -- bounds on the pieces
  have h1a : -1 ≤ x * (1 - (x + 1) * δ) := by nlinarith
  have h1 : -L0 ≤ x * L0 * (1 - (x + 1) * δ) := by
    have := mul_le_mul_of_nonneg_left h1a hL0
    nlinarith
  have h2 : x * L0 * (1 - (x + 1) * δ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h3 : 0 ≤ x * (x + 1) * δ ^ 2 / 2 := by positivity
  have h4 : x * (x + 1) * δ ^ 2 / 2 ≤ 1 := by
    have : x * (x + 1) * δ ^ 2 = (x * δ) * ((x + 1) * δ) := by ring
    have h5 : (x + 1) * δ ≤ 2 := by nlinarith
    have h6 : 0 ≤ x * δ := by positivity
    nlinarith
  have h7 : 0 ≤ x * δ := by positivity
  rw [abs_le]; constructor <;> nlinarith

/-- The constant in `∑_{m ≤ M} log m / m = (log M)²/2 + c + O(log M / M)`. -/
lemma exists_S_const : ∃ c : ℝ, |c| ≤ 3 ∧
    ∀ M, 1 ≤ M → |S M - Real.log M ^ 2 / 2 - c| ≤ (3 + Real.log M) / M := by
  obtain ⟨c, hc⟩ := exists_const (fun M => S M - Real.log M ^ 2 / 2)
    (fun M => (3 + Real.log M) / (M : ℝ))
    (fun M hM => by
      have : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
      positivity)
    (fun M hM => by
      have hb := log_succ_bounds hM
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hM0 : (0 : ℝ) < M := by linarith
      rw [S_succ]; push_cast
      set δ := Real.log ((M : ℝ) + 1) - Real.log M
      have hL : Real.log ((M : ℝ) + 1) = Real.log M + δ := by ring
      have hδ1 : (M : ℝ) * δ ≤ 1 := by
        have := hb.2; rw [le_div_iff₀ hM0] at this; linarith
      have hδ2 : 1 ≤ ((M : ℝ) + 1) * δ := by
        have := hb.1; rw [div_le_iff₀ (by positivity)] at this; linarith
      have key := S_step M (Real.log M) δ hM1 (Real.log_nonneg hM1) hδ1 hδ2
      rw [hL]
      have e : S M + (Real.log M + δ) / ((M : ℝ) + 1) - (Real.log M + δ) ^ 2 / 2 -
          (S M - Real.log M ^ 2 / 2) =
          (Real.log M + δ) / ((M : ℝ) + 1) - ((Real.log M + δ) ^ 2 / 2 - Real.log M ^ 2 / 2) := by
        ring
      rw [e]; exact key)
  have h1 := hc 1 le_rfl
  simp only [S, Nat.cast_one, Real.log_one, div_one] at h1
  have e1 : ∑ m ∈ Ioc (0 : ℕ) 1, Real.log (m : ℝ) / (m : ℝ) = 0 := by simp
  rw [e1] at h1
  norm_num at h1
  exact ⟨c, by rw [abs_le] at h1 ⊢; constructor <;> linarith, hc⟩

/-- `φ(t) = t log² t - 2 t log t + 2 t`, an antiderivative of `log²`. -/
noncomputable def φ (t : ℝ) : ℝ := t * Real.log t ^ 2 - 2 * t * Real.log t + 2 * t

lemma hasDerivAt_φ {t : ℝ} (ht : 0 < t) : HasDerivAt φ (Real.log t ^ 2) t := by
  have h1 := Real.hasDerivAt_log ht.ne'
  have h := (((hasDerivAt_id' t).mul (h1.pow 2)).sub
    (((hasDerivAt_id' t).const_mul 2).mul h1)).add ((hasDerivAt_id' t).const_mul 2)
  have e : φ = fun x => x * Real.log x ^ 2 - 2 * x * Real.log x + 2 * x := rfl
  rw [e]
  convert h using 1
  simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one, Pi.pow_apply]
  field_simp
  ring

lemma φ_sub_bounds {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - a) * Real.log a ^ 2 ≤ φ b - φ a ∧ φ b - φ a ≤ (b - a) * Real.log b ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ (fun t => Real.log t ^ 2) hlt
    (fun x hx => (hasDerivAt_φ (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_φ (by linarith [hx.1]))
  have hba : 0 < b - a := by linarith
  have e : φ b - φ a = (b - a) * Real.log c ^ 2 := by
    rw [hcd]; field_simp
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have hac : Real.log a ≤ Real.log c := Real.log_le_log (by linarith) hc.1.le
  have hcb : Real.log c ≤ Real.log b := Real.log_le_log (by linarith [hc.1]) hc.2.le
  rw [e]
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hla hac 2) hba.le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hla.trans hac) hcb 2) hba.le

/-- `-2 ≤ Q(M) - φ(M) ≤ -2 + log² M`. -/
lemma Q_bounds {M : ℕ} (hM : 1 ≤ M) :
    -2 ≤ Q M - φ M ∧ Q M - φ M ≤ -2 + Real.log M ^ 2 := by
  induction M, hM using Nat.le_induction with
  | base => simp [Q, φ]
  | succ M hM ih =>
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hb := φ_sub_bounds hM1 (by linarith : (M : ℝ) ≤ M + 1)
    rw [Q_succ]; push_cast
    simp only [add_sub_cancel_left, one_mul] at hb
    constructor <;> linarith [hb.1, hb.2, ih.1, ih.2]

lemma log_sub_le_of_le {M : ℕ} {y : ℝ} (hM : 1 ≤ M) (hMy : (M : ℝ) ≤ y) (hyM : y < M + 1) :
    0 ≤ Real.log y - Real.log M ∧ Real.log y - Real.log M ≤ 1 / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hy0 : 0 < y := by linarith
  constructor
  · linarith [Real.log_le_log hM0 hMy]
  · rw [← Real.log_div hy0.ne' hM0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hM0)
    have h2 : y / M - 1 ≤ 1 / M := by
      rw [div_sub_one hM0.ne', div_le_div_iff_of_pos_right hM0]; linarith
    linarith

lemma inv_le_two_div {M : ℕ} {y : ℝ} (hM : 1 ≤ M) (hyM : y < M + 1) (hy : 0 < y) :
    1 / (M : ℝ) ≤ 2 / y := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [div_le_div_iff₀ (by linarith) hy]; linarith

lemma H_real {γ : ℝ} (hγ : ∀ M, 1 ≤ M → |H M - Real.log M - γ| ≤ 1 / M) {M : ℕ} {y : ℝ}
    (hM : 1 ≤ M) (hMy : (M : ℝ) ≤ y) (hyM : y < M + 1) :
    |H M - Real.log y - γ| ≤ 4 / y := by
  have h1 := hγ M hM
  have h2 := log_sub_le_of_le hM hMy hyM
  have hy : 0 < y := by have : (1 : ℝ) ≤ M := by exact_mod_cast hM
                        linarith
  have h3 := inv_le_two_div hM hyM hy
  have e4 : 4 / y = 2 * (2 / y) := by ring
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma S_real {c : ℝ} (hc : ∀ M, 1 ≤ M → |S M - Real.log M ^ 2 / 2 - c| ≤ (3 + Real.log M) / M)
    {M : ℕ} {y : ℝ} (hM : 1 ≤ M) (hMy : (M : ℝ) ≤ y) (hyM : y < M + 1) :
    |S M - Real.log y ^ 2 / 2 - c| ≤ (6 + 6 * Real.log y) / y := by
  have h1 := hc M hM
  have h2 := log_sub_le_of_le hM hMy hyM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hy : 0 < y := by linarith
  have h3 := inv_le_two_div hM hyM hy
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hly : Real.log M ≤ Real.log y := by linarith [h2.1]
  -- `|log² y - log² M| ≤ 2 log y / M`
  have h4 : Real.log y ^ 2 - Real.log M ^ 2 ≤ 2 * Real.log y * (1 / M) := by
    have : Real.log y ^ 2 - Real.log M ^ 2 =
        (Real.log y - Real.log M) * (Real.log y + Real.log M) := by ring
    rw [this]
    have := mul_le_mul h2.2 (by linarith : Real.log y + Real.log M ≤ 2 * Real.log y)
      (by linarith) (by positivity)
    linarith
  have h5 : 0 ≤ Real.log y ^ 2 - Real.log M ^ 2 := by nlinarith
  have h6 : (3 + Real.log M) / M ≤ (3 + Real.log y) * (1 / M) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h7 : (1 / (M : ℝ)) * (3 + 3 * Real.log y) ≤ (2 / y) * (3 + 3 * Real.log y) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  have e : (6 + 6 * Real.log y) / y = (2 / y) * (3 + 3 * Real.log y) := by ring
  rw [e]
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith

lemma Q_real {M : ℕ} {y : ℝ} (hM : 1 ≤ M) (hMy : (M : ℝ) ≤ y) (hyM : y < M + 1) :
    |Q M - φ y| ≤ 2 + 2 * Real.log y ^ 2 := by
  have h1 := Q_bounds hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 := φ_sub_bounds hM1 hMy
  have h3 := log_sub_le_of_le hM hMy hyM
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hM2 : Real.log M ^ 2 ≤ Real.log y ^ 2 := pow_le_pow_left₀ hlM (by linarith [h3.1]) 2
  have h4 : (y - M) * Real.log y ^ 2 ≤ Real.log y ^ 2 := by
    have : y - M ≤ 1 := by linarith
    nlinarith [sq_nonneg (Real.log y)]
  have h5 : 0 ≤ (y - M) * Real.log M ^ 2 := by
    have : 0 ≤ y - M := by linarith
    positivity
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `∑_{d ≤ N} μ(d)/d · H(N/d) = 1`. -/
lemma sum_moebius_H (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * H (N / d) = 1 := by
  simp only [H]
  rw [← sum_conv (fun d => (μ d : ℝ) / d) (fun m => (1 : ℝ) / m)]
  have e : ∀ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) / x.1 * (1 / x.2) =
      if n = 1 then 1 else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
    have e2 : ∀ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) / x.1 * (1 / x.2) = (μ x.1 : ℝ) / n := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have h1 : (x.1 : ℝ) ≠ 0 := by
        have := hx.1 ▸ hn0; exact_mod_cast left_ne_zero_of_mul this
      have h2 : (x.2 : ℝ) ≠ 0 := by
        have := hx.1 ▸ hn0; exact_mod_cast right_ne_zero_of_mul this
      rw [← hx.1]; push_cast; field_simp
    rw [sum_congr rfl e2, ← sum_div, Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℝ))]
    have := ElementaryEstimates.sum_divisors_moebius n
    have hc : ∑ d ∈ n.divisors, (μ d : ℝ) = ((∑ d ∈ n.divisors, (μ d : ℤ) : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hc, this]
    split_ifs with h
    · subst h; simp
    · simp
  rw [sum_congr rfl e, sum_ite_eq' (Ioc 0 N) 1 (fun _ => (1 : ℝ))]
  simp [hN]

/-- `∑_{d ≤ N} μ(d)/d · S(N/d) = ∑_{n ≤ N} Λ(n)/n`. -/
lemma sum_moebius_S (N : ℕ) :
    ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * S (N / d) = ∑ n ∈ Ioc 0 N, Λ n / n := by
  simp only [S]
  rw [← sum_conv (fun d => (μ d : ℝ) / d) (fun m => Real.log m / m)]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
  have e2 : ∀ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) / x.1 * (Real.log x.2 / x.2) =
      (μ x.1 : ℝ) * Real.log x.2 / n := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have h1 : (x.1 : ℝ) ≠ 0 := by
      have := hx.1 ▸ hn0; exact_mod_cast left_ne_zero_of_mul this
    have h2 : (x.2 : ℝ) ≠ 0 := by
      have := hx.1 ▸ hn0; exact_mod_cast right_ne_zero_of_mul this
    rw [← hx.1]; push_cast; field_simp
  rw [sum_congr rfl e2, ← sum_div, ← moebius_mul_log_eq_vonMangoldt, mul_apply]
  simp [intCoe_apply, log_apply]

/-- `∑_{d ≤ N} μ(d) Q(N/d) = ∑_{n ≤ N} (Λ(n) log n + (Λ * Λ)(n))`. -/
lemma sum_moebius_Q (N : ℕ) :
    ∑ d ∈ Ioc 0 N, (μ d : ℝ) * Q (N / d) = ∑ n ∈ Ioc 0 N, (Λ n * Real.log n + (Λ * Λ) n) := by
  simp only [Q]
  rw [← sum_conv (fun d => (μ d : ℝ)) (fun m => Real.log m ^ 2)]
  refine sum_congr rfl fun n _ => ?_
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) moebius_mul_log_sq
  simp only [mul_apply, pmul_apply, ArithmeticFunction.add_apply, intCoe_apply,
    log_apply] at h
  rw [mul_apply]; simp only [sq]; exact h

lemma div_facts {N d : ℕ} (hd : d ∈ Ioc 0 N) :
    1 ≤ N / d ∧ ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d ∧ (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 ∧
      (0 : ℝ) < d := by
  rw [mem_Ioc] at hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  refine ⟨Nat.div_pos hd.2 hd.1, Nat.cast_div_le, ?_, hd0⟩
  have hb : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast Nat.lt_div_mul_add hd.1
  rw [div_lt_iff₀ hd0]; linarith

lemma one_le_div {N d : ℕ} (hd : d ∈ Ioc 0 N) : (1 : ℝ) ≤ (N : ℝ) / d := by
  obtain ⟨h1, h2, -, -⟩ := div_facts hd
  have : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- `∑_{d ≤ N} log(N/d) ≤ N`. -/
lemma sum_log_div_le (N : ℕ) : ∑ d ∈ Ioc 0 N, Real.log ((N : ℝ) / d) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have e : ∑ d ∈ Ioc 0 N, Real.log ((N : ℝ) / d) =
      N * Real.log N - ∑ d ∈ Ioc 0 N, Real.log (d : ℝ) := by
    have : ∑ d ∈ Ioc 0 N, Real.log ((N : ℝ) / d) =
        ∑ d ∈ Ioc 0 N, (Real.log N - Real.log (d : ℝ)) := by
      refine sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
      rw [Real.log_div (by exact_mod_cast hN.ne') hd0]
    rw [this, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
    simp
  rw [e, Real.sum_log_eq_log_factorial]
  have := Mertens.le_log_factorial N
  linarith

/-- `∑_{d ≤ N} μ(d)/d · log(N/d)` is bounded. -/
theorem abs_sum_moebius_log_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d)| ≤ 7 := by
  obtain ⟨γ, hγ0, hγ2, hγ⟩ := exists_gamma
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set e : ℕ → ℝ := fun d => H (N / d) - Real.log ((N : ℝ) / d) - γ
  have hsplit : ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) =
      ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * H (N / d) - γ * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d -
        ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * e d := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [e]; ring
  have herr : |∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * e d| ≤ 4 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Ioc 0 N, |(μ d : ℝ) / d * e d| ≤ ∑ d ∈ Ioc 0 N, (4 / N : ℝ) := by
          refine sum_le_sum fun d hd => ?_
          obtain ⟨h1, h2, h3, hd0⟩ := div_facts hd
          have he := H_real hγ h1 h2 h3
          rw [abs_mul, abs_div, abs_of_pos hd0]
          have hy : (0 : ℝ) < (N : ℝ) / d := by positivity
          calc |(μ d : ℝ)| / d * |e d| ≤ 1 / d * (4 / ((N : ℝ) / d)) :=
                mul_le_mul (div_le_div_of_nonneg_right (ElementaryEstimates.abs_moebius_le d)
                  hd0.le) he (abs_nonneg _) (by positivity)
            _ = 4 / N := by field_simp
      _ = 4 := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; field_simp; simp
  have hm := ElementaryEstimates.abs_sum_moebius_div_le N
  have hγm : |γ * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hγ0]
    nlinarith [abs_nonneg (∑ d ∈ Ioc 0 N, (μ d : ℝ) / d)]
  rw [hsplit, sum_moebius_H N hN]
  rw [abs_le] at herr hγm ⊢
  constructor <;> linarith [herr.1, herr.2, hγm.1, hγm.2]

/-- `∑_{d ≤ N} μ(d)/d · log²(N/d) = 2 log N + O(1)`. -/
theorem abs_sum_moebius_log_sq_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) ^ 2 - 2 * Real.log N| ≤ 42 := by
  obtain ⟨c, hc3, hc⟩ := exists_S_const
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set e : ℕ → ℝ := fun d => S (N / d) - Real.log ((N : ℝ) / d) ^ 2 / 2 - c
  have hsplit : ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) ^ 2 =
      2 * (∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * S (N / d) - c * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d -
        ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * e d) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    simp only [e]; ring
  have herr : |∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * e d| ≤ 12 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Ioc 0 N, |(μ d : ℝ) / d * e d|
        ≤ ∑ d ∈ Ioc 0 N, (6 / N + 6 / N * Real.log ((N : ℝ) / d)) := by
          refine sum_le_sum fun d hd => ?_
          obtain ⟨h1, h2, h3, hd0⟩ := div_facts hd
          have he := S_real hc h1 h2 h3
          rw [abs_mul, abs_div, abs_of_pos hd0]
          have hy : (0 : ℝ) < (N : ℝ) / d := by positivity
          have hl : 0 ≤ Real.log ((N : ℝ) / d) := Real.log_nonneg (one_le_div hd)
          calc |(μ d : ℝ)| / d * |e d| ≤ 1 / d * ((6 + 6 * Real.log ((N : ℝ) / d)) /
                ((N : ℝ) / d)) :=
                mul_le_mul (div_le_div_of_nonneg_right (ElementaryEstimates.abs_moebius_le d)
                  hd0.le) he (abs_nonneg _) (by positivity)
            _ = 6 / N + 6 / N * Real.log ((N : ℝ) / d) := by field_simp
      _ = 6 + 6 / N * ∑ d ∈ Ioc 0 N, Real.log ((N : ℝ) / d) := by
          rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_sum]
          field_simp; simp
      _ ≤ 6 + 6 / N * N := by
          have := sum_log_div_le N
          have : (0 : ℝ) ≤ 6 / N := by positivity
          nlinarith
      _ = 12 := by field_simp; norm_num
  have hm := ElementaryEstimates.abs_sum_moebius_div_le N
  have hcm : |c * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d| ≤ 3 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (∑ d ∈ Ioc 0 N, (μ d : ℝ) / d), abs_nonneg c]
  have hΛ := VonMangoldtMertens.abs_sum_vonMangoldt_div_sub_log_le N hN
  rw [hsplit, sum_moebius_S N]
  rw [abs_le] at herr hcm hΛ ⊢
  constructor <;> linarith [herr.1, herr.2, hcm.1, hcm.2, hΛ.1, hΛ.2]

lemma log_sq_le_sqrt {u : ℝ} (hu : 1 ≤ u) : Real.log u ^ 2 ≤ 16 * Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have h1 := VonMangoldtMertens.log_le_two_sqrt hs
  rw [Real.log_sqrt (by linarith)] at h1
  have h0 : 0 ≤ Real.log u := Real.log_nonneg hu
  have h2 : Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by linarith
  have h3 := pow_le_pow_left₀ h0 h2 2
  rw [mul_pow, Real.sq_sqrt hs.le] at h3
  linarith

lemma sum_inv_sqrt_le (N : ℕ) : ∑ d ∈ Ioc 0 N, 1 / Real.sqrt d ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N)]
    push_cast
    set a := Real.sqrt N
    set b := Real.sqrt ((N : ℝ) + 1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hsq : b ^ 2 = a ^ 2 + 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have key : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hb]
      have h1 : 2 * a * (b - a) ≤ (a + b) * (b - a) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    linarith

lemma sum_log_sq_div_le (N : ℕ) : ∑ d ∈ Ioc 0 N, Real.log ((N : ℝ) / d) ^ 2 ≤ 32 * N := by
  calc ∑ d ∈ Ioc 0 N, Real.log ((N : ℝ) / d) ^ 2
      ≤ ∑ d ∈ Ioc 0 N, 16 * (Real.sqrt N * (1 / Real.sqrt d)) := by
        refine sum_le_sum fun d hd => ?_
        have h := log_sq_le_sqrt (one_le_div hd)
        rwa [Real.sqrt_div' _ (Nat.cast_nonneg d), div_eq_mul_one_div (Real.sqrt (N : ℝ))] at h
    _ = 16 * Real.sqrt N * ∑ d ∈ Ioc 0 N, 1 / Real.sqrt d := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    _ ≤ 16 * Real.sqrt N * (2 * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) (by positivity)
    _ = 32 * N := by
        rw [show 16 * Real.sqrt N * (2 * Real.sqrt N) = 32 * Real.sqrt N ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg N)]

/-- **Selberg's symmetry formula**:
`∑_{n ≤ N} Λ(n) log n + ∑_{mn ≤ N} Λ(m) Λ(n) = 2 N log N + O(N)`, explicitly with error
`≤ 124 N`. -/
theorem selberg_symmetry (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, (Λ n * Real.log n + (Λ * Λ) n) - 2 * N * Real.log N| ≤ 124 * N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← sum_moebius_Q]
  set A2 := ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) ^ 2
  set A1 := ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d)
  set A0 := ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d
  set r : ℕ → ℝ := fun d => Q (N / d) - φ ((N : ℝ) / d)
  have hsplit : ∑ d ∈ Ioc 0 N, (μ d : ℝ) * Q (N / d) =
      N * A2 - 2 * N * A1 + 2 * N * A0 + ∑ d ∈ Ioc 0 N, (μ d : ℝ) * r d := by
    simp only [A2, A1, A0, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [r, φ]; ring
  have hr : |∑ d ∈ Ioc 0 N, (μ d : ℝ) * r d| ≤ 66 * N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Ioc 0 N, |(μ d : ℝ) * r d|
        ≤ ∑ d ∈ Ioc 0 N, (2 + 2 * Real.log ((N : ℝ) / d) ^ 2) := by
          refine sum_le_sum fun d hd => ?_
          obtain ⟨h1, h2, h3, -⟩ := div_facts hd
          rw [abs_mul]
          have := Q_real h1 h2 h3
          calc |(μ d : ℝ)| * |r d| ≤ 1 * (2 + 2 * Real.log ((N : ℝ) / d) ^ 2) :=
                mul_le_mul (ElementaryEstimates.abs_moebius_le d) this (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = 2 * N + 2 * ∑ d ∈ Ioc 0 N, Real.log ((N : ℝ) / d) ^ 2 := by
          rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_sum]
          simp only [Nat.sub_zero]; ring
      _ ≤ 2 * N + 2 * (32 * N) := by linarith [sum_log_sq_div_le N]
      _ = 66 * N := by ring
  have h2 := abs_sum_moebius_log_sq_sub_le N hN
  have h1 := abs_sum_moebius_log_le N hN
  have h0 := ElementaryEstimates.abs_sum_moebius_div_le N
  rw [hsplit]
  rw [abs_le] at h2 h1 h0 hr ⊢
  constructor <;> nlinarith [h2.1, h2.2, h1.1, h1.2, h0.1, h0.2, hr.1, hr.2]

lemma psi_nat (M : ℕ) : ψ (M : ℝ) = ∑ m ∈ Ioc 0 M, Λ m := by
  rw [Chebyshev.psi, Nat.floor_natCast]

/-- `0 ≤ ∑_{n ≤ N} Λ(n) log(N/n) ≤ 6 N`. -/
lemma sum_vonMangoldt_log_div_le (N : ℕ) :
    0 ≤ ∑ n ∈ Ioc 0 N, Λ n * Real.log ((N : ℝ) / n) ∧
      ∑ n ∈ Ioc 0 N, Λ n * Real.log ((N : ℝ) / n) ≤ 6 * N := by
  constructor
  · refine sum_nonneg fun n hn => mul_nonneg vonMangoldt_nonneg ?_
    exact Real.log_nonneg (one_le_div hn)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N)]
    push_cast
    rw [div_self (by positivity), Real.log_one, mul_zero, add_zero]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have e : ∀ n ∈ Ioc 0 N, Λ n * Real.log (((N : ℝ) + 1) / n) =
        Λ n * Real.log ((N : ℝ) / n) + Λ n * (Real.log ((N : ℝ) + 1) - Real.log N) := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
      rw [Real.log_div (by positivity) hn0, Real.log_div hN0.ne' hn0]; ring
    rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, ← psi_nat]
    have hb := (log_succ_bounds hN).2
    have hψ := VonMangoldtMertens.psi_le_six N hN
    have hψ0 : 0 ≤ ψ (N : ℝ) := Chebyshev.psi_nonneg _
    have hl0 : 0 ≤ Real.log ((N : ℝ) + 1) - Real.log N := by
      linarith [(log_succ_bounds hN).1, (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1))]
    have : ψ (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log N) ≤ 6 * N * (1 / N) :=
      mul_le_mul hψ hb hl0 (by positivity)
    rw [show (6 : ℝ) * N * (1 / N) = 6 by field_simp] at this
    linarith

/-- **Selberg's symmetry formula**, Chebyshev form:
`ψ(N) log N + ∑_{n ≤ N} Λ(n) ψ(N/n) = 2 N log N + O(N)`, with error `≤ 130 N`. -/
theorem selberg_symmetry_psi (N : ℕ) (hN : 1 ≤ N) :
    |ψ (N : ℝ) * Real.log N + ∑ n ∈ Ioc 0 N, Λ n * ψ ((N : ℝ) / n) - 2 * N * Real.log N| ≤
      130 * N := by
  have h := selberg_symmetry N hN
  have hconv : ∑ n ∈ Ioc 0 N, (Λ * Λ) n = ∑ n ∈ Ioc 0 N, Λ n * ψ ((N : ℝ) / n) := by
    simp only [mul_apply]
    rw [sum_conv (fun d => Λ d) (fun m => Λ m)]
    refine sum_congr rfl fun d _ => ?_
    rw [Chebyshev.psi, Nat.floor_div_eq_div]
  have hlog : ψ (N : ℝ) * Real.log N =
      ∑ n ∈ Ioc 0 N, Λ n * Real.log n + ∑ n ∈ Ioc 0 N, Λ n * Real.log ((N : ℝ) / n) := by
    rw [psi_nat, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
    rw [Real.log_div (by exact_mod_cast (show N ≠ 0 by omega)) hn0]; ring
  have hT := sum_vonMangoldt_log_div_le N
  rw [sum_add_distrib, hconv] at h
  rw [hlog]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2, hT.1, hT.2]

end SelbergSymmetry
