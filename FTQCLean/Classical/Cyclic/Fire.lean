/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Burst

/-!
# Fire codes

**Fire codes** (Fire 1959) are cyclic codes built to correct a single burst. Fix a burst length
`b`, an irreducible polynomial `p` of degree at least `b`, and `c ≥ 2b - 1`. The Fire code of
length `n` is the cyclic code with generator polynomial `g = (X^c - 1) p`, where `g ∣ X^n - 1`
and `n` is the least multiple of `c` with `p ∣ X^n - 1`. Usually `c = 2b - 1` and `n` is the
least common multiple of `c` and the order of `p`.

**Theorem** (`FireCode.corrects`). The Fire code corrects every cyclic burst of length at most
`b`: two distinct such bursts never differ by a codeword.

Its redundancy `c + deg p ≥ 3b - 1` is within a factor `3/2` of the Reiger bound `2b`
(`Burst.finrank_add_two_mul_le`).

## Proof

Write the bursts as `X^i A` and `X^j D` with `deg A, deg D < b`, `i ≤ j`, and put
`j - i = c q + ρ` with `ρ < c` (`FireCode.dvd_X_pow_sub_one`).

* Reducing modulo `X^c - 1` gives `X^c - 1 ∣ A - X^ρ D`. Since `c ≥ 2b - 1`, either
  `ρ + b ≤ c`, and then `A = X^ρ D` by degree, or `ρ ≥ b`, and then `D = X^{c-ρ} A`.
* The difference of the bursts is then `X^{i+ρ} D (X^{cq} - 1)` or `X^i A (X^{c(q+1)} - 1)`, up
  to sign. As `p` is coprime to `X` and to the nonzero low-degree factor, it divides
  `X^{cq} - 1`, resp. `X^{c(q+1)} - 1`. By minimality of `n` the exponent is `0`, resp. `n`, so
  the difference vanishes modulo `X^n - 1`.

## References

* P. Fire, *A class of multiple-error-correcting binary codes for non-independent errors*,
  Sylvania report RSL-E-2 (1959).
* S. Lin and D. J. Costello, *Error Control Coding*, §9.3.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 10, §5.
-/

open Polynomial

namespace FireCode

variable {K : Type*} [Field K]

/-- A polynomial with no coefficients from degree `N` on that is divisible by `X^c - 1`,
`N ≤ c`, vanishes. -/
theorem eq_zero_of_dvd {c N : ℕ} (hN : N ≤ c) {q : K[X]}
    (hq : ∀ k, N ≤ k → q.coeff k = 0) (hdvd : X ^ c - 1 ∣ q) : q = 0 := by
  by_contra hq0
  have hdeg : q.natDegree < c := by
    have : q.natDegree < N := by
      rw [natDegree_lt_iff_degree_lt hq0]
      exact (degree_lt_iff_coeff_zero _ _).2 fun k hk => hq k (by exact_mod_cast hk)
    omega
  have hc' : (X ^ c - 1 : K[X]).natDegree = c := by
    rw [← C_1, natDegree_X_pow_sub_C]
  exact hq0 (eq_zero_of_dvd_of_natDegree_lt hdvd (by rw [hc']; exact hdeg))

theorem coeff_X_pow_mul_eq_zero {b ρ : ℕ} {D : K[X]} (hD : ∀ k, b ≤ k → D.coeff k = 0) (k : ℕ)
    (hk : ρ + b ≤ k) : (X ^ ρ * D).coeff k = 0 := by
  rw [coeff_X_pow_mul', ite_eq_left (by omega)]
  exact hD _ (by omega)

theorem isCoprime_X_pow_X_pow_sub_one {c : ℕ} (hc : 0 < c) (i : ℕ) :
    IsCoprime (X ^ i : K[X]) (X ^ c - 1) := by
  refine IsCoprime.pow_left ⟨X ^ (c - 1), -1, ?_⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

theorem not_dvd_of_lowDegree {b : ℕ} {p D : K[X]} (hpb : b ≤ p.natDegree) (hD0 : D ≠ 0)
    (hD : ∀ k, b ≤ k → D.coeff k = 0) : ¬ p ∣ D := by
  intro h
  have h1 := natDegree_le_of_dvd h hD0
  have h2 : D.natDegree < b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · exact absurd (AddMonoidAlgebra.ext (Finsupp.ext fun k => by
        simpa using hD k (by omega))) hD0
    · rw [natDegree_lt_iff_degree_lt hD0]
      exact (degree_lt_iff_coeff_zero _ _).2 fun k hk => hD k (by exact_mod_cast hk)
  omega

/-- **The Fire-code lemma** in polynomial form: if `(X^c - 1) p` divides `X^i A - X^j D` for
low-degree `A, D` and `0 ≤ j - i < n`, then `X^n - 1` divides it too. -/
theorem dvd_X_pow_sub_one {b c n : ℕ} {p A D : K[X]} (hc0 : 0 < c) (hc : 2 * b ≤ c + 1)
    (hcn : c ∣ n) (hp : Irreducible p) (hpb : b ≤ p.natDegree) (hpX : ¬ p ∣ X)
    (hord : ∀ δ, 0 < δ → δ < n → c ∣ δ → ¬ p ∣ X ^ δ - 1)
    (hA : ∀ k, b ≤ k → A.coeff k = 0) (hD : ∀ k, b ≤ k → D.coeff k = 0)
    {i j : ℕ} (hij : i ≤ j) (hδn : j - i < n)
    (hdvd : (X ^ c - 1) * p ∣ X ^ i * A - X ^ j * D) :
    X ^ n - 1 ∣ X ^ i * A - X ^ j * D := by
  obtain ⟨δ, rfl⟩ : ∃ δ, j = i + δ := ⟨j - i, by omega⟩
  have hδ : δ < n := by omega
  have hdiv := Nat.div_add_mod δ c
  set q := δ / c
  set ρ := δ % c
  have hρ : ρ < c := Nat.mod_lt _ hc0
  have hpow : X ^ (c * q) - 1 ∣ (X ^ (c * q) - 1 : K[X]) := dvd_rfl
  have hcq : (X ^ c - 1 : K[X]) ∣ X ^ (c * q) - 1 := pow_one_sub_dvd_pow_mul_sub_one X c q
  generalize hN : c * q = N at hdiv hpow hcq
  rw [← hdiv] at hδ hdvd ⊢
  have hcN : c ∣ N := ⟨q, hN.symm⟩
  have hpd : p ∣ X ^ i * A - X ^ (i + (N + ρ)) * D := (dvd_mul_left p _).trans hdvd
  have hcd : X ^ c - 1 ∣ X ^ i * A - X ^ (i + (N + ρ)) * D := (dvd_mul_right _ p).trans hdvd
  have hpXi : ∀ k, IsCoprime p (X ^ k) := fun k => ((hp.coprime_iff_not_dvd).2 hpX).pow_right
  -- reduce modulo `X^c - 1`
  have h1 : X ^ c - 1 ∣ A - X ^ ρ * D := by
    have e1 : X ^ i * A - X ^ (i + (N + ρ)) * D = X ^ i * (A - X ^ (N + ρ) * D) := by ring
    rw [e1] at hcd
    have h2 := (isCoprime_X_pow_X_pow_sub_one hc0 i).symm.dvd_of_dvd_mul_left hcd
    have e2 : A - X ^ ρ * D = (A - X ^ (N + ρ) * D) + X ^ ρ * D * (X ^ N - 1) := by ring
    rw [e2]
    exact dvd_add h2 (dvd_mul_of_dvd_right hcq _)
  by_cases hcase : ρ + b ≤ c
  · -- `A = X^ρ D`
    have hAD : A = X ^ ρ * D := by
      refine sub_eq_zero.1 (eq_zero_of_dvd hcase (fun k hk => ?_) h1)
      rw [coeff_sub, hA k (by omega), coeff_X_pow_mul_eq_zero hD k hk, sub_zero]
    have e3 : X ^ i * A - X ^ (i + (N + ρ)) * D = -(X ^ (i + ρ) * D * (X ^ N - 1)) := by
      rw [hAD]
      ring
    rw [e3] at hpd ⊢
    rw [dvd_neg] at hpd ⊢
    by_cases hD0 : D = 0
    · simp [hD0]
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · simp [hN0]
    · exfalso
      have hpD : IsCoprime p D := (hp.coprime_iff_not_dvd).2 (not_dvd_of_lowDegree hpb hD0 hD)
      have : p ∣ X ^ N - 1 := ((hpXi _).mul_right hpD).dvd_of_dvd_mul_left hpd
      exact hord N hN0 (by omega) hcN this
  · -- `D = X^{c - ρ} A`
    have hρb : b ≤ ρ := by omega
    obtain ⟨e, he⟩ : ∃ e, c = ρ + e := ⟨c - ρ, by omega⟩
    have hDA : D = X ^ e * A := by
      have h2 : X ^ c - 1 ∣ X ^ e * A - D := by
        have e4 : X ^ e * A - D = X ^ e * (A - X ^ ρ * D) + (X ^ c - 1) * D := by
          rw [he]
          ring
        rw [e4]
        exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_right _ _)
      refine (sub_eq_zero.1 (eq_zero_of_dvd le_rfl (fun k hk => ?_) h2)).symm
      rw [coeff_sub, hD k (by omega), coeff_X_pow_mul', ite_eq_left (by omega),
        hA _ (by omega), sub_zero]
    have e5 : X ^ i * A - X ^ (i + (N + ρ)) * D = -(X ^ i * A * (X ^ (N + c) - 1)) := by
      rw [hDA, he]
      ring
    rw [e5] at hpd ⊢
    rw [dvd_neg] at hpd ⊢
    by_cases hA0 : A = 0
    · simp [hA0]
    have hpA : IsCoprime p A := (hp.coprime_iff_not_dvd).2 (not_dvd_of_lowDegree hpb hA0 hA)
    have hpNc : p ∣ X ^ (N + c) - 1 := ((hpXi _).mul_right hpA).dvd_of_dvd_mul_left hpd
    by_cases hlt : N + c < n
    · exact absurd hpNc (hord _ (by omega) hlt (dvd_add hcN dvd_rfl))
    · -- then `N + c = n`
      obtain ⟨t, rfl⟩ := hcn
      have hqt : q < t := Nat.lt_of_mul_lt_mul_left (a := c) (by omega)
      have : c * (q + 1) ≤ c * t := Nat.mul_le_mul_left _ hqt
      have hNc : N + c = c * t := by rw [mul_add, mul_one] at this; omega
      rw [hNc]
      exact dvd_mul_left _ _

open CyclicCode Burst

variable {n : ℕ} [NeZero n]

/-- A cyclic burst is the fold of `X^i A` with `deg A < b`. -/
theorem exists_of_isCyclicBurst {b : ℕ} {e : ZMod n → K} (h : IsCyclicBurst b e) :
    ∃ i < n, ∃ A : K[X], (∀ k, b ≤ k → A.coeff k = 0) ∧ fold K n (X ^ i * A) = e := by
  obtain ⟨i, hi⟩ := h
  set c' := shift^[n - i.val] e
  have hrot : ∀ j, c' j = e (j + i) := by
    intro j
    simp only [c', shift_iterate]
    congr 1
    have : ((n - i.val : ℕ) : ZMod n) = -i := by
      rw [Nat.cast_sub (ZMod.val_lt i).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [this, sub_neg_eq_add]
  refine ⟨i.val, ZMod.val_lt i, toPoly K c', fun k hk => ?_, ?_⟩
  · rw [coeff_toPoly]
    split_ifs with hkn
    · by_contra hne
      rw [hrot] at hne
      have := hi _ hne
      rw [add_sub_cancel_right, ZMod.val_cast_of_lt hkn] at this
      omega
    · rfl
  · rw [fold_X_pow_mul, fold_toPoly, shift_iterate]
    funext j
    rw [hrot, ZMod.natCast_zmod_val, sub_add_cancel]

/-- **Fire codes correct bursts.** Let `p` be irreducible of degree at least `b`, `c ≥ 2b - 1`,
and `g = (X^c - 1) p ∣ X^n - 1`. Suppose that no `0 < δ < n` divisible by `c` has
`p ∣ X^δ - 1`; this holds when `n` is the least common multiple of `c` and the order of `p`.
Then two cyclic bursts of length at most `b` that differ by a codeword of the cyclic code
generated by `g` are equal. -/
theorem corrects {b c : ℕ} {p : K[X]} (hc0 : 0 < c) (hc : 2 * b ≤ c + 1) (hcn : c ∣ n)
    (hp : Irreducible p) (hpb : b ≤ p.natDegree)
    (hg : (X ^ c - 1) * p ∣ X ^ n - 1)
    (hord : ∀ δ, 0 < δ → δ < n → c ∣ δ → ¬ p ∣ X ^ δ - 1)
    {e₁ e₂ : ZMod n → K} (h₁ : IsCyclicBurst b e₁) (h₂ : IsCyclicBurst b e₂)
    (hmem : e₁ - e₂ ∈ gen n ((X ^ c - 1) * p)) : e₁ = e₂ := by
  have hpX : ¬ p ∣ X := by
    intro hdvd
    have h1 : p ∣ X ^ n - 1 := (dvd_mul_left p _).trans hg
    have h2 : p ∣ X ^ n := hdvd.trans (dvd_pow_self X (NeZero.ne n))
    have h3 : p ∣ 1 := by
      have := dvd_sub h2 h1
      rwa [sub_sub_cancel] at this
    exact hp.not_isUnit (isUnit_of_dvd_one h3)
  obtain ⟨i, hi, A, hA, rfl⟩ := exists_of_isCyclicBurst h₁
  obtain ⟨j, hj, D, hD, rfl⟩ := exists_of_isCyclicBurst h₂
  rw [← map_sub, fold_mem_gen_iff hg] at hmem
  have key : X ^ n - 1 ∣ X ^ i * A - X ^ j * D := by
    rcases le_total i j with hij | hji
    · exact dvd_X_pow_sub_one hc0 hc hcn hp hpb hpX hord hA hD hij (by omega) hmem
    · have hmem' : (X ^ c - 1) * p ∣ X ^ j * D - X ^ i * A := by
        have := (dvd_neg).2 hmem
        rwa [neg_sub] at this
      have := (dvd_neg).2 (dvd_X_pow_sub_one hc0 hc hcn hp hpb hpX hord hD hA hji (by omega) hmem')
      rwa [neg_sub] at this
  rw [← sub_eq_zero, ← map_sub, fold_eq_zero_iff]
  exact key

/-- **Fire codes as `[n, n - c - deg p]` cyclic codes** correcting bursts of length `b` (for monic
`p`): with `c = 2b - 1` the redundancy is `c + deg p ≥ 3b - 1`. -/
theorem finrank_add {c : ℕ} {p : K[X]} (hc0 : 0 < c) (hp : p.Monic)
    (hg : (X ^ c - 1) * p ∣ X ^ n - 1) :
    Module.finrank K (gen n ((X ^ c - 1) * p)) + (c + p.natDegree) = n := by
  have hXc : (X ^ c - 1 : K[X]).Monic := monic_X_pow_sub_one hc0.ne'
  have hdeg : ((X ^ c - 1 : K[X]) * p).natDegree = c + p.natDegree := by
    rw [natDegree_mul hXc.ne_zero hp.ne_zero, natDegree_X_pow_sub_one]
  have hle := natDegree_le_of_dvd hg (monic_X_pow_sub_one (NeZero.ne n)).ne_zero
  rw [hdeg, natDegree_X_pow_sub_one] at hle
  rw [finrank_gen (hXc.mul hp) hg, hdeg]
  omega

end FireCode
