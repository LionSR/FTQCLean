/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.CubicBarrier

/-!
# The energy barrier for an isolated defect of the cubic code

Bravyi and Haah (arXiv:1105.4159, Theorem 2): creating from the vacuum a set of defects that
contains a charged cluster with no other defect within distance `R` requires crossing an energy
barrier `c log R`. For the cubic code every single defect is charged: its charge `phi` is a
monomial image, never `0` (`not_neutral_single`). So:

* `cubic_barrier_isolated`: every walk of single-qubit `X` errors from `0` to an error with a
  defect `c₀` and no other defect within distance `R` of `c₀` passes through an error with at least
  `P + 2` violated generators, if `27 · 20 ^ P + 4 ≤ L / 3 - 1`, `2 · 20 ^ (P + 1) ≤ L / 3 - 1` and
  `2 · 20 ^ (P + 1) + 2 < R`.
* `cubic_barrier_isolated_log`: for `1000 ≤ R ≤ L`, more than `log₂₀ R - 2` violated generators.
-/

open Finset CubicCore

namespace RGDecoder

namespace Cubic

variable {L : ℕ} [NeZero L]

/-- **A single defect of the cubic code is charged**: no operator of diameter at most `Λ` creates
it alone. -/
theorem not_neutral_single (hL4 : 4 ≤ L) {Λ : ℕ} (hL : 3 * Λ + 3 ≤ L) (c : V L) :
    ¬ (cubicCode L hL4).Neutral Λ {c} := by
  rintro ⟨O, hO, hOd⟩
  replace hO : H O = F2.indicator {c} := hO
  obtain ⟨a, ha⟩ := exists_corner_of_diam hL4 (by omega) hOd
  have hu : ∀ m, (pre a O).1.coeff m ≠ 0 → ∀ j, m j ≤ Λ := fun m hm j =>
    preC_box (ℓ := fun _ => Λ) (fun _ => by omega) (fun v hv => ha (0, v) hv) hm j
  have hw : ∀ m, (pre a O).2.coeff m ≠ 0 → ∀ j, m j ≤ Λ := fun m hm j =>
    preC_box (ℓ := fun _ => Λ) (fun _ => by omega) (fun v hv => ha (1, v) hv) hm j
  set σ : B := f3 * (pre a O).1 + g3 * (pre a O).2 with hσdef
  have hHσ : ∀ c', H O c' = σ.coeff (rel a c') := H_eq_coeff (Λ := Λ) (by omega) ha
  have hc1 : σ.coeff (rel a c) = 1 := by
    rw [← hHσ, hO]
    simp [F2.indicator]
  have hσ : σ = MvPolynomial.monomial (rel a c) 1 := by
    ext n
    rw [MvPolynomial.coeff_monomial]
    by_cases hn : σ.coeff n = 0
    · rw [hn]
      split_ifs with h
      · rw [← h, hc1] at hn
        exact absurd hn one_ne_zero
      · rfl
    · have hrel : rel a (a + toV n) = n :=
        rel_add_toV fun j => by have := coeff_syn_le hu hw hn j; omega
      have h1 := hHσ (a + toV n)
      rw [hrel, hO] at h1
      have hmem : a + toV n = c := by
        by_contra hne
        rw [← h1] at hn
        simp [F2.indicator, hne] at hn
      have : rel a c = n := by rw [← hmem, hrel]
      rw [ite_eq_left this, ← this, hc1]
  have := phi_syn (pre a O).1 (pre a O).2
  rw [← hσdef, hσ] at this
  exact phi_monomial_ne _ this

/-- **The energy barrier for an isolated defect of the cubic code** (Bravyi–Haah,
arXiv:1105.4159, Theorem 2, for a single defect of code 1). -/
theorem cubic_barrier_isolated {y : ℕ → Q L → F2} {T : ℕ} (h0 : y 0 = 0)
    (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → y (t + 1) j = y t j) {c₀ : V L}
    (hc₀ : H (y T) c₀ ≠ 0) {R : ℕ} (hiso : ∀ c, H (y T) c ≠ 0 → c ≠ c₀ → R < cubeDist c c₀)
    {P : ℕ} (hP : 27 * 20 ^ P + 4 ≤ L / 3 - 1) (hP' : 2 * 20 ^ (P + 1) ≤ L / 3 - 1)
    (hR : 2 * 20 ^ (P + 1) + 2 < R) :
    ∃ t ≤ T, P + 2 ≤ (univ.filter fun c => H (y t) c ≠ 0).card := by
  have h20 : 1 ≤ 20 ^ P := Nat.one_le_pow _ _ (by norm_num)
  have hL4 : 4 ≤ L := by omega
  exact (cubicCode L hL4).barrier_isolated (cubicTQO hL4 (Λ := L / 3 - 1) (by omega) (by omega))
    (b := 20) (by norm_num) h0 hstep (K := {c₀}) (r := 0) (R := R) (P := P)
    (fun c hc => by
      rw [mem_singleton] at hc
      subst hc
      exact (cubicCode L hL4).mem_defects.2 hc₀)
    (fun c hc c' hc' => by
      rw [mem_singleton] at hc hc'
      subst hc hc'
      exact (cubeDist_self _).le)
    (fun c hc hcK k hk => by
      rw [mem_singleton] at hcK hk
      subst hk
      exact hiso c ((cubicCode L hL4).mem_defects.1 hc) hcK)
    (not_neutral_single hL4 (by omega) c₀) (by omega) (by omega) hR

/-- **The barrier for an isolated defect is logarithmic**: for `1000 ≤ R ≤ L`, every walk of
single-qubit `X` errors from `0` to an error with a defect and no other defect within distance `R`
of it passes through an error violating more than `log₂₀ R - 2` generators. -/
theorem cubic_barrier_isolated_log {y : ℕ → Q L → F2} {T : ℕ} (h0 : y 0 = 0)
    (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → y (t + 1) j = y t j) {c₀ : V L}
    (hc₀ : H (y T) c₀ ≠ 0) {R : ℕ} (hiso : ∀ c, H (y T) c ≠ 0 → c ≠ c₀ → R < cubeDist c c₀)
    (hR : 1000 ≤ R) (hRL : R ≤ L) :
    ∃ t ≤ T, Real.logb 20 R - 2 < (univ.filter fun c => H (y t) c ≠ 0).card := by
  set P := Nat.log 20 (R / 1000) with hPdef
  have h1 : 20 ^ P ≤ R / 1000 := Nat.pow_log_le_self 20 (by omega)
  have h2 : R / 1000 < 20 ^ (P + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨t, ht, hc⟩ := cubic_barrier_isolated h0 hstep hc₀ hiso (P := P) (by omega)
    (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  refine ⟨t, ht, ?_⟩
  have h3 : R < 20 ^ (P + 4) := by
    rw [pow_add]
    omega
  have h4 : Real.logb 20 R < P + 4 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast (show 0 < R by omega))]
    rw [show ((P : ℝ) + 4) = ((P + 4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast h3
  have h5 : ((P + 2 : ℕ) : ℝ) ≤ (univ.filter fun c => H (y t) c ≠ 0).card := by exact_mod_cast hc
  push_cast at h5
  linarith

end Cubic

end RGDecoder
