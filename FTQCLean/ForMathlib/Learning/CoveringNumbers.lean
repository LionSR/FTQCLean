/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.RademacherComplexity

/-!
# Covering and packing numbers, and a one-scale chaining bound

For a finite set `T` and a distance-like function `d`, an `ε`-cover of `T` is a set `C` such
that every `t ∈ T` is within `ε` of some `c ∈ C`, and an `ε`-packing is a set whose distinct
points are more than `ε` apart.

* `Covering.exists_packing_cover`: for `ε ≥ 0`, a maximal `ε`-packing inside `T` is an
  `ε`-cover of `T`; so `N(ε) ≤ M(ε)`.
* `Covering.card_packing_le` (with the triangle inequality): every `2ε`-packing is at most as
  large as every `ε`-cover; so `M(2ε) ≤ N(ε)`.
* `Covering.sup_le_sup_cover`: if `C` is an `ε`-cover of `A ⊆ ℝᵐ` in the Euclidean norm, then
  for every sign vector `σ`, `max_{a ∈ A} ⟨σ, a⟩ ≤ max_{c ∈ C} ⟨σ, c⟩ + √m ε`.
* `Covering.rademacher_le` (**one-scale chaining**): with Massart's lemma on the cover,
  `𝔼_σ max_{a ∈ A} ⟨σ, a⟩ ≤ R √(2 log N(ε)) + √m ε` for a cover by points of norm `≤ R`.

## References

* R. M. Dudley, *The sizes of compact subsets of Hilbert space and continuity of Gaussian
  processes*, J. Funct. Anal. 1 (1967).
* R. Vershynin, *High-Dimensional Probability*, §4.2 and §8.1.
-/

open Finset Real Rademacher UniformConvergence

namespace Covering

section General

variable {X : Type*} (d : X → X → ℝ)

/-- `C` is an `ε`-cover of `T`. -/
def IsCover (T C : Finset X) (ε : ℝ) : Prop := ∀ t ∈ T, ∃ c ∈ C, d t c ≤ ε

/-- `P` is an `ε`-packing. -/
def IsPacking (P : Finset X) (ε : ℝ) : Prop := ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ε < d p q

/-- **A maximal packing is a cover.** -/
theorem exists_packing_cover (hsymm : ∀ x y, d x y = d y x) (hd0 : ∀ x, d x x = 0)
    (T : Finset X) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P ⊆ T, IsPacking d P ε ∧ IsCover d T P ε := by
  classical
  set S := T.powerset.filter fun P => IsPacking d P ε
  have h0 : (∅ : Finset X) ∈ S :=
    mem_filter.2 ⟨empty_mem_powerset _, fun p hp => absurd hp (notMem_empty p)⟩
  obtain ⟨P, hPS, hmax⟩ := exists_max_image S card ⟨_, h0⟩
  obtain ⟨hPT, hP⟩ := mem_filter.1 hPS
  rw [mem_powerset] at hPT
  refine ⟨P, hPT, hP, fun t ht => ?_⟩
  by_contra hno
  push Not at hno
  have htP : t ∉ P := fun htP => by
    have := hno t htP
    rw [hd0] at this
    linarith
  have hins : insert t P ∈ S := by
    rw [mem_filter, mem_powerset]
    refine ⟨insert_subset ht hPT, fun p hp q hq hpq => ?_⟩
    rcases mem_insert.1 hp with rfl | hp' <;> rcases mem_insert.1 hq with rfl | hq'
    · exact absurd rfl hpq
    · exact hno q hq'
    · rw [hsymm]; exact hno p hp'
    · exact hP p hp' q hq' hpq
  have := hmax _ hins
  rw [card_insert_of_notMem htP] at this
  omega

/-- **Packing numbers are at most covering numbers at half the scale.** -/
theorem card_packing_le (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {P C : Finset X} {ε : ℝ}
    (hP : IsPacking d P (2 * ε)) (hC : IsCover d P C ε) : #P ≤ #C := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, _⟩
  · simp
  have : Nonempty X := ⟨p₀⟩
  choose! f hfC hfd using hC
  refine card_le_card_of_injOn f (fun p hp => hfC p hp) fun p hp q hq hpq => ?_
  by_contra hne
  have h1 := htri p (f p) q
  have h2 := hfd p hp
  have h3 := hfd q hq
  rw [hpq, hsymm (f q) q] at h1
  rw [hpq] at h2
  have := hP p hp q hq hne
  linarith

end General

variable {m : ℕ}

/-- The Euclidean distance on `ℝᵐ`. -/
noncomputable def d2 (a b : Fin m → ℝ) : ℝ := √(∑ i, (a i - b i) ^ 2)

theorem sgn_sq (T : Finset (Fin m)) (i : Fin m) : sgn T i ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- **Discretization.** -/
theorem sup_le_sup_cover (A C : Finset (Fin m → ℝ)) (hA : A.Nonempty) (hC : C.Nonempty)
    {ε : ℝ} (hcov : IsCover d2 A C ε) (T : Finset (Fin m)) :
    A.sup' hA (fun a => ∑ i, sgn T i * a i) ≤
      C.sup' hC (fun c => ∑ i, sgn T i * c i) + √m * ε := by
  refine sup'_le hA _ fun a ha => ?_
  obtain ⟨c, hc, hd⟩ := hcov a ha
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => sgn T i) (fun i => a i - c i)
  simp only [sgn_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hle : ∑ i, sgn T i * (a i - c i) ≤ √m * d2 a c := by
    rw [d2, ← sqrt_mul (Nat.cast_nonneg m)]
    exact (le_abs_self _).trans (abs_le_sqrt hcs)
  have hsplit : ∑ i, sgn T i * a i = ∑ i, sgn T i * c i + ∑ i, sgn T i * (a i - c i) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have := le_sup' (fun c => ∑ i, sgn T i * c i) hc
  have hm : √m * d2 a c ≤ √m * ε := mul_le_mul_of_nonneg_left hd (sqrt_nonneg _)
  linarith

/-- **One-scale chaining**: Massart's lemma on an `ε`-cover. -/
theorem rademacher_le (A C : Finset (Fin m → ℝ)) (hA : A.Nonempty) (hC : C.Nonempty)
    {ε R : ℝ} (hR0 : 0 < R) (hR : ∀ c ∈ C, ∑ i, c i ^ 2 ≤ R ^ 2) (hcov : IsCover d2 A C ε) :
    (∑ T : Finset (Fin m), A.sup' hA fun a => ∑ i, sgn T i * a i) / 2 ^ m ≤
      R * √(2 * log #C) + √m * ε := by
  have hmass := massart C hC hR0 hR
  have hsum : ∑ T : Finset (Fin m), A.sup' hA (fun a => ∑ i, sgn T i * a i) ≤
      ∑ T : Finset (Fin m), (C.sup' hC (fun c => ∑ i, sgn T i * c i) + √m * ε) :=
    sum_le_sum fun T _ => sup_le_sup_cover A C hA hC hcov T
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_iff₀ h2]
  rw [div_le_iff₀ h2] at hmass
  push_cast at hsum
  nlinarith

end Covering
