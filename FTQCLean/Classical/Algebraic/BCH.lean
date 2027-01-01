/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.Binary.F2
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Binary BCH codes

Let `K ⊇ 𝔽₂` be a field of degree `m` over `𝔽₂` and `β : ι → K` distinct nonzero points. The
binary **BCH code** with designed distance `s + 1` is

`{c ∈ 𝔽₂^ι | ∑ⱼ cⱼ βⱼ^i = 0 for i = 1, …, s}`

(`BCH.code`). The primitive narrow-sense code takes `ι = K ∖ {0}`, of length `n = 2^m - 1`.

* **Distance** (`BCH.le_minDist`): the minimum distance is at least `s + 1`. If `c ≠ 0` had
  support `T` with `|T| ≤ s`, pick `k ∈ T` and put `p = X ∏_{j ∈ T, j ≠ k} (X - βⱼ)`. It has
  degree `|T| ≤ s` and no constant term, so the checks give `∑ⱼ cⱼ p(βⱼ) = 0`; but the only
  nonzero term is `c_k p(β_k) = β_k ∏ (β_k - βⱼ) ≠ 0`.
* **Dimension** (`BCH.card_le_finrank_add`): the code has dimension at least
  `n - m ⌈s / 2⌉`. Squaring is additive in characteristic two and fixes `𝔽₂`, so
  `∑ⱼ cⱼ βⱼ^{2i} = (∑ⱼ cⱼ βⱼ^i)²` (`BCH.syn_two_mul`): the checks of even index follow from
  those of smaller index, and only the `⌈s / 2⌉` odd ones count, each `m` linear conditions
  over `𝔽₂`.

For designed distance `2t + 1` the primitive code has length `2^m - 1`, dimension at least
`2^m - 1 - m t` and distance at least `2t + 1` (`BCH.primitive`): for fixed `t` it corrects `t`
errors with `t log₂ n` redundancy, matching the Hamming bound to first order.

## References

* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Inf. Control 3, 68 (1960).
* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres 2, 147 (1959).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 7 §6.
-/

open Finset Polynomial Module

namespace BCH

variable {K ι : Type*} [Field K] [Algebra F2 K] [Fintype ι]

/-- The `i`-th syndrome `∑ⱼ cⱼ βⱼ^i`. -/
noncomputable def syn (β : ι → K) (i : ℕ) : (ι → F2) →ₗ[F2] K where
  toFun c := ∑ j, algebraMap F2 K (c j) * β j ^ i
  map_add' c c' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Algebra.smul_def, Finset.mul_sum, mul_assoc]

theorem syn_apply (β : ι → K) (i : ℕ) (c : ι → F2) :
    syn β i c = ∑ j, algebraMap F2 K (c j) * β j ^ i := rfl

/-- The `s` parity checks over `K`. -/
noncomputable def checks (β : ι → K) (s : ℕ) : (ι → F2) →ₗ[F2] (Fin s → K) :=
  LinearMap.pi fun i => syn β (i + 1)

/-- The binary BCH code with designed distance `s + 1`. -/
noncomputable def code (β : ι → K) (s : ℕ) : LinearCode F2 ι := LinearMap.ker (checks β s)

theorem mem_code {β : ι → K} {s : ℕ} {c : ι → F2} :
    c ∈ code β s ↔ ∀ i, 1 ≤ i → i ≤ s → syn β i c = 0 := by
  simp only [code, LinearMap.mem_ker, checks, funext_iff, LinearMap.pi_apply, Pi.zero_apply]
  constructor
  · intro h i hi1 his
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact h ⟨k, by omega⟩
  · intro h i
    exact h _ (by omega) i.isLt

/-- The checks annihilate every polynomial of degree at most `s` without constant term. -/
theorem sum_mul_eval_eq_zero {β : ι → K} {s : ℕ} {c : ι → F2} (hc : c ∈ code β s) {p : K[X]}
    (hp : p.natDegree ≤ s) (h0 : p.coeff 0 = 0) :
    ∑ j, algebraMap F2 K (c j) * p.eval (β j) = 0 := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [h0]
  · have h := (mem_code.1 hc) i hi0 (by simp only [Finset.mem_range] at hi; omega)
    rw [syn_apply] at h
    calc ∑ j, algebraMap F2 K (c j) * (p.coeff i * β j ^ i)
        = p.coeff i * ∑ j, algebraMap F2 K (c j) * β j ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h, mul_zero]

/-- A codeword of weight at most `s` vanishes. -/
theorem eq_zero_of_hammingNorm_le {β : ι → K} (hβ : Function.Injective β) (hβ0 : ∀ j, β j ≠ 0)
    {s : ℕ} {c : ι → F2} (hc : c ∈ code β s) (hw : hammingNorm c ≤ s) : c = 0 := by
  classical
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  set T : Finset ι := {j | c j ≠ 0}
  have hkT : k ∈ T := by simp [T, hk]
  set p : K[X] := X * ∏ j ∈ T.erase k, (X - C (β j))
  have hdeg : p.natDegree ≤ s := by
    have h1 : p.natDegree ≤ 1 + (T.erase k).card := by
      refine (natDegree_mul_le).trans (add_le_add natDegree_X_le ?_)
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => natDegree_X_sub_C_le (β j)).trans ?_
      simp
    have h2 : (T.erase k).card + 1 = T.card := Finset.card_erase_add_one hkT
    have h3 : T.card = hammingNorm c := rfl
    omega
  have h := sum_mul_eval_eq_zero hc hdeg (coeff_X_mul_zero _)
  rw [Finset.sum_eq_single k] at h
  · have hev : p.eval (β k) ≠ 0 := by
      simp only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
      refine mul_ne_zero (hβ0 k) (Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 ?_)
      exact fun h => (Finset.ne_of_mem_erase hj) (hβ h.symm)
    exact mul_ne_zero ((map_ne_zero (algebraMap F2 K)).2 hk) hev h
  · intro j _ hjk
    by_cases hj : c j = 0
    · simp [hj]
    · have hjT : j ∈ T.erase k := Finset.mem_erase.2 ⟨hjk, by simp [T, hj]⟩
      have : p.eval (β j) = 0 := by
        simp only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hjT (sub_self _))
      rw [this, mul_zero]
  · simp

/-- **BCH bound.** The binary BCH code with designed distance `s + 1` has minimum distance at
least `s + 1`. -/
theorem le_minDist {β : ι → K} (hβ : Function.Injective β) (hβ0 : ∀ j, β j ≠ 0) (s : ℕ) :
    ((s + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (code β s : Set (ι → F2)) := by
  rw [LinearCode.natCast_le_minDist_iff]
  intro x hx hx0
  by_contra h
  exact hx0 (eq_zero_of_hammingNorm_le hβ hβ0 hx (by omega))

/-- Squaring is additive and fixes `𝔽₂`: `∑ⱼ cⱼ βⱼ^{2i} = (∑ⱼ cⱼ βⱼ^i)²`. -/
theorem syn_two_mul (β : ι → K) (i : ℕ) (c : ι → F2) :
    syn β (2 * i) c = syn β i c ^ 2 := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap F2 K) 2).1 (ZMod.charP 2)
  rw [syn_apply, syn_apply, sum_pow_char]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : algebraMap F2 K (c j) ^ 2 = algebraMap F2 K (c j) := by
    rw [← map_pow]
    congr 1
    generalize c j = u
    revert u; decide
  rw [mul_pow, hc, pow_mul']

/-- The checks of odd index `1, 3, …, ≤ s`. -/
noncomputable def oddChecks (β : ι → K) (s : ℕ) : (ι → F2) →ₗ[F2] (Fin ((s + 1) / 2) → K) :=
  LinearMap.pi fun i => syn β (2 * i + 1)

/-- The checks of odd index imply all the others. -/
theorem ker_oddChecks_le (β : ι → K) (s : ℕ) : LinearMap.ker (oddChecks β s) ≤ code β s := by
  intro c hc
  simp only [LinearMap.mem_ker, oddChecks, funext_iff, LinearMap.pi_apply,
    Pi.zero_apply] at hc
  rw [mem_code]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi1 his
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, syn_two_mul, ih k (by omega) (by omega) (by omega)]
      ring
    · exact hc ⟨k, by omega⟩

/-- **Dimension of BCH codes.** With `m = [K : 𝔽₂]`, the code has dimension at least
`n - m ⌈s / 2⌉`. -/
theorem card_le_finrank_add [Finite K] (β : ι → K) (s : ℕ) :
    Fintype.card ι ≤ finrank F2 (code β s) + (s + 1) / 2 * finrank F2 K := by
  have : Module.Finite F2 K := Module.Finite.of_finite
  have h1 := LinearMap.finrank_range_add_finrank_ker (oddChecks β s)
  have h2 : finrank F2 (LinearMap.range (oddChecks β s)) ≤ (s + 1) / 2 * finrank F2 K := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    simp
  have h3 := Submodule.finrank_mono (ker_oddChecks_le β s)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- **Primitive narrow-sense binary BCH codes.** Over `K` with `|K| = 2^m`, the code on the
`2^m - 1` nonzero points with designed distance `2t + 1` has dimension at least
`2^m - 1 - m t` and distance at least `2t + 1`. -/
theorem primitive [Fintype K] [DecidableEq K] {m : ℕ} (hK : Fintype.card K = 2 ^ m) (t : ℕ) :
    Fintype.card {x : K // x ≠ 0} = 2 ^ m - 1 ∧
      2 ^ m - 1 ≤ finrank F2 (code (Subtype.val : {x : K // x ≠ 0} → K) (2 * t)) + t * m ∧
      ((2 * t + 1 : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (code (Subtype.val : {x : K // x ≠ 0} → K) (2 * t) :
          Set ({x : K // x ≠ 0} → F2)) := by
  have hcard : Fintype.card {x : K // x ≠ 0} = 2 ^ m - 1 := by
    rw [Fintype.card_subtype_compl, hK, Fintype.card_unique]
  have hm : finrank F2 K = m := by
    have := Module.card_eq_pow_finrank (K := F2) (V := K)
    rw [hK, ZMod.card] at this
    exact (Nat.pow_right_injective le_rfl this).symm
  refine ⟨hcard, ?_, le_minDist Subtype.val_injective
    (fun x : {x : K // x ≠ 0} => x.property) (2 * t)⟩
  have := card_le_finrank_add (Subtype.val : {x : K // x ≠ 0} → K) (2 * t)
  rw [hcard, hm, show (2 * t + 1) / 2 = t by omega] at this
  exact this

end BCH
