/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# The BCH bound for cyclic codes

Let `α` be a primitive `n`-th root of unity in an extension `L` of `K`. If the generator
polynomial `g` vanishes at the `δ - 1` consecutive powers `α^b, …, α^{b + δ - 2}`, every nonzero
codeword of the cyclic code `gen g` has weight at least `δ` (`CyclicCode.bch_bound`).

**Power sums.** If `∑_i w_i β_i^j = 0` for `j < s` with distinct nodes `β_i` and at most `s`
nonzero weights, all weights vanish (`CyclicCode.eq_zero_of_sum_pow`): pair the sums with the
polynomial vanishing at all nodes but one.

**Roots of codewords.** A codeword `c` of `gen g` has `c(β) = ∑_i c_i β^i = 0` at every root `β`
of `g` with `β^n = 1` (`CyclicCode.aeval_toPoly_eq_zero`), since `c(X) ≡ g(X) f(X)` modulo
`X^n - 1`. At `β = α^{b + j}` this is a power sum in the distinct nodes `α^i` with weights
`c_i α^{b i}`.

**BCH codes.** The lcm of the minimal polynomials of `α^b, …, α^{b + δ - 2}` over `K`
(`CyclicCode.bchGen`) is a monic divisor of `X^n - 1` of degree at most `(δ - 1) [L : K]`, so its
cyclic code has dimension at least `n - (δ - 1) [L : K]` and minimum weight at least `δ`
(`CyclicCode.bch_params`).

## References

* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Inform. Control 3 (1960).
* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres 2 (1959).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 7, §6.
-/

open Polynomial Finset Module

namespace CyclicCode

variable {L : Type*} [Field L]

/-- **Power sums with few nonzero weights vanish.** If `∑_i w_i β_i^j = 0` for all `j < s`, the
nodes `β_i` are distinct and at most `s` weights are nonzero, then all weights vanish. -/
theorem eq_zero_of_sum_pow [DecidableEq L] {ι : Type*} [Fintype ι] {β : ι → L}
    (hβ : Function.Injective β) {w : ι → L} {s : ℕ}
    (h : ∀ j < s, ∑ i, w i * β i ^ j = 0) (hw : #{i | w i ≠ 0} ≤ s) : w = 0 := by
  classical
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hne (funext h')
  set T : Finset ι := {i | w i ≠ 0}
  have hkT : k ∈ T := by simpa [T] using hk
  set p : L[X] := ∏ i ∈ T.erase k, (X - C (β i))
  have hdeg : p.natDegree < s := by
    have h1 : p.natDegree ≤ (T.erase k).card := by
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => natDegree_X_sub_C_le (β i)).trans ?_
      simp
    have h2 : (T.erase k).card + 1 = T.card := Finset.card_erase_add_one hkT
    omega
  have hsum : ∑ i, w i * p.eval (β i) = 0 := by
    simp_rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := h j (Finset.mem_range.1 hj)
    calc ∑ i, w i * (p.coeff j * β i ^ j) = p.coeff j * ∑ i, w i * β i ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single k] at hsum
  · have hev : p.eval (β k) ≠ 0 := by
      simp only [p, eval_prod, eval_sub, eval_X, eval_C]
      refine Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 ?_
      exact fun h => (Finset.ne_of_mem_erase hi) (hβ h.symm)
    exact mul_ne_zero hk hev hsum
  · intro i _ hik
    by_cases hi : w i = 0
    · simp [hi]
    · have hiT : i ∈ T.erase k := Finset.mem_erase.2 ⟨hik, by simpa [T] using hi⟩
      have : p.eval (β i) = 0 := by
        simp only [p, eval_prod, eval_sub, eval_X, eval_C]
        exact Finset.prod_eq_zero hiT (sub_self _)
      rw [this, mul_zero]
  · simp

variable {K : Type*} [Field K] [Algebra K L] {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- Evaluating the polynomial of a word at `β`. -/
theorem aeval_toPoly [NeZero n] (c : ZMod n → K) (β : L) :
    aeval β (toPoly K c) = ∑ i, algebraMap K L (c i) * β ^ i.val := by
  simp [toPoly, map_sum, aeval_monomial]

/-- **Roots of codewords.** A codeword of `gen g` vanishes at every root `β` of `g` with
`β^n = 1`. -/
theorem aeval_toPoly_eq_zero {g : K[X]} {c : ZMod n → K} (hc : c ∈ gen n g) {β : L}
    (hβn : β ^ n = 1) (hβ : aeval β g = 0) : aeval β (toPoly K c) = 0 := by
  obtain ⟨f, hf⟩ := mem_gen.1 hc
  have h1 : fold K n (toPoly K c - g * f) = 0 := by rw [map_sub, fold_toPoly, hf, sub_self]
  obtain ⟨q, hq⟩ := (fold_eq_zero_iff _).1 h1
  have h2 : aeval β (toPoly K c - g * f) = 0 := by
    rw [hq, map_mul]
    simp [hβn]
  rw [map_sub, map_mul, hβ, zero_mul, sub_zero] at h2
  exact h2

/-- **The BCH bound.** If `α` is a primitive `n`-th root of unity and `g` vanishes at
`α^b, …, α^{b + δ - 2}`, every nonzero codeword of `gen g` has weight at least `δ`. -/
theorem bch_bound [DecidableEq K] {α : L} (hα : IsPrimitiveRoot α n) {g : K[X]} (b δ : ℕ)
    (hroots : ∀ j < δ - 1, aeval (α ^ (b + j)) g = 0) {c : ZMod n → K} (hc : c ∈ gen n g)
    (hne : c ≠ 0) : δ ≤ hammingNorm c := by
  classical
  by_contra hlt
  push Not at hlt
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  set w : ZMod n → L := fun i => algebraMap K L (c i) * (α ^ i.val) ^ b
  have hinj : Function.Injective fun i : ZMod n => α ^ i.val := by
    intro i i' h
    exact ZMod.val_injective n (hα.pow_inj (ZMod.val_lt i) (ZMod.val_lt i') h)
  have hsum : ∀ j < δ - 1, ∑ i, w i * (α ^ i.val) ^ j = 0 := by
    intro j hj
    have hβn : (α ^ (b + j)) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
    have h := aeval_toPoly_eq_zero hc hβn (hroots j hj)
    rw [aeval_toPoly] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w]
    rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    ring_nf
  have hw : #{i | w i ≠ 0} ≤ δ - 1 := by
    have : ({i | w i ≠ 0} : Finset (ZMod n)) = ({i | c i ≠ 0} : Finset (ZMod n)) := by
      ext i
      simp [w, hα0]
    rw [this]
    change hammingNorm c ≤ δ - 1
    omega
  have hw0 := eq_zero_of_sum_pow hinj hsum hw
  apply hne
  funext i
  have := congrFun hw0 i
  simp only [w, Pi.zero_apply, mul_eq_zero, map_eq_zero, pow_eq_zero_iff', hα0, ne_eq,
    false_and, or_false] at this
  exact this

omit [Algebra K L] [NeZero n] in
theorem natDegree_lcm_le' [DecidableEq K] (p q : K[X]) :
    (lcm p q).natDegree ≤ p.natDegree + q.natDegree := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  rw [← natDegree_mul hp hq]
  exact natDegree_le_of_dvd (lcm_dvd (dvd_mul_right p q) (dvd_mul_left q p)) (mul_ne_zero hp hq)

omit [Algebra K L] [NeZero n] in
theorem natDegree_lcm_le [DecidableEq K] {ι : Type*} (s : Finset ι) (f : ι → K[X]) :
    (s.lcm f).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert, Finset.sum_insert ha]
    exact (natDegree_lcm_le' _ _).trans (Nat.add_le_add_left ih _)

variable (K) in
open scoped Classical in
/-- The generator polynomial of the BCH code with designed distance `δ`: the lcm of the minimal
polynomials of `α^b, …, α^{b + δ - 2}` over `K`. -/
noncomputable def bchGen (α : L) (b δ : ℕ) : K[X] :=
  (range (δ - 1)).lcm fun j => minpoly K (α ^ (b + j))

variable [FiniteDimensional K L]

omit [NeZero n] in
theorem bchGen_ne_zero (α : L) (b δ : ℕ) : bchGen K α b δ ≠ 0 := by
  classical
  intro h
  rw [bchGen, Finset.lcm_eq_zero_iff] at h
  obtain ⟨j, -, hj⟩ := h
  exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K) (α ^ (b + j))) hj

omit [NeZero n] in
open scoped Classical in
theorem bchGen_monic (α : L) (b δ : ℕ) : (bchGen K α b δ).Monic := by
  have h := monic_normalize (bchGen_ne_zero (K := K) α b δ)
  rwa [bchGen, Finset.normalize_lcm] at h

omit [NeZero n] [FiniteDimensional K L] in
theorem aeval_bchGen (α : L) (b δ : ℕ) {j : ℕ} (hj : j < δ - 1) :
    aeval (α ^ (b + j)) (bchGen K α b δ) = 0 := by
  classical
  obtain ⟨q, hq⟩ : minpoly K (α ^ (b + j)) ∣ bchGen K α b δ :=
    Finset.dvd_lcm (Finset.mem_range.2 hj)
  rw [hq, map_mul, minpoly.aeval, zero_mul]

omit [NeZero n] [FiniteDimensional K L] in
theorem bchGen_dvd_of {α : L} {b δ : ℕ} {G : K[X]}
    (h : ∀ j < δ - 1, minpoly K (α ^ (b + j)) ∣ G) : bchGen K α b δ ∣ G := by
  classical
  rw [bchGen, Finset.lcm_dvd_iff]
  exact fun j hj => h j (Finset.mem_range.1 hj)

omit [NeZero n] [FiniteDimensional K L] in
theorem bchGen_dvd {α : L} (hα : IsPrimitiveRoot α n) (b δ : ℕ) :
    bchGen K α b δ ∣ X ^ n - 1 := by
  classical
  rw [bchGen, Finset.lcm_dvd_iff]
  intro j _
  refine minpoly.dvd K _ ?_
  simp only [map_sub, map_pow, aeval_X, map_one]
  rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]

omit [NeZero n] in
theorem natDegree_bchGen_le (α : L) (b δ : ℕ) :
    (bchGen K α b δ).natDegree ≤ (δ - 1) * finrank K L := by
  classical
  rw [bchGen]
  refine (natDegree_lcm_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (finrank K L) fun j _ =>
    minpoly.natDegree_le (A := K) (α ^ (b + j))).trans ?_
  simp

/-- **BCH codes.** For a primitive `n`-th root of unity `α` in an extension `L` of `K`, the cyclic
code generated by `bchGen K α b δ` has dimension at least `n - (δ - 1) [L : K]` and every nonzero
codeword has weight at least `δ`. -/
theorem bch_params [DecidableEq K] {α : L} (hα : IsPrimitiveRoot α n) (b δ : ℕ) :
    n - (δ - 1) * finrank K L ≤ finrank K (gen n (bchGen K α b δ)) ∧
      ∀ c ∈ gen n (bchGen K α b δ), c ≠ 0 → δ ≤ hammingNorm c := by
  refine ⟨?_, fun c hc hne => bch_bound hα b δ (fun j hj => aeval_bchGen α b δ hj) hc hne⟩
  rw [finrank_gen (bchGen_monic α b δ) (bchGen_dvd hα b δ)]
  exact Nat.sub_le_sub_left (natDegree_bchGen_le α b δ) n

end CyclicCode
