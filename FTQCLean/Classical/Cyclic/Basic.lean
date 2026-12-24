/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Cyclic codes

A linear code of length `n` indexed by `ZMod n` is *cyclic* if it is closed under the cyclic
shift `c ↦ (c_{n-1}, c_0, …, c_{n-2})` (`CyclicCode.IsCyclic`).

**Folding.** Words are polynomials modulo `X^n - 1`: the linear map `CyclicCode.fold` sends
`X^j` to the unit word at `j mod n`. It turns multiplication by `X` into the shift
(`CyclicCode.fold_X_mul`), kills exactly the multiples of `X^n - 1`
(`CyclicCode.fold_eq_zero_iff`), and is onto (`CyclicCode.fold_toPoly`).

**Generator polynomials.** For a polynomial `g`, the code `CyclicCode.gen g` consists of the folds
of the multiples of `g`; it is cyclic (`CyclicCode.isCyclic_gen`). Conversely every cyclic code is
`gen g` for a monic divisor `g` of `X^n - 1` (`CyclicCode.exists_gen`), unique among monic
divisors (`CyclicCode.gen_injOn`). For a monic divisor `g`, `gen g` has dimension
`n - deg g` (`CyclicCode.finrank_gen`), with codewords the folds of `g f` for `deg f < n - deg g`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 7.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Ch. 4.
-/

open Polynomial Finset Module

namespace CyclicCode

variable {K : Type*} [Field K] {n : ℕ}

/-- The cyclic shift `c ↦ (c_{n-1}, c_0, …, c_{n-2})`. -/
def shift (c : ZMod n → K) : ZMod n → K := fun i => c (i - 1)

theorem shift_add (c d : ZMod n → K) : shift (c + d) = shift c + shift d := rfl

theorem shift_smul (a : K) (c : ZMod n → K) : shift (a • c) = a • shift c := rfl

theorem shift_single (j : ZMod n) (a : K) : shift (Pi.single j a) = Pi.single (j + 1) a := by
  funext i
  simp only [shift, Pi.single_apply, sub_eq_iff_eq_add]

omit [Field K] in
theorem shift_iterate (k : ℕ) (c : ZMod n → K) : shift^[k] c = fun i => c (i - k) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    simp only [shift]
    congr 1
    push_cast
    ring

omit [Field K] in
theorem shift_iterate_n (c : ZMod n → K) : shift^[n] c = c := by
  rw [shift_iterate]
  simp

/-- A linear code indexed by `ZMod n` is cyclic if it is closed under the cyclic shift. -/
def IsCyclic (C : LinearCode K (ZMod n)) : Prop := ∀ c ∈ C, shift c ∈ C

variable (K n) in
/-- Folding a polynomial modulo `X^n - 1`: `X^j` goes to the unit word at `j mod n`. -/
noncomputable def fold : K[X] →ₗ[K] (ZMod n → K) :=
  Polynomial.lsum fun j => LinearMap.single K (fun _ : ZMod n => K) (j : ZMod n)

theorem fold_monomial (j : ℕ) (a : K) :
    fold K n (monomial j a) = Pi.single (j : ZMod n) a := by
  simp [fold, Polynomial.lsum, sum_monomial_index]

/-- Folding turns multiplication by `X` into the cyclic shift. -/
theorem fold_X_mul (f : K[X]) : fold K n (X * f) = shift (fold K n f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, shift_add]
  | monomial j a =>
    rw [X_mul_monomial, fold_monomial, fold_monomial, shift_single]
    push_cast
    rfl

theorem fold_X_pow_mul (k : ℕ) (f : K[X]) : fold K n (X ^ k * f) = shift^[k] (fold K n f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, fold_X_mul, ih, Function.iterate_succ_apply']

/-- Folding kills the multiples of `X^n - 1`. -/
theorem fold_mul (f : K[X]) : fold K n ((X ^ n - 1) * f) = 0 := by
  rw [sub_mul, one_mul, map_sub, fold_X_pow_mul, shift_iterate_n, sub_self]

/-- Folding is invariant under reduction modulo `X^n - 1`. -/
theorem fold_modByMonic (f : K[X]) : fold K n (f %ₘ (X ^ n - 1)) = fold K n f := by
  conv_rhs => rw [← modByMonic_add_div f (X ^ n - 1)]
  rw [map_add, fold_mul, add_zero]

variable [NeZero n]

variable (K) in
/-- The polynomial `∑ c_i X^i` of degree less than `n`. -/
noncomputable def toPoly (c : ZMod n → K) : K[X] := ∑ i : ZMod n, monomial i.val (c i)

theorem fold_toPoly (c : ZMod n → K) : fold K n (toPoly K c) = c := by
  simp only [toPoly, map_sum, fold_monomial, ZMod.natCast_zmod_val]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem fold_surjective : Function.Surjective (fold K n) := fun c => ⟨toPoly K c, fold_toPoly c⟩

theorem coeff_toPoly (c : ZMod n → K) (j : ℕ) :
    (toPoly K c).coeff j = if j < n then c j else 0 := by
  simp only [toPoly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single (j : ZMod n)]
    · rw [ZMod.val_cast_of_lt hj, ite_eq_left (rfl : j = j)]
    · intro i _ hi
      rw [ite_eq_right_iff]
      intro h
      exact absurd (by rw [← h, ZMod.natCast_zmod_val]) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right_iff]
    intro h
    exact absurd (h ▸ ZMod.val_lt i) hj

/-- A polynomial of degree less than `n` is recovered from its fold. -/
theorem toPoly_fold {r : K[X]} (hr : r.degree < n) : toPoly K (fold K n r) = r := by
  ext j
  rw [coeff_toPoly]
  split_ifs with hj
  · have hsum := as_sum_range' r n (by
      rcases eq_or_ne r 0 with rfl | h0
      · simpa using NeZero.pos n
      · exact (natDegree_lt_iff_degree_lt h0).2 hr)
    rw [hsum, map_sum, Finset.sum_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [fold_monomial, coeff_monomial, Pi.single_apply, Finsupp.single_apply]
    rw [Finset.mem_range] at hi
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, ite_eq_right]
      intro h
      apply hij
      have := congrArg ZMod.val h
      rw [ZMod.val_cast_of_lt hj, ZMod.val_cast_of_lt hi] at this
      exact this.symm
  · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.1 hj))).symm

/-- Folding kills exactly the multiples of `X^n - 1`. -/
theorem fold_eq_zero_iff (f : K[X]) : fold K n f = 0 ↔ X ^ n - 1 ∣ f := by
  have hm : (X ^ n - 1 : K[X]).Monic := by
    exact monic_X_pow_sub_one (NeZero.ne n)
  constructor
  · intro h
    rw [← modByMonic_eq_zero_iff_dvd hm]
    have hdeg : (f %ₘ (X ^ n - 1)).degree < n := by
      have := degree_modByMonic_lt f hm
      have hd : (X ^ n - 1 : K[X]).degree = n := by
        simpa using degree_X_pow_sub_C (NeZero.pos n) (1 : K)
      rwa [hd] at this
    rw [← toPoly_fold hdeg, fold_modByMonic, h]
    simp [toPoly]
  · rintro ⟨g, rfl⟩
    exact fold_mul g

omit [NeZero n] in
theorem shift_iterate_mem {C : LinearCode K (ZMod n)} (hC : IsCyclic C) (k : ℕ)
    {c : ZMod n → K} (hc : c ∈ C) : shift^[k] c ∈ C := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [Function.iterate_succ_apply']; exact hC _ ih

variable (n) in
/-- The cyclic code generated by `g`: the folds of the multiples of `g`. -/
noncomputable def gen (g : K[X]) : LinearCode K (ZMod n) :=
  ((Ideal.span {g}).restrictScalars K).map (fold K n)

omit [NeZero n] in
theorem mem_gen {g : K[X]} {c : ZMod n → K} : c ∈ gen n g ↔ ∃ f, fold K n (g * f) = c := by
  simp only [gen, Submodule.mem_map, Submodule.restrictScalars_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, by rw [mul_comm]⟩
  · rintro ⟨f, rfl⟩
    exact ⟨g * f, ⟨f, mul_comm _ _⟩, rfl⟩

omit [NeZero n] in
/-- The code generated by a polynomial is cyclic. -/
theorem isCyclic_gen (g : K[X]) : IsCyclic (gen n g) := by
  intro c hc
  obtain ⟨f, rfl⟩ := mem_gen.1 hc
  exact mem_gen.2 ⟨X * f, by rw [← fold_X_mul, mul_left_comm]⟩

/-- For a divisor `g` of `X^n - 1`, the fold of `f` lies in `gen g` exactly when `g ∣ f`. -/
theorem fold_mem_gen_iff {g : K[X]} (hg : g ∣ X ^ n - 1) (f : K[X]) :
    fold K n f ∈ gen n g ↔ g ∣ f := by
  rw [mem_gen]
  constructor
  · rintro ⟨q, hq⟩
    have h1 : fold K n (f - g * q) = 0 := by rw [map_sub, hq, sub_self]
    have h2 : g ∣ f - g * q := hg.trans ((fold_eq_zero_iff _).1 h1)
    have : f = (f - g * q) + g * q := by ring
    rw [this]
    exact dvd_add h2 (dvd_mul_right g q)
  · rintro ⟨q, rfl⟩
    exact ⟨q, rfl⟩

/-- The polynomials whose fold lies in a cyclic code form an ideal. -/
def toIdeal (C : LinearCode K (ZMod n)) (hC : IsCyclic C) : Ideal K[X] where
  carrier := {f | fold K n f ∈ C}
  add_mem' := by
    intro a b ha hb
    change fold K n (a + b) ∈ C
    rw [map_add]
    exact C.add_mem ha hb
  zero_mem' := by
    change fold K n 0 ∈ C
    rw [map_zero]
    exact C.zero_mem
  smul_mem' := by
    intro p f hf
    change fold K n f ∈ C at hf
    change fold K n (p * f) ∈ C
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_mul, map_add]
      exact C.add_mem hp hq
    | monomial j a =>
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, C_mul', map_smul, fold_X_pow_mul]
      exact C.smul_mem a (shift_iterate_mem hC j hf)

/-- **Every cyclic code has a generator polynomial**: a monic divisor `g` of `X^n - 1` with
`C = gen g`. -/
theorem exists_gen {C : LinearCode K (ZMod n)} (hC : IsCyclic C) :
    ∃ g : K[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ C = gen n g := by
  classical
  set I := toIdeal C hC
  have hXn : (X ^ n - 1 : K[X]) ≠ 0 := (monic_X_pow_sub_one (NeZero.ne n)).ne_zero
  have hmem : X ^ n - 1 ∈ I := by
    change fold K n _ ∈ C
    rw [show (X ^ n - 1 : K[X]) = (X ^ n - 1) * 1 by ring, fold_mul]
    exact C.zero_mem
  obtain ⟨g0, hg0⟩ := (IsPrincipalIdealRing.principal I).principal
  have hg0ne : g0 ≠ 0 := by
    rintro rfl
    rw [hg0, Submodule.span_singleton_eq_bot.2 rfl] at hmem
    exact hXn hmem
  have hI : I = Ideal.span {normalize g0} := by
    rw [hg0]
    exact Ideal.span_singleton_eq_span_singleton.2 (normalize_associated g0).symm
  refine ⟨normalize g0, monic_normalize hg0ne, ?_, ?_⟩
  · rw [hI] at hmem
    exact Ideal.mem_span_singleton.1 hmem
  · ext c
    rw [mem_gen]
    constructor
    · intro hc
      have : toPoly K c ∈ I := by
        change fold K n _ ∈ C
        rwa [fold_toPoly]
      rw [hI, Ideal.mem_span_singleton] at this
      obtain ⟨f, hf⟩ := this
      exact ⟨f, by rw [← hf, fold_toPoly]⟩
    · rintro ⟨f, rfl⟩
      have : normalize g0 * f ∈ I := by
        rw [hI]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      exact this

omit [NeZero n] in
theorem natDegree_X_pow_sub_one : (X ^ n - 1 : K[X]).natDegree = n := by
  simpa using natDegree_X_pow_sub_C (n := n) (a := (1 : K))

/-- **Dimension of a cyclic code**: for a monic divisor `g` of `X^n - 1`, the code `gen g` has
dimension `n - deg g`. -/
theorem finrank_gen {g : K[X]} (hg : g.Monic) (hdvd : g ∣ X ^ n - 1) :
    finrank K (gen n g) = n - g.natDegree := by
  obtain ⟨h, hh⟩ := hdvd
  have hXm : (X ^ n - 1 : K[X]).Monic := monic_X_pow_sub_one (NeZero.ne n)
  have hhm : h.Monic := hg.of_mul_monic_left (hh ▸ hXm)
  have hdeg : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul hg.ne_zero hhm.ne_zero, ← hh, natDegree_X_pow_sub_one]
  set m := n - g.natDegree with hm_def
  have hm : h.natDegree = m := by omega
  let ψ : degreeLT K m →ₗ[K] (ZMod n → K) :=
    (fold K n).comp ((LinearMap.mulLeft K g).comp (degreeLT K m).subtype)
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    change fold K n (g * (f : K[X])) = 0 at hf
    have h1 := (fold_eq_zero_iff _).1 hf
    by_contra hne
    have hf0 : (f : K[X]) ≠ 0 := fun h => hne (Subtype.ext h)
    have hdf : (f : K[X]).natDegree < m :=
      (natDegree_lt_iff_degree_lt hf0).2 (mem_degreeLT.1 f.property)
    have hgf : (g * f).natDegree < n := by
      rw [natDegree_mul hg.ne_zero hf0]
      omega
    have := natDegree_le_of_dvd h1 (mul_ne_zero hg.ne_zero hf0)
    rw [natDegree_X_pow_sub_one] at this
    omega
  have hrange : LinearMap.range ψ = gen n g := by
    ext c
    rw [LinearMap.mem_range, mem_gen]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      refine ⟨⟨f %ₘ h, ?_⟩, ?_⟩
      · rw [mem_degreeLT, ← hm, ← degree_eq_natDegree hhm.ne_zero]
        exact degree_modByMonic_lt f hhm
      · change fold K n (g * (f %ₘ h)) = fold K n (g * f)
        conv_rhs => rw [← modByMonic_add_div f h]
        rw [mul_add, map_add, ← mul_assoc, ← hh, fold_mul, add_zero]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv K m).finrank_eq,
    finrank_fin_fun]

/-- **Uniqueness of the generator polynomial**: distinct monic divisors of `X^n - 1` generate
distinct cyclic codes. -/
theorem gen_injOn : Set.InjOn (gen n) {g : K[X] | g.Monic ∧ g ∣ X ^ n - 1} := by
  rintro g ⟨hg, hgd⟩ g' ⟨hg', hgd'⟩ h
  have h1 : g ∣ g' := by
    rw [← fold_mem_gen_iff hgd, h, fold_mem_gen_iff hgd']
  have h2 : g' ∣ g := by
    rw [← fold_mem_gen_iff hgd', ← h, fold_mem_gen_iff hgd]
  exact eq_of_monic_of_associated hg hg' (associated_of_dvd_dvd h1 h2)

end CyclicCode
