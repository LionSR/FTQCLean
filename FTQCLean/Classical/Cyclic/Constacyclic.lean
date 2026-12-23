/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.BCHBound

/-!
# Constacyclic codes

Fix `λ ∈ K`. A linear code of length `n` indexed by `ZMod n` is *`λ`-constacyclic* if it is closed
under the twisted shift `c ↦ (λ c_{n-1}, c_0, …, c_{n-2})` (`ConstacyclicCode.IsConstacyclic`).
For `λ = 1` these are the cyclic codes, for `λ = -1` the negacyclic codes.

**Folding.** Words are polynomials modulo `X^n - λ`: `ConstacyclicCode.cfold λ f` lists the
coefficients of `f mod (X^n - λ)`. It turns multiplication by `X` into the twisted shift
(`ConstacyclicCode.cfold_X_mul`), kills exactly the multiples of `X^n - λ`
(`ConstacyclicCode.cfold_eq_zero_iff`) and is inverted by `CyclicCode.toPoly`
(`ConstacyclicCode.cfold_toPoly`).

**Generator polynomials.** The code `ConstacyclicCode.gen λ g` consists of the folds of the
multiples of `g`. It is constacyclic (`ConstacyclicCode.isConstacyclic_gen`) and, for a monic
divisor `g` of `X^n - λ`, has dimension `n - deg g` (`ConstacyclicCode.finrank_gen`).

**Roots and the BCH bound.** Codewords vanish at every common root of `g` and `X^n - λ`
(`ConstacyclicCode.aeval_toPoly_eq_zero`). If `λ ≠ 0`, `β^n = λ` and `α` is a primitive `n`-th root
of unity, the roots of `X^n - λ` are the `β α^i`; if `g` vanishes at `β α^b, …, β α^{b+δ-2}` then
every nonzero codeword has weight at least `δ` (`ConstacyclicCode.bch_bound`). The weights
`c_i β^i α^{b i}` reduce this to the power-sum lemma behind the cyclic BCH bound.

## References

* E. R. Berlekamp, *Algebraic Coding Theory*, McGraw-Hill (1968), Ch. 8.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, §4.4 and Exercise 266.
* G. K. Bakshi and M. Raka, *A class of constacyclic codes over a finite field*, Finite Fields
  Appl. 18 (2012).
-/

open Polynomial Finset Module

namespace ConstacyclicCode

open CyclicCode (toPoly coeff_toPoly)

variable {K : Type*} [Field K] {n : ℕ}

/-- The twisted shift `c ↦ (λ c_{n-1}, c_0, …, c_{n-2})`. -/
def cshift (lam : K) (c : ZMod n → K) : ZMod n → K :=
  fun i => if i.val = 0 then lam * c (i - 1) else c (i - 1)

/-- A code is `λ`-constacyclic if it is closed under the twisted shift. -/
def IsConstacyclic (lam : K) (C : LinearCode K (ZMod n)) : Prop := ∀ c ∈ C, cshift lam c ∈ C

variable (n) in
/-- The modulus `X^n - λ`. -/
noncomputable abbrev modulus (lam : K) : K[X] := X ^ n - C lam

private theorem ite_neg' {α : Type*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

private theorem ite_pos' {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

variable [NeZero n]

theorem monic_modulus (lam : K) : (modulus n lam).Monic :=
  monic_X_pow_sub_C lam (NeZero.ne n)

omit [NeZero n] in
theorem natDegree_modulus (lam : K) : (modulus n lam).natDegree = n := natDegree_X_pow_sub_C lam

theorem degree_modulus (lam : K) : (modulus n lam).degree = n := by
  rw [degree_eq_natDegree (monic_modulus lam).ne_zero, natDegree_modulus]

/-- If `deg r < n` and `X^n - λ ∣ f - r`, then `r` is the remainder of `f`. -/
theorem modByMonic_eq_of_dvd {lam : K} {f r : K[X]} (hr : r.degree < n)
    (h : modulus n lam ∣ f - r) : f %ₘ modulus n lam = r := by
  have hm := monic_modulus (n := n) lam
  rw [← sub_eq_zero]
  refine eq_zero_of_dvd_of_degree_lt (p := modulus n lam) ?_ ?_
  · have h1 := dvd_modByMonic_sub f (modulus n lam)
    have : f %ₘ modulus n lam - r = (f %ₘ modulus n lam - f) + (f - r) := by ring
    rw [this]
    exact dvd_add h1 h
  · rw [degree_modulus]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ hr)
    rw [← degree_modulus lam]
    exact degree_modByMonic_lt f hm

variable (n) in
/-- Folding modulo `X^n - λ`: the coefficients of `f mod (X^n - λ)`. -/
noncomputable def cfold (lam : K) : K[X] →ₗ[K] (ZMod n → K) :=
  (LinearMap.pi fun i : ZMod n => lcoeff K i.val).comp (modByMonicHom (modulus n lam))

omit [NeZero n] in
theorem cfold_apply (lam : K) (f : K[X]) (i : ZMod n) :
    cfold n lam f i = (f %ₘ modulus n lam).coeff i.val := rfl

theorem degree_toPoly_lt (c : ZMod n → K) : (toPoly K c).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_toPoly, ite_neg' (by omega)]

/-- The polynomial of a fold is the remainder modulo `X^n - λ`. -/
theorem toPoly_cfold (lam : K) (f : K[X]) : toPoly K (cfold n lam f) = f %ₘ modulus n lam := by
  ext j
  rw [coeff_toPoly]
  split_ifs with hj
  · rw [cfold_apply, ZMod.val_cast_of_lt hj]
  · refine (coeff_eq_zero_of_degree_lt ?_).symm
    refine (degree_modByMonic_lt f (monic_modulus lam)).trans_le ?_
    rw [degree_modulus]
    exact_mod_cast not_lt.1 hj

theorem cfold_toPoly (lam : K) (c : ZMod n → K) : cfold n lam (toPoly K c) = c := by
  funext i
  rw [cfold_apply, (modByMonic_eq_self_iff (monic_modulus lam)).2
    (by rw [degree_modulus]; exact degree_toPoly_lt c), coeff_toPoly, ite_pos' (ZMod.val_lt i),
    ZMod.natCast_zmod_val]

theorem cfold_surjective (lam : K) : Function.Surjective (cfold n lam) :=
  fun c => ⟨toPoly K c, cfold_toPoly lam c⟩

/-- Folding kills exactly the multiples of `X^n - λ`. -/
theorem cfold_eq_zero_iff (lam : K) (f : K[X]) : cfold n lam f = 0 ↔ modulus n lam ∣ f := by
  rw [← modByMonic_eq_zero_iff_dvd (monic_modulus lam), ← toPoly_cfold]
  constructor
  · intro h
    rw [h]
    simp [toPoly]
  · intro h
    rw [← cfold_toPoly lam (cfold n lam f), h, map_zero]

theorem cfold_mul (lam : K) (f : K[X]) : cfold n lam (modulus n lam * f) = 0 :=
  (cfold_eq_zero_iff lam _).2 (dvd_mul_right _ _)

/-- **Multiplication by `X` is the twisted shift.** -/
theorem cfold_X_mul (lam : K) (f : K[X]) : cfold n lam (X * f) = cshift lam (cfold n lam f) := by
  set r := f %ₘ modulus n lam
  set a := r.coeff (n - 1)
  have hr : r.degree < n := by
    rw [← degree_modulus lam]
    exact degree_modByMonic_lt f (monic_modulus lam)
  have key : (X * f) %ₘ modulus n lam = X * r - C a * modulus n lam := by
    refine modByMonic_eq_of_dvd ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro j hj
      have hj : n ≤ j := by exact_mod_cast hj
      have hn := NeZero.pos n
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_C,
        ite_neg' (Nat.succ_ne_zero j'), sub_zero]
      rcases eq_or_lt_of_le hj with h | h
      · rw [ite_pos' h.symm, mul_one, show j' = n - 1 by omega, sub_self]
      · rw [ite_neg' (by omega), mul_zero, sub_zero]
        exact coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast (by omega : n ≤ j')))
    · have : X * f - (X * r - C a * modulus n lam) =
          modulus n lam * (X * (f /ₘ modulus n lam) + C a) := by
        have h : r + modulus n lam * (f /ₘ modulus n lam) = f := modByMonic_add_div f _
        linear_combination (-X) * h
      rw [this]
      exact dvd_mul_right _ _
  have hn := NeZero.pos n
  funext i
  rw [cfold_apply, key, cshift]
  simp only [cfold_apply]
  rcases hk : i.val with _ | k
  · rw [ite_pos' rfl, coeff_sub, coeff_X_mul_zero, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_C,
      ite_neg' (NeZero.ne n).symm, ite_pos' rfl]
    have hi : i = 0 := (ZMod.val_eq_zero i).1 hk
    have hi1 : i - 1 = ((n - 1 : ℕ) : ZMod n) := by
      rw [hi, zero_sub, Nat.cast_sub hn, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hi1, ZMod.val_cast_of_lt (by omega)]
    ring
  · rw [ite_neg' (Nat.succ_ne_zero k), coeff_sub, coeff_X_mul, coeff_C_mul, coeff_sub, coeff_X_pow,
      coeff_C, ite_neg' (by have := ZMod.val_lt i; omega), ite_neg' (Nat.succ_ne_zero k)]
    have hi : i - 1 = ((k : ℕ) : ZMod n) := by
      rw [← ZMod.natCast_zmod_val i, hk]
      push_cast
      ring
    rw [hi, ZMod.val_cast_of_lt (by have := ZMod.val_lt i; omega)]
    ring

theorem cfold_X_pow_mul (lam : K) (k : ℕ) (f : K[X]) :
    cfold n lam (X ^ k * f) = (cshift lam)^[k] (cfold n lam f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, cfold_X_mul, ih, Function.iterate_succ_apply']

/-! ### Generator polynomials -/

variable (n) in
/-- The constacyclic code generated by `g`: folds of the multiples of `g`. -/
noncomputable def gen (lam : K) (g : K[X]) : LinearCode K (ZMod n) :=
  LinearMap.range ((cfold n lam).comp (LinearMap.mulLeft K g))

omit [NeZero n] in
theorem mem_gen {lam : K} {g : K[X]} {c : ZMod n → K} :
    c ∈ gen n lam g ↔ ∃ f, cfold n lam (g * f) = c := by
  simp [gen]

/-- Generated codes are constacyclic. -/
theorem isConstacyclic_gen (lam : K) (g : K[X]) : IsConstacyclic lam (gen n lam g) := by
  intro c hc
  obtain ⟨f, rfl⟩ := mem_gen.1 hc
  refine mem_gen.2 ⟨X * f, ?_⟩
  rw [← cfold_X_mul, mul_left_comm]

/-- For a divisor `g` of `X^n - λ`, a fold lies in `gen g` iff `g` divides the polynomial. -/
theorem cfold_mem_gen_iff {lam : K} {g : K[X]} (hg : g ∣ modulus n lam) (f : K[X]) :
    cfold n lam f ∈ gen n lam g ↔ g ∣ f := by
  constructor
  · intro h
    obtain ⟨f', hf'⟩ := mem_gen.1 h
    have : cfold n lam (f - g * f') = 0 := by rw [map_sub, hf', sub_self]
    have h2 := (cfold_eq_zero_iff lam _).1 this
    have h3 : g ∣ f - g * f' := hg.trans h2
    have := dvd_add h3 (dvd_mul_right g f')
    rwa [sub_add_cancel] at this
  · rintro ⟨f', rfl⟩
    exact mem_gen.2 ⟨f', rfl⟩

/-- **Dimension of a constacyclic code**: for a monic divisor `g` of `X^n - λ`, the code
`gen g` has dimension `n - deg g`. -/
theorem finrank_gen {lam : K} {g : K[X]} (hg : g.Monic) (hdvd : g ∣ modulus n lam) :
    finrank K (gen n lam g) = n - g.natDegree := by
  obtain ⟨h, hh⟩ := hdvd
  have hXm := monic_modulus (n := n) lam
  have hhm : h.Monic := hg.of_mul_monic_left (hh ▸ hXm)
  have hdeg : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul hg.ne_zero hhm.ne_zero, ← hh, natDegree_modulus]
  set m := n - g.natDegree with hm_def
  have hm : h.natDegree = m := by omega
  let ψ : degreeLT K m →ₗ[K] (ZMod n → K) :=
    (cfold n lam).comp ((LinearMap.mulLeft K g).comp (degreeLT K m).subtype)
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    change cfold n lam (g * (f : K[X])) = 0 at hf
    have h1 := (cfold_eq_zero_iff lam _).1 hf
    by_contra hne
    have hf0 : (f : K[X]) ≠ 0 := fun h => hne (Subtype.ext h)
    have hdf : (f : K[X]).natDegree < m :=
      (natDegree_lt_iff_degree_lt hf0).2 (mem_degreeLT.1 f.property)
    have hgf : (g * f).natDegree < n := by
      rw [natDegree_mul hg.ne_zero hf0]
      omega
    have := natDegree_le_of_dvd h1 (mul_ne_zero hg.ne_zero hf0)
    rw [natDegree_modulus] at this
    omega
  have hrange : LinearMap.range ψ = gen n lam g := by
    ext c
    rw [LinearMap.mem_range, mem_gen]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      refine ⟨⟨f %ₘ h, ?_⟩, ?_⟩
      · rw [mem_degreeLT, ← hm, ← degree_eq_natDegree hhm.ne_zero]
        exact degree_modByMonic_lt f hhm
      · change cfold n lam (g * (f %ₘ h)) = cfold n lam (g * f)
        conv_rhs => rw [← modByMonic_add_div f h]
        rw [mul_add, map_add, ← mul_assoc, ← hh, cfold_mul, add_zero]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv K m).finrank_eq,
    finrank_fin_fun]

/-! ### Roots and the BCH bound -/

variable {L : Type*} [Field L] [Algebra K L]

/-- **Roots of codewords.** A codeword of `gen g` vanishes at every common root of `g` and
`X^n - λ`. -/
theorem aeval_toPoly_eq_zero {lam : K} {g : K[X]} {c : ZMod n → K} (hc : c ∈ gen n lam g)
    {β : L} (hβn : β ^ n = algebraMap K L lam) (hβ : aeval β g = 0) :
    aeval β (toPoly K c) = 0 := by
  obtain ⟨f, rfl⟩ := mem_gen.1 hc
  rw [toPoly_cfold]
  have h := modByMonic_add_div (g * f) (modulus n lam)
  have h2 : aeval β (modulus n lam) = 0 := by simp [hβn]
  have h3 := congrArg (aeval β) h
  rw [map_add, map_mul, h2, zero_mul, add_zero, map_mul, hβ, zero_mul] at h3
  exact h3

/-- **The constacyclic BCH bound.** Let `λ ≠ 0`, `β^n = λ` and `α` a primitive `n`-th root of
unity. If `g` vanishes at `β α^b, …, β α^{b + δ - 2}`, every nonzero codeword of `gen g` has
weight at least `δ`. -/
theorem bch_bound [DecidableEq K] {lam : K} (hlam : lam ≠ 0) {α β : L}
    (hα : IsPrimitiveRoot α n) (hβ : β ^ n = algebraMap K L lam) {g : K[X]} (b δ : ℕ)
    (hroots : ∀ j < δ - 1, aeval (β * α ^ (b + j)) g = 0) {c : ZMod n → K}
    (hc : c ∈ gen n lam g) (hne : c ≠ 0) : δ ≤ hammingNorm c := by
  classical
  by_contra hlt
  push Not at hlt
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n), eq_comm, map_eq_zero] at hβ
    exact hlam hβ
  set w : ZMod n → L := fun i => algebraMap K L (c i) * β ^ i.val * (α ^ i.val) ^ b
  have hinj : Function.Injective fun i : ZMod n => α ^ i.val := by
    intro i i' h
    exact ZMod.val_injective n (hα.pow_inj (ZMod.val_lt i) (ZMod.val_lt i') h)
  have hsum : ∀ j < δ - 1, ∑ i, w i * (α ^ i.val) ^ j = 0 := by
    intro j hj
    have hβn : (β * α ^ (b + j)) ^ n = algebraMap K L lam := by
      rw [mul_pow, ← pow_mul, mul_comm (b + j), pow_mul, hα.pow_eq_one, one_pow, mul_one, hβ]
    have h := aeval_toPoly_eq_zero hc hβn (hroots j hj)
    rw [CyclicCode.aeval_toPoly] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, mul_assoc, ← pow_add]
    ring_nf
  have hw : #{i | w i ≠ 0} ≤ δ - 1 := by
    have : ({i | w i ≠ 0} : Finset (ZMod n)) = ({i | c i ≠ 0} : Finset (ZMod n)) := by
      ext i
      simp [w, hα0, hβ0]
    rw [this]
    change hammingNorm c ≤ δ - 1
    omega
  have hw0 := CyclicCode.eq_zero_of_sum_pow hinj hsum hw
  apply hne
  funext i
  have := congrFun hw0 i
  simp only [w, Pi.zero_apply, mul_eq_zero, map_eq_zero, pow_eq_zero_iff', hα0, hβ0, ne_eq,
    false_and, or_false] at this
  exact this

end ConstacyclicCode
