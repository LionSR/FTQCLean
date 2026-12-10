/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumConstacyclic
import FTQCLean.Stabilizer.FieldSingleton
import FTQCLean.Classical.Cyclic.QuantumRS
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Quantum MDS codes of length `q² + 1` from negacyclic codes

Let `q = 4r + 1` be a prime power and `n = q² + 1`. Over `GF(q²)` consider negacyclic codes
(`λ = -1`) of length `n`. With `ω` a primitive `2n`-th root of unity, the roots of `X^n + 1` are the
odd powers `ω^{1 + 2k}`. Take the defining set of `2m + 1` consecutive indices centred at
`k₀ = (q² - 1)/4`, so that the exponents are `n/2 + 2(j - m)` for `0 ≤ j ≤ 2m`.

* It is closed under `ζ ↦ ζ^{q²}`, which sends the exponent `e` to `n - e` modulo `2n`.
* It is disjoint from its image under `ζ ↦ ζ^{-q}` as long as `m ≤ (q - 1)/2`: the image exponents
  differ from the defining exponents by `n/2 + q (j - m) + (j' - m)`, which lies strictly between
  `0` and `n` modulo `n`.

The constacyclic Hermitian construction then gives quantum MDS codes
`[[q² + 1, q² + 3 - 2d, d]]_q` for all even `d ≤ q + 1`
(`ConstacyclicCode.Quantum.exists_mds_sq_add_one`). Length `q² + 1` is the largest length for
which quantum MDS codes of distance above `2` are conjectured to exist.

**Length `q + 1`.** For odd `q` the roots of `X^{q+1} + 1` lie in `GF(q²)` itself, every defining
set is Frobenius-closed and `ζ ↦ ζ^{-q}` shifts indices by `(q + 1)/2`. Any `m ≤ (q - 1)/2`
consecutive indices give `[[q + 1, q + 1 - 2m, m + 1]]_q`
(`ConstacyclicCode.Quantum.exists_mds_add_one`).

## References

* X. Kai and S. Zhu, *New quantum MDS codes from negacyclic codes*, IEEE Trans. Inf. Theory 59
  (2013), Theorem 4.
* G. G. La Guardia, *New quantum MDS codes*, IEEE Trans. Inf. Theory 57 (2011).
-/

open Polynomial Finset Module

namespace ConstacyclicCode.Quantum

variable {M : Type*} [Field M]

theorem pow_eq_pow_of_dvd {ω : M} {N : ℕ} (hω : IsPrimitiveRoot ω N) {a b : ℕ}
    (h : (N : ℤ) ∣ (a : ℤ) - b) : ω ^ a = ω ^ b := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Nat.cast_zero, zero_dvd_iff, sub_eq_zero, Nat.cast_inj] at h
    rw [h]
  have hω0 : ω ≠ 0 := hω.ne_zero hN
  have h1 : ω ^ ((a : ℤ) - b) = 1 := (hω.zpow_eq_one_iff_dvd _).2 h
  rw [← zpow_natCast, ← zpow_natCast, show (a : ℤ) = (a - b) + b by ring, zpow_add₀ hω0, h1,
    one_mul]

/-- The integer heart of the disjointness argument: `n/2 + q u + v` is not divisible by `n`
when `|u|, |v| ≤ m ≤ 2r`. -/
theorem not_dvd_aux {r m j j' : ℕ} (hm : m ≤ 2 * r) (hj : j ≤ 2 * m) (hj' : j' ≤ 2 * m)
    (hmb : m ≤ 4 * r ^ 2 + 2 * r) :
    ¬ ((4 * r + 1) ^ 2 + 1) ∣ (2 * r + 1 + (4 * r + 1) * (4 * r ^ 2 + 2 * r - m + j) +
      (4 * r ^ 2 + 2 * r - m + j')) := by
  rintro ⟨t, ht⟩
  have hT : ((2 * r + 1 + (4 * r + 1) * (4 * r ^ 2 + 2 * r - m + j) +
      (4 * r ^ 2 + 2 * r - m + j') : ℕ) : ℤ) = ((4 * r + 1) ^ 2 + 1 : ℕ) * (t : ℤ) := by
    rw [ht]
    push_cast
    ring
  push_cast [Nat.cast_sub hmb] at hT
  set X : ℤ := t - r
  set V : ℤ := 8 * r ^ 2 + 4 * r + 1 + (4 * r + 1) * ((j : ℤ) - m) + ((j' : ℤ) - m)
  have key : (((4 * r + 1) ^ 2 + 1 : ℕ) : ℤ) * X = V := by
    push_cast
    simp only [X, V]
    linear_combination (-1 : ℤ) * hT
  have hm' : (m : ℤ) ≤ 2 * r := by exact_mod_cast hm
  have hj1 : (0 : ℤ) ≤ j := by positivity
  have hj2 : (j : ℤ) ≤ 2 * m := by exact_mod_cast hj
  have hj'1 : (0 : ℤ) ≤ j' := by positivity
  have hj'2 : (j' : ℤ) ≤ 2 * m := by exact_mod_cast hj'
  have hr : (0 : ℤ) ≤ r := by positivity
  have p1 : 0 ≤ (4 * (r : ℤ) + 1) * j := by positivity
  have p2 : 0 ≤ (4 * (r : ℤ) + 1) * (2 * m - j) := mul_nonneg (by positivity) (by linarith)
  have p3 : 0 ≤ (4 * (r : ℤ) + 2) * (2 * r - m) := mul_nonneg (by positivity) (by linarith)
  have hV1 : 1 ≤ V := by simp only [V]; nlinarith
  have hV2 : V ≤ 16 * r ^ 2 + 8 * r + 1 := by simp only [V]; nlinarith
  push_cast at key
  rcases le_or_gt X 0 with hX | hX
  · have : ((4 * (r : ℤ) + 1) ^ 2 + 1) * X ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hX
    linarith
  · have : ((4 * (r : ℤ) + 1) ^ 2 + 1) * 1 ≤ ((4 * (r : ℤ) + 1) ^ 2 + 1) * X :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]
  [Finite M] [Algebra L M] [Algebra K M]

/-- **Quantum MDS codes of length `q² + 1`**, given a field `M ⊇ GF(q²)` with a primitive
`2(q² + 1)`-th root of unity: for `q = 4r + 1` and `m ≤ 2r` there is a
`[[q² + 1, q² - 1 - 4m, ≥ 2m + 2]]_q` code. -/
theorem exists_fieldStabCode_sq_add_one {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hp : Odd p) [DecidableEq K] (hL : finrank K L = 2) {r : ℕ}
    (hq : Fintype.card K = 4 * r + 1) {ω : M}
    (hω : IsPrimitiveRoot ω (2 * (Fintype.card K ^ 2 + 1))) {m : ℕ} (hm : m ≤ 2 * r) :
    ∃ (S : FieldStabCode p K (ZMod (Fintype.card K ^ 2 + 1))) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * (2 * m + 1) = Fintype.card K ^ 2 + 1 ∧ S.DistGE (2 * m + 2) := by
  classical
  cases nonempty_fintype L
  set q := Fintype.card K with hq_def
  set n := q ^ 2 + 1 with hn_def
  have hn : n = (4 * r + 1) ^ 2 + 1 := by rw [hn_def, hq]
  have hQ : Fintype.card L = q ^ 2 := ReedSolomon.card_eq_sq hL
  have hα : IsPrimitiveRoot (ω ^ 2) n := hω.pow (by positivity) (by ring)
  -- `ω^n = -1`
  have hωn : ω ^ n = algebraMap L M (-1) := by
    have h1 : ω ^ n * ω ^ n = 1 := by rw [← pow_add, ← two_mul, hω.pow_eq_one]
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd h (hω.pow_ne_one_of_pos_of_lt (by positivity) (by omega))
    · rw [h, map_neg, map_one]
  have hs : ω ^ (q + 1) = (ω ^ 2) ^ (2 * r + 1) := by
    rw [← pow_mul, hq]
    ring_nf
  have hmb : m ≤ 4 * r ^ 2 + 2 * r := by nlinarith
  set b := 4 * r ^ 2 + 2 * r - m with hb
  have hbn : ∀ j ≤ 2 * m, b + j < n := by
    intro j hj
    have hbm : b + m = 4 * r ^ 2 + 2 * r := by omega
    rw [hn]
    nlinarith
  set Z : Finset (ZMod n) := (range (2 * m + 1)).image fun j => ((b + j : ℕ) : ZMod n)
  have hval : ∀ j ≤ 2 * m, ((b + j : ℕ) : ZMod n).val = b + j :=
    fun j hj => ZMod.val_cast_of_lt (hbn j hj)
  have hcard : #Z = 2 * m + 1 := by
    rw [card_image_of_injOn, card_range]
    intro j hj j' hj' h
    have h1 := hval j (by simp at hj; omega)
    have h2 := hval j' (by simp at hj'; omega)
    simp only at h
    rw [h] at h1
    omega
  have hzeta : ∀ j ≤ 2 * m,
      zeta (ω ^ 2) ω ((b + j : ℕ) : ZMod n) = ω ^ (1 + 2 * (b + j)) := by
    intro j hj
    rw [zeta, hval j hj, ← pow_mul, ← pow_succ']
    ring_nf
  have hmemZ : ∀ k ∈ Z, ∃ j ≤ 2 * m, k = ((b + j : ℕ) : ZMod n) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    exact ⟨j, by simp at hj; omega, rfl⟩
  have hjZ : ∀ j ≤ 2 * m, ((b + j : ℕ) : ZMod n) ∈ Z :=
    fun j hj => mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩
  have hfrob : ∀ k ∈ Z, ∃ k' ∈ Z,
      zeta (ω ^ 2) ω k' = zeta (ω ^ 2) ω k ^ Fintype.card L := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := hmemZ k hk
    refine ⟨((b + (2 * m - j) : ℕ) : ZMod n), hjZ _ (by omega), ?_⟩
    rw [hzeta _ (by omega), hzeta j hj, hQ, ← pow_mul]
    refine pow_eq_pow_of_dvd hω ⟨-(4 * r ^ 2 + 2 * r) - ((j : ℤ) - m), ?_⟩
    rw [hn, hb, hq]
    push_cast [Nat.cast_sub hmb, Nat.cast_sub hj]
    ring
  have hdisj : ∀ k ∈ Z, -((2 * r + 1 : ℕ) : ZMod n) - (q : ZMod n) * k ∉ Z := by
    intro k hk hk'
    obtain ⟨j, hj, rfl⟩ := hmemZ k hk
    obtain ⟨j', hj', h⟩ := hmemZ _ hk'
    apply not_dvd_aux hm hj hj' hmb
    rw [← hn, ← ZMod.natCast_eq_zero_iff]
    rw [hq, hb] at h
    push_cast at h ⊢
    linear_combination -h
  have hcons : ∀ j < 2 * m + 2 - 1, ((b + j : ℕ) : ZMod n) ∈ Z :=
    fun j hj => hjZ j (by omega)
  obtain ⟨S, hS, h1, h2⟩ := exists_fieldStabCode (M := M) (L := L) hp hL (lam := -1)
    (neg_ne_zero.2 one_ne_zero) hα hωn hs Z hfrob hdisj hcons
  exact ⟨S, hS, by rw [← hcard]; exact h1, h2⟩

omit [Finite M] [Algebra L M] [Algebra K M] in
/-- **Quantum MDS codes `[[q² + 1, q² + 3 - 2d, d]]_q`** for `q ≡ 1 (mod 4)` and every even
`d = 2m + 2 ≤ q + 1`. The splitting field is the cyclotomic field of order `2(q² + 1)` over
`GF(q²)`. -/
theorem exists_mds_sq_add_one {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hp : Odd p) [DecidableEq K] (hL : finrank K L = 2) {r : ℕ}
    (hq : Fintype.card K = 4 * r + 1) {m : ℕ} (hm : m ≤ 2 * r) :
    ∃ (S : FieldStabCode p K (ZMod (Fintype.card K ^ 2 + 1))) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * (2 * m + 1) = Fintype.card K ^ 2 + 1 ∧
        S.distance = 2 * m + 2 := by
  set q := Fintype.card K
  set N := 2 * (q ^ 2 + 1)
  have hK2 : (2 : K) ≠ 0 := by
    intro h2
    have h0 : ((q : ℕ) : K) = 0 := FiniteField.cast_card_eq_zero K
    rw [hq] at h0
    push_cast at h0
    have : (4 * (r : K) + 1) = 2 * (2 * r) + 1 := by ring
    rw [this, h2, zero_mul, zero_add] at h0
    exact one_ne_zero h0
  have hNK : ((N : ℕ) : K) ≠ 0 := by
    have h0 : ((q : ℕ) : K) = 0 := FiniteField.cast_card_eq_zero K
    simp only [N]
    push_cast
    rw [h0]
    simpa using hK2
  have : NeZero ((N : ℕ) : L) :=
    ⟨by rw [← map_natCast (algebraMap K L)]; exact (_root_.map_ne_zero _).2 hNK⟩
  have : NeZero N := ⟨by positivity⟩
  let M := CyclotomicField N L
  have : FiniteDimensional L M := IsCyclotomicExtension.finiteDimensional {N} L M
  have : Finite M := Module.finite_of_finite L
  obtain ⟨S, hS, h1, h2⟩ := exists_fieldStabCode_sq_add_one (M := M) hp hL hq
    (IsCyclotomicExtension.zeta_spec N L M) hm
  refine ⟨S, hS, h1, ?_⟩
  change S.numLogicalF hS + 2 * (2 * m + 1) = q ^ 2 + 1 at h1
  have hr : 1 ≤ r := by
    have := Fintype.one_lt_card (α := K)
    omega
  have hn : 4 * m + 3 ≤ q ^ 2 + 1 := by
    rw [hq]
    nlinarith
  exact_mod_cast S.distance_eq_of_mds hS (d := 2 * m + 2) (by omega)
    (by rw [ZMod.card]; change _ = q ^ 2 + 1 + 2; omega) h2

/-! ### Length `q + 1` -/

omit [Finite M] [Algebra L M] [Algebra K M] in
/-- **Quantum MDS codes `[[q + 1, q + 1 - 2m, m + 1]]_q`** for odd `q` and `m ≤ (q - 1)/2`, from
negacyclic codes of length `q + 1` over `GF(q²)`. Here all roots of `X^{q+1} + 1` already lie in
`GF(q²)`, so every defining set is Frobenius-closed, and `ζ ↦ ζ^{-q}` shifts indices by
`(q + 1)/2`. -/
theorem exists_mds_add_one {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hp : Odd p) [DecidableEq K] (hL : finrank K L = 2) {r : ℕ}
    (hq : Fintype.card K = 2 * r + 1) {m : ℕ} (hm : m ≤ r) :
    ∃ (S : FieldStabCode p K (ZMod (Fintype.card K + 1))) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * m = Fintype.card K + 1 ∧ S.distance = m + 1 := by
  classical
  cases nonempty_fintype L
  set q := Fintype.card K with hq_def
  set n := q + 1 with hn_def
  have hn : n = 2 * r + 2 := by rw [hn_def, hq]
  have hQ : Fintype.card L = q ^ 2 := ReedSolomon.card_eq_sq hL
  obtain ⟨ω, hω⟩ := CyclicCode.QuantumRS.exists_primitive (F := L) (n := 2 * n)
    ⟨r, by rw [hQ, hn, hq]; ring_nf; omega⟩
  have hα : IsPrimitiveRoot (ω ^ 2) n := hω.pow (by positivity) (by ring)
  have hωn : ω ^ n = algebraMap L L (-1) := by
    have h1 : ω ^ n * ω ^ n = 1 := by rw [← pow_add, ← two_mul, hω.pow_eq_one]
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd h (hω.pow_ne_one_of_pos_of_lt (by positivity) (by omega))
    · rw [h, map_neg, map_one]
  have hs : ω ^ (q + 1) = (ω ^ 2) ^ (r + 1) := by
    rw [← pow_mul, hq]
    ring_nf
  set Z : Finset (ZMod n) := (range m).image fun j => ((j : ℕ) : ZMod n)
  have hval : ∀ j < m, ((j : ℕ) : ZMod n).val = j :=
    fun j hj => ZMod.val_cast_of_lt (by omega)
  have hcard : #Z = m := by
    rw [card_image_of_injOn, card_range]
    intro j hj j' hj' h
    have h1 := hval j (by simpa using hj)
    have h2 := hval j' (by simpa using hj')
    simp only at h
    rw [h] at h1
    omega
  have hmemZ : ∀ k ∈ Z, ∃ j < m, k = ((j : ℕ) : ZMod n) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    exact ⟨j, by simpa using hj, rfl⟩
  have hfrob : ∀ k ∈ Z, ∃ k' ∈ Z,
      zeta (ω ^ 2) ω k' = zeta (ω ^ 2) ω k ^ Fintype.card L :=
    fun k hk => ⟨k, hk, (FiniteField.pow_card _).symm⟩
  have hdisj : ∀ k ∈ Z, -((r + 1 : ℕ) : ZMod n) - (q : ZMod n) * k ∉ Z := by
    intro k hk hk'
    obtain ⟨j, hj, rfl⟩ := hmemZ k hk
    obtain ⟨j', hj', h⟩ := hmemZ _ hk'
    have hdvd : n ∣ r + 1 + q * j + j' := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast at h ⊢
      linear_combination -h
    obtain ⟨t, ht⟩ := hdvd
    have key : (2 * (r : ℤ) + 2) * ((t : ℤ) - j) = r + 1 + ((j' : ℤ) - j) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) ht
      push_cast at this
      rw [hn, hq] at this
      push_cast at this
      linear_combination -this
    have hj1 : (j : ℤ) < r := by exact_mod_cast (by omega : j < r)
    have hj'1 : (j' : ℤ) < r := by exact_mod_cast (by omega : j' < r)
    rcases le_or_gt ((t : ℤ) - j) 0 with hX | hX
    · have : (2 * (r : ℤ) + 2) * ((t : ℤ) - j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hX
      have : (0 : ℤ) ≤ j' := by positivity
      linarith
    · have : (2 * (r : ℤ) + 2) * 1 ≤ (2 * (r : ℤ) + 2) * ((t : ℤ) - j) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : (0 : ℤ) ≤ j := by positivity
      linarith
  have hcons : ∀ j < m + 1 - 1, ((0 + j : ℕ) : ZMod n) ∈ Z :=
    fun j hj => mem_image.2 ⟨j, mem_range.2 (by omega), by simp⟩
  obtain ⟨S, hS, h1, h2⟩ := exists_fieldStabCode (M := L) (L := L) hp hL (lam := -1)
    (neg_ne_zero.2 one_ne_zero) hα hωn hs Z hfrob hdisj hcons
  rw [hcard] at h1
  refine ⟨S, hS, h1, ?_⟩
  exact_mod_cast S.distance_eq_of_mds hS (d := m + 1) (by omega)
    (by rw [ZMod.card]; omega) h2

end ConstacyclicCode.Quantum
