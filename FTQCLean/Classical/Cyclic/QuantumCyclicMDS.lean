/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumConstacyclicMDS

/-!
# Quantum MDS codes from cyclic codes of length dividing `q² + 1`

Let `n = 2h + 1` divide `q² + 1`, and consider cyclic codes of length `n` over `GF(q²)`. Then
`q² ≡ -1 (mod n)`, so the `q²`-cyclotomic cosets modulo `n` are the pairs `{k, -k}`. The
defining set `Z = {h + 1 - t, …, h + t}` of `2t` consecutive indices centred at `n/2` is closed
under negation. It is disjoint from `-q Z` exactly when `n` divides none of the integers
`q + 1 - 2qu - 2u'` with `1 - t ≤ u, u' ≤ t` (`ConstacyclicCode.Quantum.exists_defSet`). The
Hermitian construction then gives `[[n, n - 4t, 2t + 1]]_q` quantum MDS codes:

* `q` odd, `n = (q² + 1)/2`, `t ≤ (q - 1)/2`: `[[(q² + 1)/2, (q² + 1)/2 - 2d + 2, d]]_q` for odd
  `3 ≤ d ≤ q` (`exists_mds_half_sq_add_one`);
* `q` even, `n = q² + 1`, `t ≤ q/2`: `[[q² + 1, q² + 3 - 2d, d]]_q` for odd `3 ≤ d ≤ q + 1`
  (`exists_mds_sq_add_one_even`). For `q = 2`, `d = 3` this is the five-qubit code `[[5, 1, 3]]`.

Here `q + 1 - 2qu - 2u'` lies strictly between `-n` and `n`; for `q` even it is odd, so it is not
`0`, and for `q` odd it is twice `(q + 1)/2 - qu - u'`, which is nonzero because `qu + u'` is at
most `t` for `u ≤ 0` and at least `q + 1 - t` for `u ≥ 1`.

## References

* X. Kai and S. Zhu, *New quantum MDS codes from negacyclic codes*, IEEE Trans. Inf. Theory 59
  (2013), Theorem 3 (`n = (q² + 1)/2`).
* M. Grassl, T. Beth and M. Rötteler, *On optimal quantum codes*, Int. J. Quantum Inf. 2 (2004)
  (`n = q² + 1`).
-/

open Polynomial Finset Module

namespace ConstacyclicCode.Quantum

/-! ### The integer conditions -/

/-- For `q = 2r + 1` and `n = (q² + 1)/2 = 2r² + 2r + 1`: `n` divides no `q + 1 - 2qu - 2u'`
with `1 - t ≤ u, u' ≤ t ≤ r`. -/
theorem not_dvd_half_aux {r t j j' : ℕ} (ht : t ≤ r) (hj : j < 2 * t) (hj' : j' < 2 * t) :
    ¬ ((2 * r ^ 2 + 2 * r + 1 : ℕ) : ℤ) ∣ ((2 * r + 1 : ℕ) : ℤ) + 1 -
      2 * ((2 * r + 1 : ℕ) : ℤ) * ((j : ℤ) + 1 - t) - 2 * ((j' : ℤ) + 1 - t) := by
  rintro ⟨x, hx⟩
  push_cast at hx
  set u : ℤ := (j : ℤ) + 1 - t with hu
  set u' : ℤ := (j' : ℤ) + 1 - t with hu'
  have htr : (t : ℤ) ≤ r := by exact_mod_cast ht
  have hu1 : 1 - (t : ℤ) ≤ u := by simp only [hu]; omega
  have hu2 : u ≤ t := by simp only [hu]; omega
  have hu'1 : 1 - (t : ℤ) ≤ u' := by simp only [hu']; omega
  have hu'2 : u' ≤ t := by simp only [hu']; omega
  have hr : (0 : ℤ) ≤ r := by positivity
  set E : ℤ := r + 1 - (2 * r + 1) * u - u' with hE
  have h2E : 2 * E = (2 * r ^ 2 + 2 * r + 1) * x := by rw [hE]; linear_combination hx
  have hEb : 1 ≤ E ∧ E ≤ 2 * r ^ 2 + r - 1 ∨ -(2 * r ^ 2 + r - 1) ≤ E ∧ E ≤ -1 := by
    rcases le_or_gt u 0 with h0 | h0
    · left
      have p1 : (2 * (r : ℤ) + 1) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      have p2 : (2 * (r : ℤ) + 1) * (1 - r) ≤ (2 * r + 1) * u :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      constructor <;> nlinarith
    · right
      have p1 : (2 * (r : ℤ) + 1) * 1 ≤ (2 * r + 1) * u :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have p2 : (2 * (r : ℤ) + 1) * u ≤ (2 * r + 1) * r :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      constructor <;> nlinarith
  have hn0 : (0 : ℤ) < 2 * r ^ 2 + 2 * r + 1 := by positivity
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rcases eq_or_lt_of_le (show x ≤ -1 by omega) with rfl | hx1
    · have : 2 * E = -(2 * (r ^ 2 + r)) - 1 := by rw [h2E]; ring
      omega
    · have : (2 * (r : ℤ) ^ 2 + 2 * r + 1) * x ≤ (2 * r ^ 2 + 2 * r + 1) * (-2) :=
        mul_le_mul_of_nonneg_left (by omega) hn0.le
      rcases hEb with h | h <;> nlinarith
  · rw [mul_zero] at h2E
    rcases hEb with h | h <;> omega
  · rcases eq_or_lt_of_le (show 1 ≤ x by omega) with rfl | hx1
    · have : 2 * E = 2 * (r ^ 2 + r) + 1 := by rw [h2E]; ring
      omega
    · have : (2 * (r : ℤ) ^ 2 + 2 * r + 1) * 2 ≤ (2 * r ^ 2 + 2 * r + 1) * x :=
        mul_le_mul_of_nonneg_left (by omega) hn0.le
      rcases hEb with h | h <;> nlinarith

/-- For `q = 2r` and `n = q² + 1 = 4r² + 1`: `n` divides no `q + 1 - 2qu - 2u'` with
`1 - t ≤ u, u' ≤ t ≤ r`, an odd number of absolute value below `n`. -/
theorem not_dvd_even_aux {r t j j' : ℕ} (ht : t ≤ r) (hj : j < 2 * t) (hj' : j' < 2 * t) :
    ¬ ((4 * r ^ 2 + 1 : ℕ) : ℤ) ∣ ((2 * r : ℕ) : ℤ) + 1 -
      2 * ((2 * r : ℕ) : ℤ) * ((j : ℤ) + 1 - t) - 2 * ((j' : ℤ) + 1 - t) := by
  rintro ⟨x, hx⟩
  push_cast at hx
  set u : ℤ := (j : ℤ) + 1 - t with hu
  set u' : ℤ := (j' : ℤ) + 1 - t with hu'
  have htr : (t : ℤ) ≤ r := by exact_mod_cast ht
  have hu1 : 1 - (t : ℤ) ≤ u := by simp only [hu]; omega
  have hu2 : u ≤ t := by simp only [hu]; omega
  have hu'1 : 1 - (t : ℤ) ≤ u' := by simp only [hu']; omega
  have hu'2 : u' ≤ t := by simp only [hu']; omega
  have hr : (0 : ℤ) ≤ r := by positivity
  set D : ℤ := 2 * r + 1 - 2 * (2 * r) * u - 2 * u' with hD
  have hDx : D = (4 * r ^ 2 + 1) * x := by rw [hD]; linear_combination hx
  have p1 : (r : ℤ) * u ≤ r * r := mul_le_mul_of_nonneg_left (by linarith) hr
  have p2 : (r : ℤ) * (1 - r) ≤ r * u := mul_le_mul_of_nonneg_left (by linarith) hr
  have hD1 : D ≤ 4 * r ^ 2 - 1 := by simp only [hD]; nlinarith
  have hD2 : -(4 * r ^ 2) + 1 ≤ D := by simp only [hD]; nlinarith
  have hn0 : (0 : ℤ) < 4 * r ^ 2 + 1 := by positivity
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have : (4 * (r : ℤ) ^ 2 + 1) * x ≤ (4 * r ^ 2 + 1) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) hn0.le
    nlinarith
  · rw [mul_zero] at hDx
    have : D = 2 * (r - 2 * (r * u) - u') + 1 := by rw [hD]; ring
    omega
  · have : (4 * (r : ℤ) ^ 2 + 1) * 1 ≤ (4 * r ^ 2 + 1) * x :=
      mul_le_mul_of_nonneg_left (by omega) hn0.le
    nlinarith

/-! ### The defining set -/

section DefSet

variable {M : Type*} [Field M]

/-- **The defining set centred at `n/2`.** For `n = 2h + 1` dividing `q² + 1` and a primitive
`n`-th root `α`, the `2t` consecutive indices `h + 1 - t, …, h + t` form a set closed under
`ζ ↦ ζ^{q²}` and disjoint from its image under `ζ ↦ ζ^{-q}`, provided `n` divides none of the
integers `q + 1 - 2qu - 2u'`, `1 - t ≤ u, u' ≤ t`. -/
theorem exists_defSet {n : ℕ} [NeZero n] {α : M} (hα : IsPrimitiveRoot α n) {q h t c : ℕ}
    (hn : 2 * h + 1 = n) (hc : q ^ 2 + 1 = n * c) (ht : t ≤ h)
    (hint : ∀ j < 2 * t, ∀ j' < 2 * t, ¬ (n : ℤ) ∣ (q : ℤ) + 1 -
      2 * (q : ℤ) * ((j : ℤ) + 1 - t) - 2 * ((j' : ℤ) + 1 - t)) :
    ∃ Z : Finset (ZMod n), #Z = 2 * t ∧
      (∀ k ∈ Z, ∃ k' ∈ Z, zeta α 1 k' = zeta α 1 k ^ (q ^ 2)) ∧
      (∀ k ∈ Z, -((0 : ℕ) : ZMod n) - (q : ZMod n) * k ∉ Z) ∧
      ∀ j < 2 * t + 1 - 1, ((h + 1 - t + j : ℕ) : ZMod n) ∈ Z := by
  set b := h + 1 - t with hb
  have hbn : ∀ j < 2 * t, b + j < n := fun j hj => by omega
  set Z : Finset (ZMod n) := (range (2 * t)).image fun j => ((b + j : ℕ) : ZMod n)
  have hval : ∀ j < 2 * t, ((b + j : ℕ) : ZMod n).val = b + j :=
    fun j hj => ZMod.val_cast_of_lt (hbn j hj)
  have hmemZ : ∀ k ∈ Z, ∃ j < 2 * t, k = ((b + j : ℕ) : ZMod n) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    exact ⟨j, by simpa using hj, rfl⟩
  have hjZ : ∀ j < 2 * t, ((b + j : ℕ) : ZMod n) ∈ Z :=
    fun j hj => mem_image.2 ⟨j, mem_range.2 hj, rfl⟩
  have hn' : (2 * (h : ℤ) + 1) = n := by exact_mod_cast hn
  have hb' : (b : ℤ) = h + 1 - t := by
    rw [hb]
    push_cast [Nat.cast_sub (show t ≤ h + 1 by omega)]
    ring
  refine ⟨Z, ?_, ?_, ?_, fun j hj => hjZ j (by omega)⟩
  · rw [card_image_of_injOn, card_range]
    intro j hj j' hj' hjj
    have h1 := hval j (by simpa using hj)
    have h2 := hval j' (by simpa using hj')
    simp only at hjj
    rw [hjj] at h1
    omega
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := hmemZ k hk
    refine ⟨((b + (2 * t - 1 - j) : ℕ) : ZMod n), hjZ _ (by omega), ?_⟩
    rw [zeta, zeta, one_mul, one_mul, hval _ (by omega), hval j hj, ← pow_mul]
    refine pow_eq_pow_of_dvd hα ⟨1 - ((b : ℤ) + j) * c, ?_⟩
    have hc' : ((q : ℤ) ^ 2 + 1) = n * c := by exact_mod_cast hc
    push_cast [Nat.cast_sub (show j ≤ 2 * t - 1 by omega), Nat.cast_sub (show 1 ≤ 2 * t by omega)]
    linear_combination (-(b : ℤ) - j) * hc' + 2 * hb' + hn'
  · intro k hk hk'
    obtain ⟨j, hj, rfl⟩ := hmemZ k hk
    obtain ⟨j', hj', hjj⟩ := hmemZ _ hk'
    apply hint j hj j' hj'
    have hdvd : n ∣ q * (b + j) + (b + j') := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast at hjj ⊢
      linear_combination -hjj
    obtain ⟨y, hy⟩ := hdvd
    have hy' : (q : ℤ) * ((b : ℤ) + j) + ((b : ℤ) + j') = n * y := by exact_mod_cast hy
    refine ⟨(q : ℤ) + 1 - 2 * y, ?_⟩
    rw [hb'] at hy'
    linear_combination (-2 : ℤ) * hy' + ((q : ℤ) + 1) * hn'

end DefSet

/-! ### The codes -/

section Codes

variable {K L M : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]
  [Field M] [Finite M] [Algebra L M] [Algebra K M]

/-- The cyclic Hermitian construction with the defining set of `exists_defSet`: a
`[[n, n - 4t, ≥ 2t + 1]]_q` code. -/
theorem exists_fieldStabCode_cyclic {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p)
    [DecidableEq K] (hL : finrank K L = 2) {n : ℕ} [NeZero n] {α : M}
    (hα : IsPrimitiveRoot α n) {h t c : ℕ} (hn : 2 * h + 1 = n)
    (hc : Fintype.card K ^ 2 + 1 = n * c) (ht : t ≤ h)
    (hint : ∀ j < 2 * t, ∀ j' < 2 * t, ¬ (n : ℤ) ∣ (Fintype.card K : ℤ) + 1 -
      2 * (Fintype.card K : ℤ) * ((j : ℤ) + 1 - t) - 2 * ((j' : ℤ) + 1 - t)) :
    ∃ (S : FieldStabCode p K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * (2 * t) = n ∧ S.DistGE (2 * t + 1) := by
  classical
  cases nonempty_fintype L
  have hQ : Fintype.card L = Fintype.card K ^ 2 := ReedSolomon.card_eq_sq hL
  obtain ⟨Z, hcard, hfrob, hdisj, hcons⟩ := exists_defSet hα hn hc ht hint
  obtain ⟨S, hS, h1, h2⟩ := exists_fieldStabCode (M := M) (L := L) hp hL (lam := 1) one_ne_zero
    hα (β := 1) (by rw [one_pow, map_one]) (s := 0) (by rw [one_pow, pow_zero]) Z
    (by rw [hQ]; exact hfrob) hdisj hcons
  exact ⟨S, hS, by rw [← hcard]; exact h1, h2⟩

/-- The cyclic Hermitian construction over `GF(2^m)`. -/
theorem exists_evenFieldStabCode_cyclic [Algebra (ZMod 2) K] [DecidableEq K]
    (hL : finrank K L = 2) {n : ℕ} [NeZero n] {α : M}
    (hα : IsPrimitiveRoot α n) {h t c : ℕ} (hn : 2 * h + 1 = n)
    (hc : Fintype.card K ^ 2 + 1 = n * c) (ht : t ≤ h)
    (hint : ∀ j < 2 * t, ∀ j' < 2 * t, ¬ (n : ℤ) ∣ (Fintype.card K : ℤ) + 1 -
      2 * (Fintype.card K : ℤ) * ((j : ℤ) + 1 - t) - 2 * ((j' : ℤ) + 1 - t)) :
    ∃ (S : EvenFieldStabCode K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * (2 * t) = n ∧ S.DistGE (2 * t + 1) := by
  classical
  cases nonempty_fintype L
  have hQ : Fintype.card L = Fintype.card K ^ 2 := ReedSolomon.card_eq_sq hL
  obtain ⟨Z, hcard, hfrob, hdisj, hcons⟩ := exists_defSet hα hn hc ht hint
  obtain ⟨S, hS, h1, h2⟩ := exists_evenFieldStabCode (M := M) (L := L) hL (lam := 1)
    one_ne_zero hα (β := 1) (by rw [one_pow, map_one]) (s := 0) (by rw [one_pow, pow_zero]) Z
    (by rw [hQ]; exact hfrob) hdisj hcons
  exact ⟨S, hS, by rw [← hcard]; exact h1, h2⟩

omit [Fintype K] in
/-- A divisor of `q² + 1` is nonzero in `GF(q)`. -/
theorem natCast_ne_zero_of_dvd [Finite K] {n c : ℕ} (hc : Nat.card K ^ 2 + 1 = n * c) :
    ((n : ℕ) : K) ≠ 0 := by
  intro h0
  have hq : ((Nat.card K : ℕ) : K) = 0 := by
    cases nonempty_fintype K
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero K
  have := congrArg (fun x : ℕ => (x : K)) hc
  push_cast at this
  rw [hq, h0] at this
  simp at this

omit [Finite M] [Algebra L M] [Algebra K M] in
/-- **Cyclic quantum MDS codes of length `n ∣ q² + 1`**, `q` odd: `[[n, n - 4t, 2t + 1]]_q`,
the splitting field being the cyclotomic field of order `n` over `GF(q²)`. -/
theorem exists_mds_cyclic {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p)
    [DecidableEq K] (hL : finrank K L = 2) {n : ℕ} [NeZero n] {h t c : ℕ} (hn : 2 * h + 1 = n)
    (hc : Fintype.card K ^ 2 + 1 = n * c) (ht : t ≤ h) (h4t : 4 * t < n)
    (hint : ∀ j < 2 * t, ∀ j' < 2 * t, ¬ (n : ℤ) ∣ (Fintype.card K : ℤ) + 1 -
      2 * (Fintype.card K : ℤ) * ((j : ℤ) + 1 - t) - 2 * ((j' : ℤ) + 1 - t)) :
    ∃ (S : FieldStabCode p K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * (2 * t) = n ∧ S.distance = 2 * t + 1 := by
  have hnK : ((n : ℕ) : K) ≠ 0 :=
    natCast_ne_zero_of_dvd (by rw [Nat.card_eq_fintype_card]; exact hc)
  have : NeZero ((n : ℕ) : L) :=
    ⟨by rw [← map_natCast (algebraMap K L)]; exact (_root_.map_ne_zero _).2 hnK⟩
  let M := CyclotomicField n L
  have : FiniteDimensional L M := IsCyclotomicExtension.finiteDimensional {n} L M
  have : Finite M := Module.finite_of_finite L
  obtain ⟨S, hS, h1, h2⟩ := exists_fieldStabCode_cyclic (M := M) hp hL
    (IsCyclotomicExtension.zeta_spec n L M) hn hc ht hint
  refine ⟨S, hS, h1, ?_⟩
  exact_mod_cast S.distance_eq_of_mds hS (d := 2 * t + 1) (by have := h4t; omega)
    (by rw [ZMod.card]; omega) h2

omit [Finite M] [Algebra L M] [Algebra K M] in
/-- **Cyclic quantum MDS codes of length `n ∣ q² + 1`** over `GF(2^m)`. -/
theorem exists_mds_cyclic_even [Algebra (ZMod 2) K] [DecidableEq K] (hL : finrank K L = 2)
    {n : ℕ} [NeZero n] {h t c : ℕ} (hn : 2 * h + 1 = n)
    (hc : Fintype.card K ^ 2 + 1 = n * c) (ht : t ≤ h) (h4t : 4 * t < n)
    (hint : ∀ j < 2 * t, ∀ j' < 2 * t, ¬ (n : ℤ) ∣ (Fintype.card K : ℤ) + 1 -
      2 * (Fintype.card K : ℤ) * ((j : ℤ) + 1 - t) - 2 * ((j' : ℤ) + 1 - t)) :
    ∃ (S : EvenFieldStabCode K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * (2 * t) = n ∧ S.distance = 2 * t + 1 := by
  have hnK : ((n : ℕ) : K) ≠ 0 :=
    natCast_ne_zero_of_dvd (by rw [Nat.card_eq_fintype_card]; exact hc)
  have : NeZero ((n : ℕ) : L) :=
    ⟨by rw [← map_natCast (algebraMap K L)]; exact (_root_.map_ne_zero _).2 hnK⟩
  let M := CyclotomicField n L
  have : FiniteDimensional L M := IsCyclotomicExtension.finiteDimensional {n} L M
  have : Finite M := Module.finite_of_finite L
  obtain ⟨S, hS, h1, h2⟩ := exists_evenFieldStabCode_cyclic (M := M) hL
    (IsCyclotomicExtension.zeta_spec n L M) hn hc ht hint
  refine ⟨S, hS, h1, ?_⟩
  exact_mod_cast S.distance_eq_of_mds hS (d := 2 * t + 1) (by have := h4t; omega)
    (by rw [ZMod.card]; omega) h2

omit [Finite M] [Algebra L M] [Algebra K M] in
/-- **Quantum MDS codes `[[(q² + 1)/2, (q² + 1)/2 - 2d + 2, d]]_q`** for odd `q = 2r + 1` and
every odd `d = 2t + 1 ≤ q`, from cyclic codes over `GF(q²)` (Kai and Zhu). -/
theorem exists_mds_half_sq_add_one {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p)
    [DecidableEq K] (hL : finrank K L = 2) {r : ℕ} (hq : Fintype.card K = 2 * r + 1)
    {n : ℕ} [NeZero n] (hn : 2 * n = Fintype.card K ^ 2 + 1) {t : ℕ} (ht : t ≤ r) :
    ∃ (S : FieldStabCode p K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * (2 * t) = n ∧ S.distance = 2 * t + 1 := by
  have hn' : n = 2 * r ^ 2 + 2 * r + 1 := by
    rw [hq] at hn
    nlinarith
  refine exists_mds_cyclic hp hL (h := r ^ 2 + r) (c := 2) (by rw [hn']; ring)
    (by rw [← hn]; ring) (by nlinarith) (by rw [hn']; nlinarith) fun j hj j' hj' => ?_
  rw [hn', hq]
  exact not_dvd_half_aux ht hj hj'

omit [Finite M] [Algebra L M] [Algebra K M] in
/-- **Quantum MDS codes `[[q² + 1, q² + 3 - 2d, d]]_q`** for even `q = 2r` and every odd
`d = 2t + 1 ≤ q + 1`, from cyclic codes over `GF(q²)`. For `q = 2` and `d = 3` this is a
`[[5, 1, 3]]` qubit code. -/
theorem exists_mds_sq_add_one_even [Algebra (ZMod 2) K] [DecidableEq K] (hL : finrank K L = 2)
    {r : ℕ} (hq : Fintype.card K = 2 * r) {t : ℕ} (ht : t ≤ r) :
    ∃ (S : EvenFieldStabCode K (ZMod (Fintype.card K ^ 2 + 1))) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * (2 * t) = Fintype.card K ^ 2 + 1 ∧ S.distance = 2 * t + 1 := by
  refine exists_mds_cyclic_even hL (h := 2 * r ^ 2) (c := 1) (by rw [hq]; ring) (by ring)
    (by nlinarith) (by rw [hq]; nlinarith [Nat.le_mul_self r]) fun j hj j' hj' => ?_
  rw [hq]
  have := not_dvd_even_aux (j := j) (j' := j') ht hj hj'
  push_cast at this ⊢
  convert this using 2
  ring

end Codes

end ConstacyclicCode.Quantum
