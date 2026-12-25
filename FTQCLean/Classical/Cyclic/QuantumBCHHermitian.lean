/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumHammingQary

/-!
# Hermitian quantum BCH codes over `GF(q)`

Let `q` be a prime power, `Q = q²`, `m ≥ 1`, `n = q^{2m} - 1` and `2 ≤ δ ≤ q^m - 1`. The
primitive narrow-sense BCH code over `GF(q²)` of length `n` and designed distance `δ` has
defining set the union of the `Q`-cyclotomic cosets of `1, …, δ - 1`,

  `Z = {Q^a x mod n : a < m, 1 ≤ x < δ}`.

It contains its Hermitian dual: `Z ∩ (-q Z) = ∅`, because `n ∣ q^a x + q^b y` with
`1 ≤ x, y ≤ q^m - 2` and `a, b < 2m` is impossible
(`ConstacyclicCode.Quantum.HermitianBCH.not_dvd`): after cancelling powers of `q` it reduces to
`n ∣ x q^e + y` with `e ≤ m`, and `0 < x q^e + y ≤ q^{2m} - q^m - 2 < n`. The cyclic Hermitian
construction with the BCH bound then gives

  `[[q^{2m} - 1, ≥ q^{2m} - 1 - 2m(δ - 1), ≥ δ]]_q`

(`ConstacyclicCode.Quantum.HermitianBCH.exists_fieldStabCode`,
`ConstacyclicCode.Quantum.HermitianBCH.exists_evenFieldStabCode`), for every prime power `q`.

## References

* S. A. Aly, A. Klappenecker and P. K. Sarvepalli, *On quantum and classical BCH codes*, IEEE
  Trans. Inf. Theory 53 (2007), Theorem 14.
* M. Grassl and T. Beth, *On optimal quantum codes*, Int. J. Quantum Inf. 2 (2004).
-/

open Polynomial Finset Module

namespace ConstacyclicCode.Quantum.HermitianBCH

section Arith

variable {q m : ℕ}

/-- `q^{2m} - 1` and `q` are coprime. -/
theorem coprime_pow_sub_one (hq : 1 ≤ q) (hm : 1 ≤ m) : Nat.Coprime (q ^ (2 * m) - 1) q := by
  have h1 := Nat.gcd_dvd_left (q ^ (2 * m) - 1) q
  have h2 : Nat.gcd (q ^ (2 * m) - 1) q ∣ q ^ (2 * m) :=
    dvd_pow (Nat.gcd_dvd_right _ q) (by omega)
  have h3 : q ^ (2 * m) = (q ^ (2 * m) - 1) + 1 := by
    have := Nat.one_le_pow (2 * m) q hq
    omega
  rw [h3] at h2
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).1 h2)

/-- The size estimate: for `x, y ≤ q^m - 2` and `e ≤ m`, `x q^e + y < q^{2m} - 1`. -/
theorem lt_of_le (hq : 2 ≤ q) {x y e : ℕ} (hx : x + 2 ≤ q ^ m) (hy : y + 2 ≤ q ^ m)
    (he : e ≤ m) : x * q ^ e + y < q ^ (2 * m) - 1 := by
  have h1 : x * q ^ e ≤ x * q ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)
  have h2 : q ^ (2 * m) = q ^ m * q ^ m := by rw [two_mul, pow_add]
  rw [h2]
  have h3 : (x + 2) * q ^ m ≤ q ^ m * q ^ m := Nat.mul_le_mul_right _ hx
  have h4 : x * q ^ m + 2 * q ^ m ≤ q ^ m * q ^ m := by nlinarith
  omega

/-- The core case: `q^{2m} - 1 ∤ x q^e + y` for `1 ≤ y`, `x, y ≤ q^m - 2`, `e < 2m`. -/
theorem not_dvd_core (hq : 2 ≤ q) {x y e : ℕ} (hx : x + 2 ≤ q ^ m) (hy1 : 1 ≤ y)
    (hx1 : 1 ≤ x) (hy : y + 2 ≤ q ^ m) (he : e < 2 * m) :
    ¬ (q ^ (2 * m) - 1) ∣ x * q ^ e + y := by
  intro hdvd
  rcases le_or_gt e m with hem | hem
  · have := Nat.le_of_dvd (by positivity) hdvd
    have := lt_of_le hq hx hy hem
    omega
  · -- multiply by `q^{2m - e}`
    have h1 : (q ^ (2 * m) - 1) ∣ (x * q ^ e + y) * q ^ (2 * m - e) := Dvd.dvd.mul_right hdvd _
    have h2 : (x * q ^ e + y) * q ^ (2 * m - e) =
        x * (q ^ (2 * m) - 1) + (y * q ^ (2 * m - e) + x) := by
      have h3 : q ^ e * q ^ (2 * m - e) = q ^ (2 * m) := by
        rw [← pow_add]
        congr 1
        omega
      have h4 : 1 ≤ q ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
      have h5 : x * q ^ (2 * m) = x * (q ^ (2 * m) - 1) + x := by
        rw [Nat.mul_sub, mul_one]
        have : x ≤ x * q ^ (2 * m) := Nat.le_mul_of_pos_right _ h4
        omega
      rw [add_mul, mul_assoc, h3, h5]
      ring
    rw [h2] at h1
    have h6 := (Nat.dvd_add_right (dvd_mul_left _ x)).1 h1
    have := Nat.le_of_dvd (by positivity) h6
    have := lt_of_le hq hy hx (show 2 * m - e ≤ m by omega)
    omega

/-- **The disjointness condition.** For `1 ≤ x, y ≤ q^m - 2` and `a, b < 2m`,
`q^{2m} - 1 ∤ q^a x + q^b y`. -/
theorem not_dvd (hq : 2 ≤ q) {x y a b : ℕ} (hx1 : 1 ≤ x) (hx : x + 2 ≤ q ^ m) (hy1 : 1 ≤ y)
    (hy : y + 2 ≤ q ^ m) (ha : a < 2 * m) (hb : b < 2 * m) :
    ¬ (q ^ (2 * m) - 1) ∣ q ^ a * x + q ^ b * y := by
  intro hdvd
  have hcop := coprime_pow_sub_one (m := m) (show 1 ≤ q by omega) (by omega)
  rcases le_or_gt a b with hab | hab
  · have e : q ^ a * x + q ^ b * y = q ^ a * (y * q ^ (b - a) + x) := by
      rw [mul_add, ← mul_assoc, mul_comm (q ^ a) y, mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hab]
      ring
    rw [e] at hdvd
    exact not_dvd_core hq hy hx1 hy1 hx (by omega)
      ((Nat.Coprime.pow_right _ hcop).dvd_of_dvd_mul_left hdvd)
  · have e : q ^ a * x + q ^ b * y = q ^ b * (x * q ^ (a - b) + y) := by
      rw [mul_add, ← mul_assoc, mul_comm (q ^ b) x, mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hab.le]
      ring
    rw [e] at hdvd
    exact not_dvd_core hq hx hy1 hx1 hy (by omega)
      ((Nat.Coprime.pow_right _ hcop).dvd_of_dvd_mul_left hdvd)

end Arith

section DefSet

variable {M : Type*} [Field M]

/-- **The BCH defining set** `Z = {Q^a x : a < m, 1 ≤ x < δ}`, `Q = q²`: closed under `Q`,
disjoint from `-q Z`, of size at most `m (δ - 1)`, and containing `1, …, δ - 1`. -/
theorem exists_defSet {q m n δ : ℕ} [NeZero n] (hq : 2 ≤ q) (hn : q ^ (2 * m) = n + 1)
    (hδ : δ + 1 ≤ q ^ m) {α : M} (hα : IsPrimitiveRoot α n) :
    ∃ Z : Finset (ZMod n), #Z ≤ m * (δ - 1) ∧
      (∀ k ∈ Z, ∃ k' ∈ Z, zeta α 1 k' = zeta α 1 k ^ (q ^ 2)) ∧
      (∀ k ∈ Z, -((0 : ℕ) : ZMod n) - (q : ZMod n) * k ∉ Z) ∧
      ∀ j < δ - 1, ((1 + j : ℕ) : ZMod n) ∈ Z := by
  classical
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hδ
      have := NeZero.ne n
      simp at hn
      omega
    · exact h
  have hnn : n = q ^ (2 * m) - 1 := by omega
  refine ⟨(range m ×ˢ Ico 1 δ).image fun ax => (((q ^ 2) ^ ax.1 * ax.2 : ℕ) : ZMod n),
    ?_, ?_, ?_, ?_⟩
  · refine (card_image_le).trans ?_
    rw [card_product, card_range, Nat.card_Ico]
  · intro k hk
    obtain ⟨⟨a, x⟩, hax, rfl⟩ := mem_image.1 hk
    rw [mem_product, mem_range] at hax
    have hz : ∀ c : ℕ, zeta α 1 ((c : ℕ) : ZMod n) = α ^ c := fun c => by
      rw [zeta, one_mul, pow_val_natCast hα]
    rcases lt_or_ge (a + 1) m with h1 | h1
    · refine ⟨(((q ^ 2) ^ (a + 1) * x : ℕ) : ZMod n),
        mem_image.2 ⟨(a + 1, x), mem_product.2 ⟨mem_range.2 h1, hax.2⟩, rfl⟩, ?_⟩
      rw [hz, hz, ← pow_mul α, pow_succ]
      ring_nf
    · refine ⟨(((q ^ 2) ^ 0 * x : ℕ) : ZMod n),
        mem_image.2 ⟨(0, x), mem_product.2 ⟨mem_range.2 (by omega), hax.2⟩, rfl⟩, ?_⟩
      have ha' : a + 1 = m := by omega
      rw [hz, hz, ← pow_mul α, pow_zero, one_mul]
      have e : (q ^ 2) ^ a * x * q ^ 2 = n * x + x := by
        rw [mul_comm _ (q ^ 2), ← mul_assoc, ← pow_succ', ha', ← pow_mul, hn]
        ring
      rw [e, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
  · intro k hk hmem
    obtain ⟨⟨a, x⟩, hax, rfl⟩ := mem_image.1 hk
    obtain ⟨⟨b, y⟩, hby, hb'⟩ := mem_image.1 hmem
    rw [mem_product, mem_range, mem_Ico] at hax hby
    apply not_dvd (m := m) hq (x := x) (y := y) (a := 2 * a + 1) (b := 2 * b) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← hnn, ← ZMod.natCast_eq_zero_iff]
    push_cast at hb' ⊢
    linear_combination hb'
  · intro j hj
    exact mem_image.2 ⟨(0, 1 + j), mem_product.2 ⟨mem_range.2 (by omega),
      mem_Ico.2 ⟨by omega, by omega⟩⟩, by simp⟩

end DefSet

section Codes

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

/-- `n = q^{2m} - 1` is `-1` in `GF(q)`, hence nonzero. -/
theorem natCast_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hn : Fintype.card K ^ (2 * m) = n + 1) :
    ((n : ℕ) : K) ≠ 0 := by
  intro h0
  have := congrArg (fun x : ℕ => (x : K)) hn
  push_cast at this
  rw [FiniteField.cast_card_eq_zero, zero_pow (by omega), h0, zero_add] at this
  exact zero_ne_one this

omit [Finite L] in
/-- The Hermitian pair of the BCH codes: an `L`-linear code `A ⊆ A^{⊥h}` of length
`n = q^{2m} - 1` and dimension at most `m (δ - 1)` whose Hermitian dual has minimum weight at
least `δ`. -/
theorem exists_code [Fintype L] [DecidableEq L] (hL : finrank K L = 2) {m n δ : ℕ} [NeZero n]
    (hn : Fintype.card K ^ (2 * m) = n + 1) (hδ : δ + 1 ≤ Fintype.card K ^ m) :
    ∃ A : LinearCode L (ZMod n),
      A ≤ A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L) ∧
      finrank L A ≤ m * (δ - 1) ∧
      ∀ y ∈ A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L), y ≠ 0 →
        δ ≤ hammingNorm y := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hQ : Fintype.card L = Fintype.card K ^ 2 := ReedSolomon.card_eq_sq hL
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have := NeZero.ne n
      simp at hn
      omega
    · exact h
  have hnK : ((n : ℕ) : K) ≠ 0 := natCast_ne_zero hm hn
  have : NeZero ((n : ℕ) : L) :=
    ⟨by rw [← map_natCast (algebraMap K L)]; exact (_root_.map_ne_zero _).2 hnK⟩
  let M := CyclotomicField n L
  have : FiniteDimensional L M := IsCyclotomicExtension.finiteDimensional {n} L M
  have : Finite M := Module.finite_of_finite L
  have hα := IsCyclotomicExtension.zeta_spec n L M
  obtain ⟨Z, hcard, hfrob, hdisj, hcons⟩ := exists_defSet hq hn hδ hα
  obtain ⟨A, hA, hdim, hd⟩ := ConstacyclicCode.Quantum.exists_code (M := M) (L := L) hL
    (lam := 1) one_ne_zero hα (β := 1) (by rw [one_pow, map_one]) (s := 0)
    (by rw [one_pow, pow_zero]) Z (by rw [hQ]; exact hfrob) hdisj (b := 1) (δ := δ) hcons
  exact ⟨A, hA, hdim.trans_le hcard, hd⟩

/-- **Hermitian quantum BCH codes, `q` odd**: for `2 ≤ δ ≤ q^m - 1` there is a
`[[q^{2m} - 1, ≥ q^{2m} - 1 - 2m(δ - 1), ≥ δ]]_q` stabilizer code. -/
theorem exists_fieldStabCode {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p)
    [DecidableEq K] (hL : finrank K L = 2) {m n δ : ℕ} [NeZero n]
    (hn : Fintype.card K ^ (2 * m) = n + 1) (hδ : δ + 1 ≤ Fintype.card K ^ m) :
    ∃ (S : FieldStabCode p K (ZMod n)) (hS : S.IsTrue),
      n ≤ S.numLogicalF hS + 2 * (m * (δ - 1)) ∧ S.DistGE δ := by
  classical
  cases nonempty_fintype L
  obtain ⟨A, hA, hdim, hd⟩ := exists_code hL hn hδ
  obtain ⟨S, hS, h1, h2⟩ := ReedSolomon.exists_fieldStabCode_of_hermitianDual hp hL A hA hd
  rw [ZMod.card] at h1
  exact ⟨S, hS, by omega, h2⟩

/-- **Hermitian quantum BCH codes over `GF(2^r)`**: for `2 ≤ δ ≤ q^m - 1` there is a
`[[q^{2m} - 1, ≥ q^{2m} - 1 - 2m(δ - 1), ≥ δ]]_q` stabilizer code. -/
theorem exists_evenFieldStabCode [Algebra (ZMod 2) K] [DecidableEq K] (hL : finrank K L = 2)
    {m n δ : ℕ} [NeZero n] (hn : Fintype.card K ^ (2 * m) = n + 1)
    (hδ : δ + 1 ≤ Fintype.card K ^ m) :
    ∃ (S : EvenFieldStabCode K (ZMod n)) (hS : S.IsTrue),
      n ≤ S.numLogicalF hS + 2 * (m * (δ - 1)) ∧ S.DistGE δ := by
  classical
  cases nonempty_fintype L
  obtain ⟨A, hA, hdim, hd⟩ := exists_code hL hn hδ
  obtain ⟨S, hS, h1, h2⟩ := ReedSolomon.exists_evenFieldStabCode_of_hermitianDual hL A hA hd
  rw [ZMod.card] at h1
  exact ⟨S, hS, by omega, h2⟩

end Codes

end ConstacyclicCode.Quantum.HermitianBCH
