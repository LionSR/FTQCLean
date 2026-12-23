/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumCyclicMDS
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Perfect quantum Hamming codes over `GF(q)`

Let `Q = q²`, `m ≥ 2` and `n = 1 + Q + ⋯ + Q^{m-1} = (q^{2m} - 1)/(q² - 1)`, and assume
`gcd(m, q² - 1) = 1`. The cyclic Hermitian construction with the defining set
`Z = {1, Q, Q², …, Q^{m-1}} ⊆ ℤ/n` (the `Q`-cyclotomic coset of `1`) gives a
`[[n, n - 2m, ≥ 3]]_q` stabilizer code
(`ConstacyclicCode.Quantum.QHamming.exists_fieldStabCode`,
`ConstacyclicCode.Quantum.QHamming.exists_evenFieldStabCode`):

* `Z` is closed under multiplication by `Q`, because `Q^m ≡ 1 (mod n)`;
* `Z ∩ (-q Z) = ∅`: `n ∣ q^{2a+1} + q^{2b}` would force `n ∣ q^e + 1` for an odd `e < 2m`,
  impossible by size unless `e = 2m - 1`, and then `n ∣ q + 1`
  (`ConstacyclicCode.Quantum.QHamming.not_dvd`);
* a nonzero word with root `α` has weight at least three, since `α^{i-j} ∈ GF(q²)` forces
  `n ∣ (i - j)(q² - 1)` and `gcd(n, q² - 1) = gcd(m, q² - 1) = 1`
  (`ConstacyclicCode.Quantum.QHamming.three_le_hammingNorm`).

These codes are **perfect**: `(1 + n (q² - 1)) q^{n - 2m} = q^n`, so they meet the quantum
Hamming bound (`FieldStabCode.hamming_bound`) with equality. For `q = 2`, `m = 2` this is the
`[[5, 1, 3]]` code; `q = 2`, `m = 3` gives `[[21, 15, 3]]`, `q = 3`, `m = 3` gives
`[[91, 85, 3]]_3`.

## References

* A. Ashikhmin and E. Knill, *Nonbinary quantum stabilizer codes*, IEEE Trans. Inf. Theory 47
  (2001).
* S. A. Aly, A. Klappenecker and P. K. Sarvepalli, *On quantum and classical BCH codes*, IEEE
  Trans. Inf. Theory 53 (2007).
-/

open Polynomial Finset Module

namespace ConstacyclicCode.Quantum.QHamming

open CyclicCode (toPoly)

section Arith

/-- `(1 + Q + ⋯ + Q^{m-1})(Q - 1) + 1 = Q^m`. -/
theorem geom_mul_add_one {Q : ℕ} (hQ : 1 ≤ Q) (m : ℕ) :
    (∑ a ∈ range m, Q ^ a) * (Q - 1) + 1 = Q ^ m := by
  obtain ⟨r, rfl⟩ : ∃ r, Q = r + 1 := ⟨Q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, add_mul, add_right_comm, ih, pow_succ]
    ring

/-- `1 + Q + ⋯ + Q^{m-1} = 1 + Q (1 + ⋯ + Q^{m-2})`. -/
theorem geom_eq_one_add {Q m : ℕ} (hm : 1 ≤ m) :
    ∑ a ∈ range m, Q ^ a = 1 + Q * ∑ a ∈ range (m - 1), Q ^ a := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ', Nat.add_sub_cancel, mul_sum, pow_zero, add_comm]
  simp only [pow_succ, mul_comm]

/-- Every term `Q^a`, `a < m`, of `1 + Q + ⋯ + Q^{m-1}` is smaller than the sum when `m ≥ 2`. -/
theorem pow_lt_geom {Q m a : ℕ} (hQ : 1 ≤ Q) (hm : 2 ≤ m) (ha : a < m) :
    Q ^ a < ∑ b ∈ range m, Q ^ b := by
  obtain ⟨b, hb, hab⟩ : ∃ b < m, b ≠ a := ⟨if a = 0 then 1 else 0, by split_ifs <;> omega,
    by split_ifs <;> omega⟩
  have h := add_le_sum (f := fun b => Q ^ b) (fun _ _ => Nat.zero_le _) (mem_range.2 ha)
    (mem_range.2 hb) hab.symm
  have : 0 < Q ^ b := pow_pos hQ b
  omega

/-- `1 + Q + ⋯ + Q^{m-1} ≡ m (mod Q - 1)`. -/
theorem geom_modEq {Q : ℕ} (hQ : 1 ≤ Q) (m : ℕ) : ∑ a ∈ range m, Q ^ a ≡ m [MOD Q - 1] := by
  have h1 : Q ≡ 1 [MOD Q - 1] := by
    exact Nat.modEq_sub hQ
  have : ∑ a ∈ range m, Q ^ a ≡ ∑ _a ∈ range m, 1 [MOD Q - 1] :=
    Nat.ModEq.sum fun a _ => by simpa using h1.pow a
  simpa using this

variable {q m : ℕ}

/-- `q` and `1 + q² + ⋯ + q^{2(m-1)}` are coprime. -/
theorem coprime_geom (hm : 1 ≤ m) : Nat.Coprime (∑ a ∈ range m, (q ^ 2) ^ a) q := by
  rw [geom_eq_one_add hm]
  set t := q ^ 2 * ∑ a ∈ range (m - 1), (q ^ 2) ^ a with ht
  have h1 := Nat.gcd_dvd_left (1 + t) q
  have h2 : Nat.gcd (1 + t) q ∣ t :=
    Dvd.dvd.mul_right (dvd_pow (Nat.gcd_dvd_right (1 + t) q) two_ne_zero) _
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_left h2).1 h1)

/-- **The disjointness condition.** For `q ≥ 2`, `m ≥ 2`, `a, b < m`, `n = (q^{2m}-1)/(q²-1)`
does not divide `q^{2a+1} + q^{2b}`. -/
theorem not_dvd (hq : 2 ≤ q) (hm : 2 ≤ m) {a b : ℕ} (ha : a < m) (hb : b < m) :
    ¬ (∑ i ∈ range m, (q ^ 2) ^ i) ∣ q ^ (2 * a + 1) + q ^ (2 * b) := by
  set n := ∑ i ∈ range m, (q ^ 2) ^ i
  intro hdvd
  have hcop := coprime_geom (q := q) (show 1 ≤ m by omega)
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hgeom := geom_mul_add_one hq2 m
  have hbig : q ^ (2 * (m - 1)) < n := by
    rw [pow_mul]
    exact pow_lt_geom hq2 hm (by omega)
  -- reduce to `n ∣ q^e + 1` with `e` odd, `1 ≤ e ≤ 2m - 1`
  obtain ⟨e, he1, he2, heodd, hde⟩ : ∃ e, 1 ≤ e ∧ e ≤ 2 * m - 1 ∧ Odd e ∧ n ∣ q ^ e + 1 := by
    rcases le_or_gt b a with hba | hab
    · refine ⟨2 * a + 1 - 2 * b, by omega, by omega, ⟨a - b, by omega⟩, ?_⟩
      have : q ^ (2 * a + 1) + q ^ (2 * b) = q ^ (2 * b) * (q ^ (2 * a + 1 - 2 * b) + 1) := by
        rw [mul_add, mul_one, ← pow_add]
        congr 2
        omega
      rw [this] at hdvd
      exact (Nat.Coprime.pow_right _ hcop).dvd_of_dvd_mul_left hdvd
    · refine ⟨2 * b - (2 * a + 1), by omega, by omega, ⟨b - a - 1, by omega⟩, ?_⟩
      have : q ^ (2 * a + 1) + q ^ (2 * b) =
          q ^ (2 * a + 1) * (q ^ (2 * b - (2 * a + 1)) + 1) := by
        rw [mul_add, mul_one, ← pow_add, add_comm]
        congr 2
        omega
      rw [this] at hdvd
      exact (Nat.Coprime.pow_right _ hcop).dvd_of_dvd_mul_left hdvd
  have hpos : 0 < q ^ e + 1 := by positivity
  have hle := Nat.le_of_dvd hpos hde
  rcases lt_or_ge e (2 * m - 1) with hlt | hge
  · -- `e ≤ 2m - 3`, so `q^e + 1 < q^{2m-2} < n`
    have he3 : e + 1 ≤ 2 * (m - 1) := by
      obtain ⟨c, hc⟩ := heodd
      omega
    have h1 : q ^ e * 2 ≤ q ^ (2 * (m - 1)) := by
      calc q ^ e * 2 ≤ q ^ e * q := Nat.mul_le_mul_left _ hq
        _ = q ^ (e + 1) := (pow_succ _ _).symm
        _ ≤ q ^ (2 * (m - 1)) := Nat.pow_le_pow_right (by omega) he3
    have h2 : 1 ≤ q ^ e := Nat.one_le_pow _ _ (by omega)
    omega
  · -- `e = 2m - 1`: then `n ∣ q + 1`
    have he : e = 2 * m - 1 := by omega
    have h1 : n ∣ q * (q ^ e + 1) := Dvd.dvd.mul_left hde q
    have h2 : q * (q ^ e + 1) = n * (q ^ 2 - 1) + (q + 1) := by
      have : q * q ^ e = (q ^ 2) ^ m := by
        rw [← pow_succ', he, ← pow_mul]
        congr 1
        omega
      rw [mul_add, this, ← hgeom, mul_one]
      ring
    rw [h2] at h1
    have h3 : n ∣ q + 1 := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 h1
    have h4 := Nat.le_of_dvd (by omega) h3
    have h5 : q ^ 2 ≤ q ^ (2 * (m - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith

end Arith

section Distance

variable {L M : Type*} [Field L] [Fintype L] [DecidableEq L] [Field M] [Algebra L M]

/-- **Weight at least three.** If `α` is a primitive `n`-th root of unity with `n` coprime to
`|L| - 1`, every nonzero word over `L` whose polynomial vanishes at `α` has weight at least
three. -/
theorem three_le_hammingNorm {n : ℕ} [NeZero n] {α : M} (hα : IsPrimitiveRoot α n)
    (hcop : Nat.Coprime n (Fintype.card L - 1)) {y : ZMod n → L} (hy : y ≠ 0)
    (h : aeval α (toPoly L y) = 0) : 3 ≤ hammingNorm y := by
  classical
  rw [CyclicCode.aeval_toPoly] at h
  by_contra hlt
  push Not at hlt
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  set s : Finset (ZMod n) := {i | y i ≠ 0}
  have hmem : ∀ i, i ∈ s ↔ y i ≠ 0 := fun i => by simp [s]
  have hs : ∑ i ∈ s, algebraMap L M (y i) * α ^ i.val = 0 := by
    rw [← h]
    refine Finset.sum_subset (subset_univ _) fun i _ hi => ?_
    rw [hmem, not_not] at hi
    simp [hi]
  have hcard : #s ≤ 2 := by
    change hammingNorm y ≤ 2
    omega
  have hne : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact ⟨i, (hmem i).2 hi⟩
  obtain h1 | h2 : #s = 1 ∨ #s = 2 := by
    have := hne.card_pos
    omega
  · obtain ⟨i, hi⟩ := card_eq_one.1 h1
    have hyi : y i ≠ 0 := (hmem i).1 (hi ▸ mem_singleton_self i)
    rw [hi, sum_singleton] at hs
    rcases mul_eq_zero.1 hs with h0 | h0
    · exact hyi ((map_eq_zero _).1 h0)
    · exact pow_ne_zero _ hα0 h0
  · obtain ⟨i, j, hij, hs2⟩ := card_eq_two.1 h2
    have hyi : y i ≠ 0 := (hmem i).1 (by rw [hs2]; simp)
    have hyj : y j ≠ 0 := (hmem j).1 (by rw [hs2]; simp)
    rw [hs2, sum_pair hij] at hs
    have e : algebraMap L M (y i) * α ^ i.val = algebraMap L M (-y j) * α ^ j.val := by
      rw [map_neg]
      linear_combination hs
    have e2 := congrArg (· ^ (Fintype.card L - 1)) e
    simp only [mul_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ hyi,
      FiniteField.pow_card_sub_one_eq_one _ (neg_ne_zero.2 hyj), map_one, one_mul,
      ← pow_mul] at e2
    have hmod : ∀ c, α ^ c = α ^ (c % n) := fun c => by
      conv_lhs => rw [← Nat.mod_add_div c n, pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
    rw [hmod, hmod (j.val * _)] at e2
    have e2 : i.val * (Fintype.card L - 1) ≡ j.val * (Fintype.card L - 1) [MOD n] :=
      hα.pow_inj (Nat.mod_lt _ (NeZero.pos n)) (Nat.mod_lt _ (NeZero.pos n)) e2
    have e3 := Nat.ModEq.cancel_right_of_coprime hcop e2
    exact hij (ZMod.val_injective n (e3.eq_of_lt_of_lt (ZMod.val_lt i) (ZMod.val_lt j)))

end Distance

section DefSet

variable {M : Type*} [Field M]

/-- **The defining set** `Z = {Q^a : a < m}`: `Q`-closed, of size `m`, disjoint from `-q Z`,
and containing `1`. -/
theorem exists_defSet {q m n : ℕ} [NeZero n] (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hn : ∑ a ∈ range m, (q ^ 2) ^ a = n) {α : M} (hα : IsPrimitiveRoot α n) :
    ∃ Z : Finset (ZMod n), #Z = m ∧
      (∀ k ∈ Z, ∃ k' ∈ Z, zeta α 1 k' = zeta α 1 k ^ (q ^ 2)) ∧
      (∀ k ∈ Z, -((0 : ℕ) : ZMod n) - (q : ZMod n) * k ∉ Z) ∧ (1 : ZMod n) ∈ Z := by
  classical
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hlt : ∀ a < m, (q ^ 2) ^ a < n := fun a ha => hn ▸ pow_lt_geom hq2 hm ha
  refine ⟨(range m).image fun a => (((q ^ 2) ^ a : ℕ) : ZMod n), ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, card_range]
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h := congrArg ZMod.val hab
    simp only at h
    rw [ZMod.val_cast_of_lt (hlt a ha), ZMod.val_cast_of_lt (hlt b hb)] at h
    exact Nat.pow_right_injective (show 2 ≤ q ^ 2 by nlinarith) h
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
    rw [mem_range] at ha
    have hz : ∀ c : ℕ, zeta α 1 ((c : ℕ) : ZMod n) = α ^ c := fun c => by
      rw [zeta, one_mul, pow_val_natCast hα]
    rcases lt_or_ge (a + 1) m with h1 | h1
    · refine ⟨(((q ^ 2) ^ (a + 1) : ℕ) : ZMod n), mem_image.2 ⟨a + 1, mem_range.2 h1, rfl⟩, ?_⟩
      rw [hz, hz, ← pow_mul α, ← pow_succ]
    · refine ⟨(((q ^ 2) ^ 0 : ℕ) : ZMod n), mem_image.2 ⟨0, mem_range.2 (by omega), rfl⟩, ?_⟩
      have ha' : a + 1 = m := by omega
      rw [hz, hz, ← pow_mul α, ← pow_succ, ha', pow_zero, ← geom_mul_add_one hq2 m, hn,
        pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
  · intro k hk hmem
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
    obtain ⟨b, hb, hb'⟩ := mem_image.1 hmem
    rw [mem_range] at ha hb
    apply not_dvd hq hm ha hb
    rw [hn, ← ZMod.natCast_eq_zero_iff]
    push_cast at hb' ⊢
    linear_combination hb'
  · exact mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩

end DefSet

section Codes

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

/-- `n = 1 + q² + ⋯` is `1` in `GF(q)`, hence nonzero. -/
theorem natCast_geom_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (((∑ a ∈ range m, (Fintype.card K ^ 2) ^ a : ℕ)) : K) ≠ 0 := by
  rw [geom_eq_one_add hm]
  push_cast
  simp

/-- The coprimality `gcd(n, q² - 1) = gcd(m, q² - 1)`. -/
theorem coprime_of_coprime {q m : ℕ} (hcop : Nat.Coprime m (q ^ 2 - 1)) :
    Nat.Coprime (∑ a ∈ range m, (q ^ 2) ^ a) (q ^ 2 - 1) := by
  unfold Nat.Coprime
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp_all
  rw [(geom_modEq (Nat.one_le_pow 2 q hq) m).gcd_eq]
  exact hcop

/-- **Perfectness**: `(1 + n (q² - 1)) q^k = q^n` when `k + 2m = n`,
`n = 1 + q² + ⋯ + q^{2(m-1)}`. -/
theorem perfect {q m n k : ℕ} (hq : 1 ≤ q) (hn : ∑ a ∈ range m, (q ^ 2) ^ a = n)
    (hk : k + 2 * m = n) : (1 + n * (q ^ 2 - 1)) * q ^ k = q ^ n := by
  have h := geom_mul_add_one (Nat.one_le_pow 2 q hq) m
  rw [hn] at h
  rw [add_comm 1, h, ← pow_mul, ← pow_add, ← hk, add_comm]

/-- **Perfect quantum Hamming codes over `GF(q)`, `q` odd**: for `m ≥ 2` with
`gcd(m, q² - 1) = 1` and `n = (q^{2m} - 1)/(q² - 1)` there is a `[[n, n - 2m, ≥ 3]]_q` stabilizer
code, meeting the quantum Hamming bound with equality. -/
theorem exists_fieldStabCode {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p)
    [DecidableEq K] (hL : finrank K L = 2) {m n : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hcop : Nat.Coprime m (Fintype.card K ^ 2 - 1))
    (hn : ∑ a ∈ range m, (Fintype.card K ^ 2) ^ a = n) :
    ∃ (S : FieldStabCode p K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * m = n ∧ S.DistGE 3 ∧
      (1 + n * (Fintype.card K ^ 2 - 1)) * Fintype.card K ^ S.numLogicalF hS =
        Fintype.card K ^ n := by
  classical
  cases nonempty_fintype L
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hQ : Fintype.card L = Fintype.card K ^ 2 := ReedSolomon.card_eq_sq hL
  have hnK : ((n : ℕ) : K) ≠ 0 := hn ▸ natCast_geom_ne_zero (by omega)
  have : NeZero ((n : ℕ) : L) :=
    ⟨by rw [← map_natCast (algebraMap K L)]; exact (_root_.map_ne_zero _).2 hnK⟩
  let M := CyclotomicField n L
  have : FiniteDimensional L M := IsCyclotomicExtension.finiteDimensional {n} L M
  have : Finite M := Module.finite_of_finite L
  have hα := IsCyclotomicExtension.zeta_spec n L M
  obtain ⟨Z, hcard, hfrob, hdisj, h1Z⟩ := exists_defSet hq hm hn hα
  have hn1 : n ≠ 1 := by
    have h4 := hn ▸ pow_lt_geom (Q := Fintype.card K ^ 2) (Nat.one_le_pow _ _ (by omega)) hm
      (show 1 < m by omega)
    have : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [pow_one] at h4
    omega
  have hcopn : Nat.Coprime n (Fintype.card L - 1) := by
    rw [hQ, ← hn]
    exact coprime_of_coprime hcop
  obtain ⟨S, hS, h1, h2⟩ := ConstacyclicCode.Quantum.exists_fieldStabCode_of_roots (M := M)
    (L := L) hp hL (lam := 1) one_ne_zero hα (β := 1) (by rw [one_pow, map_one]) (s := 0)
    (by rw [one_pow, pow_zero]) Z (by rw [hQ]; exact hfrob) hdisj (δ := 3)
    fun y hy hroots => three_le_hammingNorm hα hcopn hy (by
      have := hroots 1 h1Z
      rwa [zeta, one_mul, ZMod.val_one'' hn1, pow_one] at this)
  rw [hcard] at h1
  exact ⟨S, hS, h1, h2, perfect (by omega) hn h1⟩

/-- **Perfect quantum Hamming codes over `GF(2^r)`**: for `m ≥ 2` with `gcd(m, q² - 1) = 1` there
is a `[[n, n - 2m, ≥ 3]]_q` code, `n = (q^{2m} - 1)/(q² - 1)`, meeting the quantum Hamming bound
with equality. -/
theorem exists_evenFieldStabCode [Algebra (ZMod 2) K] [DecidableEq K] (hL : finrank K L = 2)
    {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hcop : Nat.Coprime m (Fintype.card K ^ 2 - 1))
    (hn : ∑ a ∈ range m, (Fintype.card K ^ 2) ^ a = n) :
    ∃ (S : EvenFieldStabCode K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * m = n ∧ S.DistGE 3 ∧
      (1 + n * (Fintype.card K ^ 2 - 1)) * Fintype.card K ^ S.numLogicalF hS =
        Fintype.card K ^ n := by
  classical
  cases nonempty_fintype L
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hQ : Fintype.card L = Fintype.card K ^ 2 := ReedSolomon.card_eq_sq hL
  have hnK : ((n : ℕ) : K) ≠ 0 := hn ▸ natCast_geom_ne_zero (by omega)
  have : NeZero ((n : ℕ) : L) :=
    ⟨by rw [← map_natCast (algebraMap K L)]; exact (_root_.map_ne_zero _).2 hnK⟩
  let M := CyclotomicField n L
  have : FiniteDimensional L M := IsCyclotomicExtension.finiteDimensional {n} L M
  have : Finite M := Module.finite_of_finite L
  have hα := IsCyclotomicExtension.zeta_spec n L M
  obtain ⟨Z, hcard, hfrob, hdisj, h1Z⟩ := exists_defSet hq hm hn hα
  have hn1 : n ≠ 1 := by
    have h4 := hn ▸ pow_lt_geom (Q := Fintype.card K ^ 2) (Nat.one_le_pow _ _ (by omega)) hm
      (show 1 < m by omega)
    have : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [pow_one] at h4
    omega
  have hcopn : Nat.Coprime n (Fintype.card L - 1) := by
    rw [hQ, ← hn]
    exact coprime_of_coprime hcop
  obtain ⟨S, hS, h1, h2⟩ := ConstacyclicCode.Quantum.exists_evenFieldStabCode_of_roots (M := M)
    (L := L) hL (lam := 1) one_ne_zero hα (β := 1) (by rw [one_pow, map_one]) (s := 0)
    (by rw [one_pow, pow_zero]) Z (by rw [hQ]; exact hfrob) hdisj (δ := 3)
    fun y hy hroots => three_le_hammingNorm hα hcopn hy (by
      have := hroots 1 h1Z
      rwa [zeta, one_mul, ZMod.val_one'' hn1, pow_one] at this)
  rw [hcard] at h1
  exact ⟨S, hS, h1, h2, perfect (by omega) hn h1⟩

end Codes

end ConstacyclicCode.Quantum.QHamming
