/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.EliasCodes
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Golomb and Rice codes

The Golomb code with parameter `m` encodes `n : ℕ` as the quotient `n / m` in unary
(`1^{n / m} 0`) followed by the remainder `n % m` in `w` fixed-width binary digits, where
`m ≤ 2 ^ w`. The Rice code is the case `m = 2 ^ k`, `w = k`.

* `GolombRice.val_fw`: fixed-width binary `fw w r` decodes to `r % 2 ^ w`;
* `GolombRice.length_golomb`: `|golomb m w n| = n / m + 1 + w`;
* `GolombRice.golomb_injective`, `GolombRice.golomb_prefixFree`: the code is injective and
  prefix-free when `0 < m ≤ 2 ^ w`;
* `GolombRice.kraft_rice`: the Rice code is complete, `∑_{n < 2^k Q} 2^{-|rice k n|} = 1 - 2^{-Q}`.

## References

* S. W. Golomb, *Run-length encodings*, IEEE Trans. Inform. Theory 12 (1966).
* R. F. Rice, *Some practical universal noiseless coding techniques*, JPL (1979).
-/

namespace GolombRice

open List InformationTheory EliasCodes

/-- `w`-digit binary expansion of `r` (most significant bit first; higher bits dropped). -/
def fw : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, r => fw w (r / 2) ++ [decide (r % 2 = 1)]

@[simp] theorem length_fw (w r : ℕ) : (fw w r).length = w := by
  induction w generalizing r with
  | zero => rfl
  | succ w ih => simp [fw, ih]

theorem val_fw (w r : ℕ) : val (fw w r) = r % 2 ^ w := by
  induction w generalizing r with
  | zero => simp [fw, val, Nat.mod_one]
  | succ w ih =>
    rw [fw, val_append_singleton, ih, pow_succ', Nat.mod_mul]
    split_ifs with h <;> simp_all [add_comm]

theorem fw_injOn {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : fw w a = fw w b) : a = b := by
  have := congrArg val h
  rwa [val_fw, val_fw, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The Golomb code with modulus `m` and remainder width `w`. -/
def golomb (m w n : ℕ) : List Bool := replicate (n / m) true ++ false :: fw w (n % m)

/-- The Rice code with parameter `k`. -/
def rice (k n : ℕ) : List Bool := golomb (2 ^ k) k n

theorem length_golomb (m w n : ℕ) : (golomb m w n).length = n / m + 1 + w := by
  simp [golomb]; omega

theorem length_rice (k n : ℕ) : (rice k n).length = n / 2 ^ k + 1 + k := length_golomb _ _ _

/-- Unary prefixes agree when one word is a prefix of the other. -/
theorem unary_eq_of_prefix : ∀ {a b : ℕ} {t t' : List Bool},
    replicate a true ++ false :: t <+: replicate b true ++ false :: t' → a = b ∧ t <+: t'
  | 0, 0, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, b + 1, _, _, h => by simp [replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [replicate_succ] at h
  | a + 1, b + 1, _, _, h => by
    simp only [replicate_succ, cons_append, cons_prefix_cons, true_and] at h
    obtain ⟨h1, h2⟩ := unary_eq_of_prefix h
    exact ⟨by rw [h1], h2⟩

theorem eq_of_prefix {m w a b : ℕ} (hm : 0 < m) (hmw : m ≤ 2 ^ w)
    (h : golomb m w a <+: golomb m w b) : a = b := by
  obtain ⟨hq, hr⟩ := unary_eq_of_prefix h
  have hr' := fw_injOn (lt_of_lt_of_le (Nat.mod_lt _ hm) hmw)
    (lt_of_lt_of_le (Nat.mod_lt _ hm) hmw) (hr.eq_of_length (by simp))
  rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, hq, hr']

theorem golomb_injective {m w : ℕ} (hm : 0 < m) (hmw : m ≤ 2 ^ w) :
    Function.Injective (golomb m w) := fun _ _ h => eq_of_prefix hm hmw (h ▸ prefix_refl _)

/-- **Golomb codes are prefix-free.** -/
theorem golomb_prefixFree {m w : ℕ} (hm : 0 < m) (hmw : m ≤ 2 ^ w) :
    IsPrefixFree (Set.range (golomb m w)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  rw [eq_of_prefix hm hmw h]

theorem rice_prefixFree (k : ℕ) : IsPrefixFree (Set.range (rice k)) :=
  golomb_prefixFree (by positivity) le_rfl

/-- **The Rice code is complete**: its Kraft sum over `n < 2^k Q` is `1 - 2^{-Q}`. -/
theorem kraft_rice (k Q : ℕ) :
    ∑ n ∈ Finset.range (2 ^ k * Q), (1 / 2 : ℝ) ^ (rice k n).length = 1 - (1 / 2) ^ Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    have : ∀ i ∈ Finset.range (2 ^ k), (1 / 2 : ℝ) ^ (rice k (2 ^ k * Q + i)).length =
        (1 / 2) ^ (Q + 1 + k) := fun i hi => by
      rw [length_rice]
      congr 2
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Finset.mem_range.1 hi), add_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      pow_add, pow_add]
    push_cast
    have h2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [show (2 : ℝ) ^ k * ((1 / 2) ^ Q * (1 / 2) ^ 1 * (1 / 2) ^ k) =
      (1 / 2) ^ Q * (1 / 2) ^ 1 * (2 ^ k * (1 / 2) ^ k) by ring, h2]
    ring

end GolombRice
