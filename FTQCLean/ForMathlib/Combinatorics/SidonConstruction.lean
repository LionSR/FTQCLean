/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SidonSets
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# The Erdős–Turán construction of dense Sidon sets

**Theorem** (`isSidon`, Erdős–Turán 1941). For an odd prime `p`, the set
`A_p = {2pk + (k² mod p) : 0 ≤ k < p}` is a Sidon set. It has `p` elements (`card_A`), all
below `2p²` (`lt_of_mem_A`), so `[0, n)` contains Sidon sets of size `≈ √(n/2)`: the
`√n` order of the upper bounds in `FTQCLean.ForMathlib.Combinatorics.SidonSets` is right.

**Proof.** Since the residues lie in `[0, p)`, a coincidence `a_i + a_j = a_k + a_l` forces
`i + j = k + l` and `i² + j² ≡ k² + l² (mod p)`; hence `2ij ≡ 2kl`, so
`(i - k)(i - l) ≡ 0 (mod p)`, and `{i, j} = {k, l}`.

## References

* P. Erdős, P. Turán, *On a problem of Sidon in additive number theory, and on some related
  problems*, J. London Math. Soc. 16 (1941).
* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*,
  Electron. J. Combin. (2004).
-/

open Finset

namespace SidonConstruction

open SidonSets

variable {p : ℕ} [hp : Fact p.Prime]

/-- The Erdős–Turán element `2pk + (k² mod p)`. -/
def f (p k : ℕ) : ℕ := 2 * p * k + k ^ 2 % p

/-- The Erdős–Turán Sidon set `{2pk + (k² mod p) : k < p}`. -/
def A (p : ℕ) : Finset ℕ := (range p).image (f p)

theorem f_div (k : ℕ) : f p k / (2 * p) = k := by
  have : k ^ 2 % p < 2 * p := by
    have := Nat.mod_lt (k ^ 2) hp.out.pos; omega
  rw [f, add_comm, Nat.add_mul_div_left _ _ (by have := hp.out.pos; omega), Nat.div_eq_of_lt this,
    zero_add]

theorem f_add_div (i j : ℕ) : (f p i + f p j) / (2 * p) = i + j := by
  have : i ^ 2 % p + j ^ 2 % p < 2 * p := by
    have := Nat.mod_lt (i ^ 2) hp.out.pos; have := Nat.mod_lt (j ^ 2) hp.out.pos; omega
  have e : f p i + f p j = i ^ 2 % p + j ^ 2 % p + 2 * p * (i + j) := by unfold f; ring
  rw [e, Nat.add_mul_div_left _ _ (by have := hp.out.pos; omega), Nat.div_eq_of_lt this, zero_add]

theorem f_injOn : Set.InjOn (f p) (range p : Set ℕ) := fun i _ k _ h => by
  rw [← f_div (p := p) i, h, f_div]

theorem card_A : #(A p) = p := by
  rw [A, card_image_of_injOn f_injOn, card_range]

theorem lt_of_mem_A {a : ℕ} (ha : a ∈ A p) : a < 2 * p ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := mem_image.1 ha
  have hk := mem_range.1 hk
  have := Nat.mod_lt (k ^ 2) hp.out.pos
  have : 2 * p * k + 2 * p ≤ 2 * p * p := by
    rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hk
  have e : 2 * p ^ 2 = 2 * p * p := by ring
  unfold f; rw [e]; omega

theorem eq_of_lt {a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b p).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **Erdős–Turán**: for an odd prime `p`, `{2pk + (k² mod p) : k < p}` is a Sidon set. -/
theorem isSidon (hp2 : p ≠ 2) : IsSidon (A p) := by
  intro a ha b hb c hc d hd habcd
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hd
  rw [mem_range] at hi hj hk hl
  have hsum : i + j = k + l := by rw [← f_add_div (p := p), habcd, f_add_div]
  have hres : i ^ 2 % p + j ^ 2 % p = k ^ 2 % p + l ^ 2 % p := by
    unfold f at habcd
    have : 2 * p * i + 2 * p * j = 2 * p * k + 2 * p * l := by rw [← mul_add, ← mul_add, hsum]
    omega
  have hs : (i : ZMod p) + j = k + l := by exact_mod_cast congrArg (fun n : ℕ => (n : ZMod p)) hsum
  have hq : (i : ZMod p) ^ 2 + j ^ 2 = k ^ 2 + l ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod p)) hres
    simpa [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  have hprod : (i : ZMod p) * j = k * l := by
    have : (2 : ZMod p) * (i * j) = 2 * (k * l) := by
      linear_combination (↑i + ↑j + ↑k + ↑l) * hs - hq
    exact mul_left_cancel₀ h2 this
  have hzero : ((i : ZMod p) - k) * (i - l) = 0 := by
    linear_combination (↑i : ZMod p) * hs - hprod
  rcases mul_eq_zero.1 hzero with h | h
  · have hik : i = k := eq_of_lt hi hk (sub_eq_zero.1 h)
    left; exact ⟨by rw [hik], by rw [show j = l by omega]⟩
  · have hil : i = l := eq_of_lt hi hl (sub_eq_zero.1 h)
    right; exact ⟨by rw [hil], by rw [show j = k by omega]⟩

/-- So `[0, 2p²)` contains a Sidon set of size `p`, i.e. `[0, n)` contains Sidon sets of size
`≈ √(n/2)`, matching `SidonSets.card_mul_pred_le` up to a constant. -/
theorem exists_sidon (hp2 : p ≠ 2) :
    ∃ S : Finset ℕ, IsSidon S ∧ #S = p ∧ ∀ a ∈ S, a < 2 * p ^ 2 :=
  ⟨A p, isSidon hp2, card_A, fun _ => lt_of_mem_A⟩

end SidonConstruction
