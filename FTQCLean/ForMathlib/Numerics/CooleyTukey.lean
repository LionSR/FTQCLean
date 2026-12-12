/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# The Cooley–Tukey fast Fourier transform

Over any commutative ring, write the length-`N` discrete Fourier transform with root `ω` as
`dft N ω x k = ∑_{j < N} x j ω^{jk}`.

* `dft_two_mul` (**Danielson–Lanczos lemma**): a length-`2n` DFT is an even-index DFT plus
  `ω^k` times an odd-index DFT, both of length `n` with root `ω²`;
* `dft_add_half` (**butterfly**): if `ω^n = -1`, the outputs `k` and `k + n` share the two
  half-length transforms, `X(k+n) = E(k) - ω^k O(k)`;
* `fft`: the recursive radix-2 algorithm; `fft_eq_dft`: it computes the DFT of length `2^m`;
* `cost`: its arithmetic count `cost (m+1) = 2 cost m + 2^(m+1)`, and `cost_eq`:
  `cost m = m 2^m`, i.e. `O(N log N)` against `N²` for the direct sum.

## References

* J. W. Cooley, J. W. Tukey, *An algorithm for the machine calculation of complex Fourier
  series*, Math. Comp. 19 (1965).
-/

open Finset

namespace CooleyTukey

variable {R : Type*} [CommRing R]

/-- The discrete Fourier transform of length `N` with root `ω`. -/
def dft (N : ℕ) (ω : R) (x : ℕ → R) (k : ℕ) : R := ∑ j ∈ range N, x j * ω ^ (j * k)

/-- Splitting a sum over `range (2n)` by parity. -/
theorem sum_range_two_mul (f : ℕ → R) (n : ℕ) :
    ∑ j ∈ range (2 * n), f j = ∑ j ∈ range n, f (2 * j) + ∑ j ∈ range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

/-- **Danielson–Lanczos lemma**. -/
theorem dft_two_mul (n : ℕ) (ω : R) (x : ℕ → R) (k : ℕ) :
    dft (2 * n) ω x k =
      dft n (ω ^ 2) (fun j => x (2 * j)) k + ω ^ k * dft n (ω ^ 2) (fun j => x (2 * j + 1)) k := by
  unfold dft
  rw [sum_range_two_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [← pow_mul]; ring_nf
  · refine sum_congr rfl fun j _ => ?_
    rw [← pow_mul, show (2 * j + 1) * k = 2 * (j * k) + k by ring, pow_add, pow_mul]
    ring

/-- The half-length transforms are `n`-periodic in `k` when `(ω²)^n = 1`. -/
theorem dft_add_period {n : ℕ} {η : R} (hη : η ^ n = 1) (x : ℕ → R) (k : ℕ) :
    dft n η x (k + n) = dft n η x k := by
  unfold dft
  refine sum_congr rfl fun j _ => ?_
  rw [show j * (k + n) = j * k + n * j by ring, pow_add, pow_mul η n, hη, one_pow, mul_one]

/-- **The butterfly**: outputs `k` and `k + n` from the same two half transforms. -/
theorem dft_add_half {n : ℕ} {ω : R} (hω : ω ^ n = -1) (x : ℕ → R) (k : ℕ) :
    dft (2 * n) ω x (k + n) =
      dft n (ω ^ 2) (fun j => x (2 * j)) k - ω ^ k * dft n (ω ^ 2) (fun j => x (2 * j + 1)) k := by
  have h2 : (ω ^ 2) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω]; ring
  rw [dft_two_mul, dft_add_period h2, dft_add_period h2, pow_add, hω]
  ring

/-- The recursive radix-2 FFT of length `2^m`. -/
def fft : ℕ → R → (ℕ → R) → ℕ → R
  | 0, _, x, _ => x 0
  | m + 1, ω, x, k =>
      fft m (ω ^ 2) (fun j => x (2 * j)) k + ω ^ k * fft m (ω ^ 2) (fun j => x (2 * j + 1)) k

/-- **Correctness of the FFT**. -/
theorem fft_eq_dft (m : ℕ) : ∀ (ω : R) (x : ℕ → R) (k : ℕ), fft m ω x k = dft (2 ^ m) ω x k := by
  induction m with
  | zero => intro ω x k; simp [fft, dft]
  | succ m ih =>
    intro ω x k
    rw [fft, ih, ih, show 2 ^ (m + 1) = 2 * 2 ^ m by ring, dft_two_mul]

/-- Arithmetic cost of computing all `2^m` outputs: two half transforms plus one butterfly
(one multiplication and one addition, shared by two outputs) per output pair. -/
def cost : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * cost m + 2 ^ (m + 1)

theorem cost_eq (m : ℕ) : cost m = m * 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [cost, ih]; ring

end CooleyTukey
