/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.OverheadStagger
import FTQCLean.FT.Tower.Unencode.Size

/-!
# Polynomials in a polylogarithmically bounded quantity

Gottesman's constant-overhead argument needs the ancilla factory to occupy `o(W)` qubits
(`arXiv:1310.2984v3`, Section 7, eqs. (34) and (39)): the blocks have polylogarithmically many
qubits in the scale `V` of the computation, and the factory is polynomial in the block size.
This file proves the arithmetic once: a polynomial in a block size `N ≤ K₀ (⌊log₂ V⌋ + 1) ^ a` is
at most a constant times a power of `⌊log₂ V⌋ + 1`, which `SingleShotCSS.Scale`
(`FTQCLean.FT.ConstantOverhead.HGP.Overhead.Scale`) then bounds by the count `W` or by `ε V`.
`FTQCLean.FT.ConstantOverhead.HGP.Overhead.OverheadTowerNoise` applies it to the Steane unencoding
towers.

## Main statements

* `SingleShotCSS.mul_succ_pow_le_polylog`: `C (N + 1) ^ b ≤ C (K₀ + 1) ^ b (⌊log₂ V⌋ + 1) ^ (a b)`
  for every `N ≤ K₀ (⌊log₂ V⌋ + 1) ^ a`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 7, eqs. (34) and (39).
-/

namespace SingleShotCSS

/-- **A polynomial in a polylogarithmically bounded quantity is polylogarithmic**: for constants
`K₀ a C b`, every `N ≤ K₀ (⌊log₂ V⌋ + 1) ^ a` has
`C (N + 1) ^ b ≤ C (K₀ + 1) ^ b (⌊log₂ V⌋ + 1) ^ (a b)` (the ancilla factories on
polylogarithmic blocks, Gottesman, arXiv:1310.2984, Section 7, eqs. (34) and (39)). -/
theorem mul_succ_pow_le_polylog {K₀ a C b N V : ℕ} (hN : N ≤ K₀ * (Nat.log 2 V + 1) ^ a) :
    C * (N + 1) ^ b ≤ C * (K₀ + 1) ^ b * (Nat.log 2 V + 1) ^ (a * b) := by
  have hX : 1 ≤ (Nat.log 2 V + 1) ^ a := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hN1 : N + 1 ≤ (K₀ + 1) * (Nat.log 2 V + 1) ^ a := by nlinarith
  calc C * (N + 1) ^ b ≤ C * ((K₀ + 1) * (Nat.log 2 V + 1) ^ a) ^ b := by gcongr
    _ = C * (K₀ + 1) ^ b * (Nat.log 2 V + 1) ^ (a * b) := by rw [mul_pow, ← pow_mul]; ring

end SingleShotCSS
