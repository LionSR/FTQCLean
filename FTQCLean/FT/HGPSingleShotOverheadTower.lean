/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotOverheadStagger
import FTQCLean.FT.Tower.UnencodeSize

/-!
# Polylogarithmic quantities are eventually sublinear

Gottesman's constant-overhead argument needs the ancilla factory to occupy `o(W)` qubits
(`arXiv:1310.2984v3`, Section 7, eqs. (34) and (39)): the blocks have polylogarithmically many
qubits in the width `W` of the logical circuit, and the factory is polynomial in the block size.
This file proves the arithmetic once; `FTQCLean.FT.HGPSingleShotOverheadTowerNoise` applies it to
the Steane unencoding towers.

## Main statements

* `SingleShotCSS.eventually_mul_log_pow_le`: `C (⌊log₂ W⌋ + 1) ^ e ≤ δ W` eventually.
* `SingleShotCSS.eventually_forall_le_polylog`: a polynomial in a quantity bounded by a polylog of
  `W` is eventually at most `δ W`, uniformly in that quantity.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 7, eqs. (34) and (39).
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF FTQCLean ExtractionSchedule SingleShotSpace

open FTQCLean.Tower (cssState towerLevel)
open FTQCLean.Tower.Steane (steaneUnenc)

namespace SingleShotCSS

/-- For every constant `C`, exponent `e` and `δ > 0`, eventually `C (⌊log₂ W⌋ + 1) ^ e ≤ δ W`
(the polylogarithmic factor of Gottesman, arXiv:1310.2984, Section 7, eq. (34), is `o(W)`). -/
theorem eventually_mul_log_pow_le (C e : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, (C : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ e ≤ δ * W := by
  have hC : (0 : ℝ) < C + 1 := by positivity
  set a := δ / (C + 1) with ha
  have ha0 : 0 < a := div_pos hδ hC
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)).eventually
      (Iio_mem_nhds (half_pos ha0)))
  filter_upwards [eventually_ge_atTop (2 ^ L₀)] with W hW
  have hW0 : W ≠ 0 := by have := Nat.one_le_two_pow (n := L₀); omega
  have hLL₀ : L₀ ≤ Nat.log 2 W := Nat.le_log_of_pow_le (by norm_num) hW
  have h2L : (2 : ℝ) ^ Nat.log 2 W ≤ W := by exact_mod_cast Nat.pow_log_le_self 2 hW0
  have h : ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e / 2 ^ (Nat.log 2 W + 1) < a / 2 :=
    hL₀ (Nat.log 2 W + 1) (by omega)
  push_cast at h
  rw [div_lt_iff₀ (by positivity), pow_succ] at h
  have hlog : ((Nat.log 2 W : ℝ) + 1) ^ e ≤ a * W := by
    calc ((Nat.log 2 W : ℝ) + 1) ^ e ≤ a / 2 * (2 ^ Nat.log 2 W * 2) := h.le
      _ = a * 2 ^ Nat.log 2 W := by ring
      _ ≤ a * W := by gcongr
  have hCa : (C : ℝ) * a ≤ δ := by
    rw [ha, mul_div_assoc', div_le_iff₀ hC]
    nlinarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hW' : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  calc (C : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ e ≤ C * (a * W) := by gcongr
    _ = (C * a) * W := by ring
    _ ≤ δ * W := by gcongr

/-- **A polynomial in a polylogarithmically bounded quantity is eventually at most `δ W`**:
for constants `K₀ a C b` and `δ > 0`, eventually in `W`, every `N ≤ K₀ (⌊log₂ W⌋ + 1) ^ a` has
`C (N + 1) ^ b ≤ δ W` (the ancilla factories on polylogarithmic blocks are `o(W)`, Gottesman,
arXiv:1310.2984, Section 7, eqs. (34) and (39)). -/
theorem eventually_forall_le_polylog (K₀ a C b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, ∀ N : ℕ, N ≤ K₀ * (Nat.log 2 W + 1) ^ a →
      ((C * (N + 1) ^ b : ℕ) : ℝ) ≤ δ * W := by
  filter_upwards [eventually_mul_log_pow_le (C * (K₀ + 1) ^ b) (a * b) hδ] with W hW N hN
  have hX : 1 ≤ (Nat.log 2 W + 1) ^ a := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hN1 : N + 1 ≤ (K₀ + 1) * (Nat.log 2 W + 1) ^ a := by nlinarith
  have hnat : C * (N + 1) ^ b ≤ C * (K₀ + 1) ^ b * (Nat.log 2 W + 1) ^ (a * b) := by
    calc C * (N + 1) ^ b ≤ C * ((K₀ + 1) * (Nat.log 2 W + 1) ^ a) ^ b := by gcongr
      _ = C * (K₀ + 1) ^ b * (Nat.log 2 W + 1) ^ (a * b) := by rw [mul_pow, ← pow_mul]; ring
  calc ((C * (N + 1) ^ b : ℕ) : ℝ)
      ≤ ((C * (K₀ + 1) ^ b * (Nat.log 2 W + 1) ^ (a * b) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = ((C * (K₀ + 1) ^ b : ℕ) : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ (a * b) := by push_cast; ring
    _ ≤ δ * W := hW

end SingleShotCSS
