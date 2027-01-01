/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Random

/-!
# Families of hypergraph-product codes with single-shot decoding

The constant-overhead theorems of `FTQCLean/FT/ConstantOverhead/HGP/` use four properties of the
codes `hgp (H m) (H m)` along a family `m ↦ H m` of classical check matrices, and nothing else:

* **bounded degree**: every bit and every check of `H m` has degree at most `D`, uniformly in `m`;
* **single-shot key**: `hgp (H m) (H m)` satisfies the good-flip hypothesis `SingleShot.Key`
  with `K = 5` below a width `W_m ≥ (11 + 10 D) (m + 1)`, and its `Z`-distance is at least `W_m`
  (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Lemma 18 and Theorem 1);
* **rate**: `hgp (H m) (H m)` has at least `k_m ≥ R N_m` logical qubits, `N_m` its number of
  data qubits, for a constant `R > 0`, and its data qubits together with the syndrome ancillas
  of both check types number at most `Ω k_m`;
* **polynomial block size**: `N_m ≤ C (m + 1)²`.

`SingleShotCSSFamily κ ι D R` bundles these. The threshold, the failure bound for polynomially
long circuits and the overhead count are proved once for any such family
(`SingleShotCSSFamily.polylog_blocks_gates_meas` in
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/PolylogBlocks.lean`,
`SingleShotCSSFamily.polylog_blocks_teleport` in
`FTQCLean/FT/ConstantOverhead/HGP/Teleportation/Teleport.lean`,
`SingleShotCSSFamily.constant_overhead_main` in
`FTQCLean/FT/ConstantOverhead/HGP/MainTheorem.lean`). The Gallager codes
(`SingleShotCSS.gallagerSSFamily`) and the random lifts (`SingleShotCSS.liftSSFamily` in
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/LiftOverhead.lean`) are instances. This is Gottesman's
requirement on the code family of his constant-overhead scheme (arXiv:1310.2984, Section 5), in the
single-shot form of Fawzi, Grospellier and Leverrier.

## Main definitions

* `SingleShotCSSFamily`: the family interface.
* `SingleShotCSSFamily.k_le_card`: `k_m ≤ N_m`.
* `SingleShotCSSFamily.card_prod_le_card`: one block has at most `N_m` checks of each type.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 5;
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, arXiv:1808.03821, Lemma 18 and Theorem 1.
-/

open Finset SingleShot HGPSSF

/-- **A family of hypergraph-product codes with single-shot decoding.** Member `m` is the code
`hgp (H m) (H m)` of a check matrix `H m : Matrix (κ m) (ι m) F2`. The bits and checks of every
`H m` have degree at most `D ≥ 1`; `hgp (H m) (H m)` satisfies `SingleShot.Key` with `K = 5` below
the width `W_m ≥ (11 + 10 D) (m + 1)` and has `Z`-distance at least `W_m`; it has at least
`k_m > 0` logical qubits with `R N_m ≤ k_m` for its number `N_m` of data qubits and a rate
`R > 0`; its data qubits and syndrome ancillas of both types number at most `Ω k_m`; and
`N_m ≤ C (m + 1)²` (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1; Gottesman,
arXiv:1310.2984, Section 5). -/
structure SingleShotCSSFamily (κ ι : ℕ → Type) [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
    [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] (D : ℕ) (R : ℝ) where
  /-- The classical check matrices. -/
  H : ∀ m, Matrix (κ m) (ι m) F2
  /-- The degree bound is positive. -/
  one_le_deg : 1 ≤ D
  /-- Every bit has degree at most `D`. -/
  card_cn_le : ∀ m j, #(FlipDecoder.nbr (H m) j) ≤ D
  /-- Every check has degree at most `D`. -/
  card_rn_le : ∀ m i, #(rn (H m) i) ≤ D
  /-- The width below which the single-shot key holds. -/
  width : ℕ → ℕ
  /-- The width grows linearly in `m`, with slope `11 + 10 D`. -/
  width_ge : ∀ m, (11 + 10 * D) * (m + 1) ≤ width m
  /-- The single-shot key (FGL Lemma 18). -/
  key : ∀ m, Key (hgpHX (H m) (H m)) (gen (H m)) (stab (H m)) 5 (width m)
  /-- The `Z`-distance is at least the width. -/
  zDistGE : ∀ m, (CSSCode.hgp (H m) (H m)).ZDistGE (width m)
  /-- A lower bound on the number of logical qubits. -/
  k : ℕ → ℕ
  /-- Every member encodes a logical qubit. -/
  k_pos : ∀ m, 0 < k m
  /-- `k m` logical qubits. -/
  k_le_numLogical : ∀ m, k m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical
  /-- The rate is positive. -/
  rate_pos : 0 < R
  /-- The rate: `R N_m ≤ k_m`. -/
  rate_le : ∀ m, R * Fintype.card (Qb (κ m) (ι m)) ≤ k m
  /-- The block-size constant `C`. -/
  sizeConst : ℕ
  /-- The block size grows at most quadratically: `N_m ≤ C (m + 1)²`. -/
  card_le : ∀ m, Fintype.card (Qb (κ m) (ι m)) ≤ sizeConst * (m + 1) ^ 2
  /-- The overhead constant `Ω`. -/
  overhead : ℝ
  /-- Data qubits and syndrome ancillas of both types number at most `Ω k_m`. -/
  card_total_le : ∀ m, ((Fintype.card (Qb (κ m) (ι m)) + Fintype.card (κ m × ι m) +
    Fintype.card (ι m × κ m) : ℕ) : ℝ) ≤ overhead * k m

namespace SingleShotCSSFamily

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- `k_m ≤ N_m`: a stabilizer code has at most as many logical qubits as qubits. -/
theorem k_le_card (F : SingleShotCSSFamily κ ι D R) (m : ℕ) :
    F.k m ≤ Fintype.card (Qb (κ m) (ι m)) :=
  (F.k_le_numLogical m).trans (Nat.sub_le _ _)

/-- `0 < N_m`. -/
theorem card_pos (F : SingleShotCSSFamily κ ι D R) (m : ℕ) :
    0 < Fintype.card (Qb (κ m) (ι m)) :=
  (F.k_pos m).trans_le (F.k_le_card m)

/-- The block-size constant is positive. -/
theorem sizeConst_pos (F : SingleShotCSSFamily κ ι D R) : 0 < F.sizeConst := by
  have h := (F.card_pos 0).trans_le (F.card_le 0)
  rw [zero_add, one_pow, mul_one] at h
  exact h

end SingleShotCSSFamily

/-- A block of `hgp H H` has at most as many checks of each type as data qubits:
`|κ| |ι| ≤ |ι|² + |κ|²`. -/
theorem SingleShotCSSFamily.card_prod_le_card (κ ι : Type*) [Fintype κ] [Fintype ι] :
    Fintype.card (κ × ι) ≤ Fintype.card (Qb κ ι) := by
  simp only [Qb, Fintype.card_sum, Fintype.card_prod]
  nlinarith [sq_nonneg ((Fintype.card κ : ℤ) - Fintype.card ι), Nat.zero_le (Fintype.card κ),
    Nat.zero_le (Fintype.card ι)]
