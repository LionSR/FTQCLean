/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HashingBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Degenerate codes beat the hashing bound

The hashing bound (`StabCode.hashing_bound_depolarizing`) gives the rate `1 - H(p)` with
`H(p) = h(p) + p log₂ 3` for the depolarizing channel; it vanishes at `p ≈ 0.1893`. DiVincenzo,
Shor and Smolin observed that *degenerate* codes do better: concatenate an inner repetition
code with an outer random stabilizer code. The inner code turns `m` uses of the channel into a
channel on one logical qubit whose output also reveals the inner syndrome `s` to the receiver.
Many physical errors have the same syndrome and the same logical effect (they differ by inner
stabilizers), so the logical error `L` given the syndrome is much less random than the physical
error: hashing on the outer level achieves the rate

  `R_DSS = (1 - H(L | S)) / m`   qubits per channel use,

where `H(L | S) = H(S, L) - H(S)` is the conditional entropy in bits of the logical error class
given the inner syndrome.

This file formalizes the rate formula for the three-qubit repetition code (stabilizers
`Z₁Z₂`, `Z₂Z₃`) and proves that it beats hashing:

* the joint distribution of the inner syndrome `s` and the logical class `L = (L_X, L_Z)` is the
  push-forward of the independent depolarizing distribution on three qubits under
  `e ↦ (x₁ + x₂, x₂ + x₃; x₁, z₁ + z₂ + z₃)` (`StabCode.repJoint`), which is a complete invariant
  of the error modulo the stabilizer group;
* its closed form (`StabCode.repJoint_apply`), in terms of `u = 1 - 2p/3` and `v = 1 - 4p/3`;
* at `p = 0.19` the hashing rate is negative, `H₂(p) > 1`
  (`StabCode.log_two_lt_entropy_depolarizing`), while the degenerate rate is positive,
  `H₂(L | S) < 1` (`StabCode.repCondEntropy_lt_log_two`). So `R_DSS(0.19) > 0 > 1 - H(0.19)`
  (`StabCode.hashingRate_neg_lt_dssRate`).

The numerical part uses certified bounds on logarithms: `log (1 + a)` is enclosed between the
partial sums of its series in `y = a/(a + 2)` and the same partial sums plus a geometric tail
(`StabCode.log_one_add_mem_Icc`), and `log 2` is known to ten digits (Mathlib). The margins are
`3.2 · 10⁻⁴` and `1.8 · 10⁻³` nats.

**Scope:** the achievability of `R_DSS` (the hashing bound with the syndrome as side
information at the receiver, applied to the outer code of the concatenation) is the theorem of
DiVincenzo–Shor–Smolin and is not formalized here; this file proves the rate formula's
ingredients and the comparison.

Sources: D. P. DiVincenzo, P. W. Shor, J. A. Smolin, *Quantum-channel capacity of very noisy
channels*, Phys. Rev. A 57 (1998) 830; P. W. Shor, J. A. Smolin, *Quantum error-correcting codes
need not completely reveal the error syndrome*, arXiv:quant-ph/9604006; G. Smith, J. A. Smolin,
*Degenerate quantum codes for Pauli channels*, Phys. Rev. Lett. 98 (2007) 030501;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Chapter 19.

## Main definitions

* `StabCode.repSyndrome`, `StabCode.repLogical`: syndrome and logical class of a three-qubit
  Pauli error for the repetition code.
* `StabCode.repJoint p`, `StabCode.repSyndromeDist p`: their joint and marginal distributions.
* `StabCode.repCondEntropy p`: `H(L | S)` in nats; `StabCode.dssRate p`,
  `StabCode.hashingRate p`.

## Main statements

* `StabCode.log_one_add_mem_Icc`: two-sided series bounds for `log (1 + a)`.
* `StabCode.repJoint_apply`, `StabCode.repSyndromeDist_apply`: the closed forms of the joint
  and syndrome distributions; `StabCode.entropy_repJoint`, `StabCode.entropy_repSyndromeDist`.
* `StabCode.log_two_lt_entropy_depolarizing`, `StabCode.not_hashing_hypothesis`: at `p = 0.19`
  the hashing bound gives no positive rate.
* `StabCode.repCondEntropy_lt_log_two`, `StabCode.hashingRate_neg_lt_dssRate`: degenerate
  coding beats hashing at `p = 0.19`.
-/

open Finset Real

namespace StabCode

/-! ### Certified bounds on logarithms -/

/-- The partial sums of the series `log (1 + a) = 2 ∑_k y^{2k+1}/(2k+1)`, `y = a/(a + 2)`. -/
noncomputable def logPartial (a : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * (a / (a + 2)) ^ (2 * k + 1)

/-- The geometric bound `2 y^{2n+1} / (1 - y²)` on the tail of the series. -/
noncomputable def logTail (a : ℝ) (n : ℕ) : ℝ :=
  2 * (a / (a + 2)) ^ (2 * n + 1) / (1 - (a / (a + 2)) ^ 2)

/-- **Two-sided bounds for `log (1 + a)`**: the partial sums of the series in `y = a/(a + 2)`
are lower bounds, and adding the geometric tail bound gives upper bounds. -/
theorem log_one_add_mem_Icc {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    logPartial a n ≤ Real.log (1 + a) ∧ Real.log (1 + a) ≤ logPartial a n + logTail a n := by
  set y := a / (a + 2) with hy
  have hy0 : 0 ≤ y := div_nonneg ha (by linarith)
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsum := Real.hasSum_log_one_add ha
  set f : ℕ → ℝ := fun k ↦ 2 * (1 / (2 * (k : ℝ) + 1)) * y ^ (2 * k + 1) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  refine ⟨sum_le_hasSum (range n) (fun k _ ↦ hf0 k) hsum, ?_⟩
  -- the tail
  have htail := (hasSum_nat_add_iff' n).mpr hsum
  have hgeom : HasSum (fun k : ℕ ↦ 2 * y ^ (2 * n + 1) * (y ^ 2) ^ k)
      (2 * y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg y) (by nlinarith)).mul_left _
  have hle : ∀ k, f (k + n) ≤ 2 * y ^ (2 * n + 1) * (y ^ 2) ^ k := fun k ↦ by
    have h1 : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ ((k + n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h2 : y ^ (2 * (k + n) + 1) = y ^ (2 * n + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]
      ring_nf
    simp only [hf, h2]
    have h3 : 0 ≤ y ^ (2 * n + 1) * (y ^ 2) ^ k := by positivity
    nlinarith
  have := hasSum_le hle htail hgeom
  have hT : logTail a n = 2 * y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹ := by
    rw [logTail, ← hy, div_eq_mul_inv]
  rw [hT]
  unfold logPartial
  rw [← hy]
  linarith

/-- Bounds for `log x` from a power-of-two scaling `2^k x = 1 + a` and the series bounds. -/
theorem log_mem_of_scaling {x a : ℝ} (k : ℕ) (hx : x * 2 ^ k = 1 + a) (ha : 0 ≤ a) (n : ℕ)
    {L U : ℝ} (hL : L ≤ logPartial a n - k * 0.6931471808)
    (hU : logPartial a n + logTail a n - k * 0.6931471803 ≤ U) :
    L ≤ Real.log x ∧ Real.log x ≤ U := by
  have hxpos : 0 < x := by
    have : 0 < x * 2 ^ k := by rw [hx]; linarith
    exact pos_of_mul_pos_left this (by positivity)
  have hlog : Real.log x = Real.log (1 + a) - k * Real.log 2 := by
    rw [← hx, Real.log_mul hxpos.ne' (by positivity), Real.log_pow]
    ring
  obtain ⟨h1, h2⟩ := log_one_add_mem_Icc ha n
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [hlog]
  constructor <;> nlinarith

/-! ### The three-qubit repetition code under depolarizing noise -/

/-- A Pauli error `(x, z)` on each of three qubits. -/
abbrev Err3 : Type := (F2 × F2) × (F2 × F2) × (F2 × F2)

/-- The syndrome of the repetition code with stabilizers `Z₁Z₂`, `Z₂Z₃`: the parities
`x₁ + x₂`, `x₂ + x₃` of the bit flips. -/
def repSyndrome (e : Err3) : F2 × F2 :=
  (e.1.1 + e.2.1.1, e.2.1.1 + e.2.2.1)

/-- The logical class of a three-qubit error relative to the stabilizer group
`{I, Z₁Z₂, Z₂Z₃, Z₁Z₃}`: the bit flip `x₁` of the first qubit (which, with the syndrome,
determines the bit-flip pattern, `X̄ = XXX`) and the parity `z₁ + z₂ + z₃` of the phase flips
(`Z̄ = Z`, as the stabilizers flip phases in pairs). Together with the syndrome it determines
the error up to a stabilizer. -/
def repLogical (e : Err3) : F2 × F2 :=
  (e.1.1, e.1.2 + e.2.1.2 + e.2.2.2)

/-- The probability of a three-qubit error under independent depolarizing noise. -/
noncomputable def errProb3 (p : ℝ) (e : Err3) : ℝ :=
  depolarizingDist p e.1 * depolarizingDist p e.2.1 * depolarizingDist p e.2.2

/-- The joint distribution of the syndrome and the logical class: the push-forward of the
independent depolarizing distribution. -/
noncomputable def repJoint (p : ℝ) (sL : (F2 × F2) × (F2 × F2)) : ℝ :=
  ∑ e : Err3, if (repSyndrome e, repLogical e) = sL then errProb3 p e else 0

/-- The distribution of the syndrome. -/
noncomputable def repSyndromeDist (p : ℝ) (s : F2 × F2) : ℝ :=
  ∑ L, repJoint p (s, L)

/-- The conditional entropy `H(L | S) = H(S, L) - H(S)` of the logical class given the
syndrome, in natural units. -/
noncomputable def repCondEntropy (p : ℝ) : ℝ :=
  IIDProb.entropy (repJoint p) - IIDProb.entropy (repSyndromeDist p)

/-- The DiVincenzo–Shor–Smolin rate `(1 - H₂(L | S))/3` of the three-qubit repetition code
concatenated with an outer hashing code, in qubits per channel use. -/
noncomputable def dssRate (p : ℝ) : ℝ :=
  (1 - repCondEntropy p / Real.log 2) / 3

/-- The hashing rate `1 - H₂(p)` of the depolarizing channel. -/
noncomputable def hashingRate (p : ℝ) : ℝ :=
  1 - IIDProb.entropy (depolarizingDist p) / Real.log 2

/-- The probability that no qubit is bit-flipped and the phase flips have even parity. -/
noncomputable def repA (p : ℝ) : ℝ := ((1 - 2 * p / 3) ^ 3 + (1 - 4 * p / 3) ^ 3) / 2
/-- The probability that no qubit is bit-flipped and the phase flips have odd parity. -/
noncomputable def repB (p : ℝ) : ℝ := ((1 - 2 * p / 3) ^ 3 - (1 - 4 * p / 3) ^ 3) / 2
/-- The probability of three bit flips with a given phase parity. -/
noncomputable def repC (p : ℝ) : ℝ := 4 * p ^ 3 / 27
/-- The probability of one given bit flip with a given phase parity. -/
noncomputable def repD (p : ℝ) : ℝ := (1 - 2 * p / 3) ^ 2 * p / 3
/-- The probability of two given bit flips with a given phase parity. -/
noncomputable def repE (p : ℝ) : ℝ := 2 * (1 - 2 * p / 3) * p ^ 2 / 9

/-- The closed form of the joint distribution of syndrome and logical class. -/
noncomputable def repJointClosed (p : ℝ) (sL : (F2 × F2) × (F2 × F2)) : ℝ :=
  if sL.1 = (0, 0) then (if sL.2.1 = 0 then (if sL.2.2 = 0 then repA p else repB p) else repC p)
  else if sL.1 = (1, 0) then (if sL.2.1 = 1 then repD p else repE p)
  else (if sL.2.1 = 0 then repD p else repE p)

private theorem F2_one_add_one : (1 : F2) + 1 = 0 := rfl

private theorem F2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem repJoint_0000 (p : ℝ) :
    repJoint p ((0, 0), (0, 0)) = repA p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repA, F2_one_add_one]
  ring

private theorem repJoint_0001 (p : ℝ) :
    repJoint p ((0, 0), (0, 1)) = repB p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repB, F2_one_add_one]
  ring

private theorem repJoint_0010 (p : ℝ) :
    repJoint p ((0, 0), (1, 0)) = repC p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repC, F2_one_add_one]
  ring

private theorem repJoint_0011 (p : ℝ) :
    repJoint p ((0, 0), (1, 1)) = repC p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repC, F2_one_add_one]
  ring

private theorem repJoint_0100 (p : ℝ) :
    repJoint p ((0, 1), (0, 0)) = repD p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repD, F2_one_add_one]
  ring

private theorem repJoint_0101 (p : ℝ) :
    repJoint p ((0, 1), (0, 1)) = repD p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repD, F2_one_add_one]
  ring

private theorem repJoint_0110 (p : ℝ) :
    repJoint p ((0, 1), (1, 0)) = repE p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repE, F2_one_add_one]
  ring

private theorem repJoint_0111 (p : ℝ) :
    repJoint p ((0, 1), (1, 1)) = repE p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repE, F2_one_add_one]
  ring

private theorem repJoint_1000 (p : ℝ) :
    repJoint p ((1, 0), (0, 0)) = repE p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repE, F2_one_add_one]
  ring

private theorem repJoint_1001 (p : ℝ) :
    repJoint p ((1, 0), (0, 1)) = repE p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repE, F2_one_add_one]
  ring

private theorem repJoint_1010 (p : ℝ) :
    repJoint p ((1, 0), (1, 0)) = repD p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repD, F2_one_add_one]
  ring

private theorem repJoint_1011 (p : ℝ) :
    repJoint p ((1, 0), (1, 1)) = repD p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repD, F2_one_add_one]
  ring

private theorem repJoint_1100 (p : ℝ) :
    repJoint p ((1, 1), (0, 0)) = repD p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repD, F2_one_add_one]
  ring

private theorem repJoint_1101 (p : ℝ) :
    repJoint p ((1, 1), (0, 1)) = repD p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repD, F2_one_add_one]
  ring

private theorem repJoint_1110 (p : ℝ) :
    repJoint p ((1, 1), (1, 0)) = repE p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repE, F2_one_add_one]
  ring

private theorem repJoint_1111 (p : ℝ) :
    repJoint p ((1, 1), (1, 1)) = repE p := by
  simp only [repJoint, Fintype.sum_prod_type, F2.sum_univ]
  simp [repSyndrome, repLogical, errProb3, depolarizingDist, repE, F2_one_add_one]
  ring

/-- **The joint distribution of syndrome and logical class** in closed form, with
`u = 1 - 2p/3`, `v = 1 - 4p/3`: for the trivial syndrome, `(u³ ± v³)/2` without a bit flip
(even or odd phase parity) and `4p³/27` with three bit flips; for a nontrivial syndrome,
`u² p/3` for the single bit flip and `2 u p²/9` for the double bit flip with that syndrome. -/
theorem repJoint_apply (p : ℝ) (sL : (F2 × F2) × (F2 × F2)) :
    repJoint p sL = repJointClosed p sL := by
  obtain ⟨⟨s₁, s₂⟩, ⟨l₁, l₂⟩⟩ := sL
  rcases F2_eq_zero_or_one s₁ with rfl | rfl <;> rcases F2_eq_zero_or_one s₂ with rfl | rfl <;>
    rcases F2_eq_zero_or_one l₁ with rfl | rfl <;> rcases F2_eq_zero_or_one l₂ with rfl | rfl
  · rw [repJoint_0000]; simp [repJointClosed]
  · rw [repJoint_0001]; simp [repJointClosed]
  · rw [repJoint_0010]; simp [repJointClosed]
  · rw [repJoint_0011]; simp [repJointClosed]
  · rw [repJoint_0100]; simp [repJointClosed]
  · rw [repJoint_0101]; simp [repJointClosed]
  · rw [repJoint_0110]; simp [repJointClosed]
  · rw [repJoint_0111]; simp [repJointClosed]
  · rw [repJoint_1000]; simp [repJointClosed]
  · rw [repJoint_1001]; simp [repJointClosed]
  · rw [repJoint_1010]; simp [repJointClosed]
  · rw [repJoint_1011]; simp [repJointClosed]
  · rw [repJoint_1100]; simp [repJointClosed]
  · rw [repJoint_1101]; simp [repJointClosed]
  · rw [repJoint_1110]; simp [repJointClosed]
  · rw [repJoint_1111]; simp [repJointClosed]

/-- The distribution of the syndrome: `u³ + 8p³/27` for the trivial syndrome and
`2 u² p/3 + 4 u p²/9` for each of the three others. -/
theorem repSyndromeDist_apply (p : ℝ) (s : F2 × F2) :
    repSyndromeDist p s = if s = (0, 0) then repA p + repB p + 2 * repC p
      else 2 * repD p + 2 * repE p := by
  obtain ⟨s₁, s₂⟩ := s
  simp only [repSyndromeDist, repJoint_apply, Fintype.sum_prod_type, F2.sum_univ, repJointClosed]
  rcases F2_eq_zero_or_one s₁ with rfl | rfl <;> rcases F2_eq_zero_or_one s₂ with rfl | rfl <;>
    simp <;> ring

/-- The joint entropy `H(S, L)` in closed form. -/
theorem entropy_repJoint (p : ℝ) :
    IIDProb.entropy (repJoint p) = negMulLog (repA p) + negMulLog (repB p) +
      2 * negMulLog (repC p) + 6 * negMulLog (repD p) + 6 * negMulLog (repE p) := by
  simp only [IIDProb.entropy, repJoint_apply, Fintype.sum_prod_type, F2.sum_univ, repJointClosed]
  simp
  ring

/-- The syndrome entropy `H(S)` in closed form. -/
theorem entropy_repSyndromeDist (p : ℝ) :
    IIDProb.entropy (repSyndromeDist p) = negMulLog (repA p + repB p + 2 * repC p) +
      3 * negMulLog (2 * repD p + 2 * repE p) := by
  simp only [IIDProb.entropy, repSyndromeDist_apply, Fintype.sum_prod_type, F2.sum_univ]
  simp
  ring

/-! ### Degenerate coding beats hashing at `p = 0.19` -/

theorem log_a_mem : (-613988556121 / 1000000000000 : ℝ) ≤ Real.log (135297 / 250000 : ℝ) ∧
    Real.log (135297 / 250000 : ℝ) ≤ (-30699427781 / 50000000000 : ℝ) :=
  log_mem_of_scaling 1 (a := (10297 / 125000 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

theorem log_b_mem : (-520034372117 / 250000000000 : ℝ) ≤ Real.log (843163 / 6750000 : ℝ) ∧
    Real.log (843163 / 6750000 : ℝ) ≤ (-130008592891 / 62500000000 : ℝ) :=
  log_mem_of_scaling 4 (a := (421288 / 421875 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

theorem log_c_mem : (-27566944511 / 4000000000 : ℝ) ≤ Real.log (6859 / 6750000 : ℝ) ∧
    Real.log (6859 / 6750000 : ℝ) ≤ (-6891736122749 / 1000000000000 : ℝ) :=
  log_mem_of_scaling 10 (a := (17101 / 421875 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

theorem log_d_mem : (-3030219438481 / 1000000000000 : ℝ) ≤ Real.log (326059 / 6750000 : ℝ) ∧
    Real.log (326059 / 6750000 : ℝ) ≤ (-151510971799 / 50000000000 : ℝ) :=
  log_mem_of_scaling 5 (a := (230243 / 421875 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

theorem log_e_mem : (-1240244445809 / 250000000000 : ℝ) ≤ Real.log (47291 / 6750000 : ℝ) ∧
    Real.log (47291 / 6750000 : ℝ) ≤ (-1240244444807 / 250000000000 : ℝ) :=
  log_mem_of_scaling 8 (a := (334781 / 421875 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

theorem log_S0_mem : (-80653504961 / 200000000000 : ℝ) ≤ Real.log (5011 / 7500 : ℝ) ∧
    Real.log (5011 / 7500 : ℝ) ≤ (-25204220269 / 62500000000 : ℝ) :=
  log_mem_of_scaling 1 (a := (1261 / 3750 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

theorem log_S1_mem : (-1100817143393 / 500000000000 : ℝ) ≤ Real.log (2489 / 22500 : ℝ) ∧
    Real.log (2489 / 22500 : ℝ) ≤ (-110081714239 / 50000000000 : ℝ) :=
  log_mem_of_scaling 4 (a := (4331 / 5625 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

theorem log_q0_mem : (-52680257889 / 250000000000 : ℝ) ≤ Real.log (81 / 100 : ℝ) ∧
    Real.log (81 / 100 : ℝ) ≤ (-42144206211 / 200000000000 : ℝ) :=
  log_mem_of_scaling 1 (a := (31 / 50 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

theorem log_q1_mem : (-55186869929 / 20000000000 : ℝ) ≤ Real.log (19 / 300 : ℝ) ∧
    Real.log (19 / 300 : ℝ) ≤ (-2759343494449 / 1000000000000 : ℝ) :=
  log_mem_of_scaling 4 (a := (1 / 75 : ℝ)) (by norm_num) (by norm_num) 10
    (by norm_num [logPartial, Finset.sum_range_succ])
    (by norm_num [logPartial, logTail, Finset.sum_range_succ])

/-- **The hashing rate is negative at `p = 0.19`**: `H(0.19) > 1` bit, the entropy of the
depolarizing distribution exceeds `log 2`. -/
theorem log_two_lt_entropy_depolarizing :
    Real.log 2 < IIDProb.entropy (depolarizingDist (19 / 100)) := by
  simp only [IIDProb.entropy, depolarizingDist, Fintype.sum_prod_type, F2.sum_univ, Prod.mk_eq_zero,
    show (1 : F2) ≠ 0 from by decide, and_true, and_false, ↓reduceIte, Real.negMulLog]
  rw [show (1 : ℝ) - 19 / 100 = 81 / 100 by norm_num, show (19 / 100 : ℝ) / 3 = 19 / 300 by
    norm_num]
  obtain ⟨-, h1⟩ := log_q0_mem
  obtain ⟨-, h2⟩ := log_q1_mem
  have := Real.log_two_lt_d9
  norm_num at this ⊢
  linarith

/-- No nonnegative rate satisfies the hypothesis of the hashing bound at `p = 0.19`. -/
theorem not_hashing_hypothesis {R : ℝ} (hR : 0 ≤ R) :
    ¬ R * Real.log 2 + Real.binEntropy (19 / 100) + 19 / 100 * Real.log 3 < Real.log 2 := by
  have h := log_two_lt_entropy_depolarizing
  rw [entropy_depolarizingDist] at h
  have : 0 ≤ R * Real.log 2 := mul_nonneg hR (Real.log_nonneg (by norm_num))
  linarith

-- Elaborating `repCondEntropy (19 / 100) < _` otherwise unfolds the finite sums defining the
-- entropy and exceeds the recursion limit.
attribute [local irreducible] repCondEntropy

/-- **The degenerate code has positive rate at `p = 0.19`**: the conditional entropy of the
logical class given the inner syndrome is less than one bit, `H(L | S) < log 2`. -/
theorem repCondEntropy_lt_log_two : repCondEntropy (19 / 100) < Real.log 2 := by
  rw [repCondEntropy, entropy_repJoint, entropy_repSyndromeDist]
  have hA : repA (19 / 100) = 135297 / 250000 := by norm_num [repA]
  have hB : repB (19 / 100) = 843163 / 6750000 := by norm_num [repB]
  have hC : repC (19 / 100) = 6859 / 6750000 := by norm_num [repC]
  have hD : repD (19 / 100) = 326059 / 6750000 := by norm_num [repD]
  have hE : repE (19 / 100) = 47291 / 6750000 := by norm_num [repE]
  have hS0 : repA (19 / 100) + repB (19 / 100) + 2 * repC (19 / 100) = 5011 / 7500 := by
    rw [hA, hB, hC]; norm_num
  have hS1 : 2 * repD (19 / 100) + 2 * repE (19 / 100) = 2489 / 22500 := by
    rw [hD, hE]; norm_num
  rw [hS0, hS1, hA, hB, hC, hD, hE]
  simp only [Real.negMulLog]
  obtain ⟨ha, -⟩ := log_a_mem
  obtain ⟨hb, -⟩ := log_b_mem
  obtain ⟨hc, -⟩ := log_c_mem
  obtain ⟨hd, -⟩ := log_d_mem
  obtain ⟨he, -⟩ := log_e_mem
  obtain ⟨-, hs0⟩ := log_S0_mem
  obtain ⟨-, hs1⟩ := log_S1_mem
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- **Degenerate codes beat the hashing bound** (DiVincenzo–Shor–Smolin): at `p = 0.19` the
hashing rate `1 - H₂(p)` of the depolarizing channel is negative while the rate
`(1 - H₂(L | S))/3` of the three-qubit repetition code concatenated with an outer hashing code
is positive. -/
theorem hashingRate_neg_lt_dssRate : hashingRate (19 / 100) < 0 ∧ 0 < dssRate (19 / 100) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [hashingRate, sub_neg, one_lt_div hl]
    exact log_two_lt_entropy_depolarizing
  · rw [dssRate]
    have : repCondEntropy (19 / 100) / Real.log 2 < 1 := by
      rw [div_lt_one hl]
      exact repCondEntropy_lt_log_two
    linarith

end StabCode
