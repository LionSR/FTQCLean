/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.RecoveryRate
import FTQCLean.FT.Erasure.GroupLoss.StrongConverse

/-!
# Strong erasure converses with a local recovery correction

A fixed rate excess over any of the recovery lines gives exponential decay
of entanglement fidelity, uniformly over trace-preserving decoders. The
zero-trial line needs only a bound on the number of flags touched by a
check. Its leakage bound is independent of the group sizes.
-/

open Finset Real Capacity binomialExcess

namespace GroupLoss

variable {ι β k : Type} {κ : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
  (b : ι → β) {S : StabCode ι} {M : κ → Pauli ι} {p : ℝ} {w B : ℕ}

/-- Closed form for the zero-trial estimate. The flags may be empty or
have unbounded size. -/
theorem meanLogical_ge_recoveryBase (hM : S.IsGeneratedBy M)
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (blocks b (M i).toSymp).card ≤ w) :
    (1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1)) *
      (S.numLogical - recoveryBase p w * Fintype.card ι) ≤
      lossFactor b S * meanLogical b S (fun _ => p) := by
  let a := 2 * Fintype.card ι + 1
  have ha : 0 < a := Nat.succ_pos _
  have hb (j) : 2 * (Fintype.preimage b {j}).card ≤ a :=
    (Nat.mul_le_mul_left 2 (card_le_univ _)).trans (Nat.le_succ _)
  have hk : (S.rank : ℝ) + S.numLogical = Fintype.card ι := by
    exact_mod_cast S.rank_add_numLogical
  rw [← recoverySlope_zero hp' hw ha, ← recoveryCeiling_zero hp' hw ha 0,
    recoverySlope, recoveryCeiling, ← line_identity (recoverySlope_pos hp hp' hw a 0)
      hk (zero_mul _)]
  simpa only [checkFloor, eq_zero_of_le (Nat.zero_le a), slope_no_trials ha, zero_mul, mul_zero]
    using meanLogical_ge_recovery b S hM hp.le hp' hw hg hb 0

variable [DecidableEq ι] [Fintype k] [DecidableEq k]

/-- Convert a lower bound on leakage to a strong converse. If all single
groups are correctable one can take ℓ = 1. In general ℓ = 2 suffices. -/
theorem fidelity_le_of_line (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hB : ∀ j, (Fintype.preimage b {j}).card ≤ B)
    {A R ℓ ε : ℝ} (hA : 0 < A) (hℓ : (lossFactor b S : ℝ) ≤ ℓ)
    (h : A * (S.numLogical - R * Fintype.card ι) ≤
      lossFactor b S * meanLogical b S (fun _ => p))
    (hε : 0 ≤ ε) (hgap : (R + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity b (fun _ => p) U D ≤
      exp (-(Fintype.card ι * (A * ε / ℓ) ^ 2) / (8 * p * B)) := by
  have hf : 0 < (lossFactor b S : ℝ) := by
    exact_mod_cast (show 0 < lossFactor b S from (lossFactor_bounds b S).1)
  have hl := hf.trans_le hℓ
  apply fidelity_le_of_density b hp.le (by linarith) hB U hD (by positivity)
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_left (by positivity) hf hℓ).trans ?_
  rw [div_le_iff₀ hf, mul_comm _ (lossFactor b S : ℝ), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hgap]) hA.le).trans h

/-- Strong converse for any distribution of independent groups, each
erased with the same probability p. The chosen line depends on their
number m = γn and on a bound B on their size. -/
theorem fidelity_le_of_recoveryRate (hM : S.IsGeneratedBy M)
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (Fintype.preimage b {j}).card ≤ B)
    {γ : ℝ} (hγ : γ * Fintype.card ι = Fintype.card β)
    {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (recoveryCeiling p w (2 * B) t γ + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity b (fun _ => p) U D ≤ exp (-(Fintype.card ι *
      (recoverySlope p w (2 * B) t * ε / lossFactor b S) ^ 2) / (8 * p * B)) :=
  fidelity_le_of_line b hp hp' hB (recoverySlope_pos hp hp' hw _ _) le_rfl
    (meanLogical_ge_recoveryRate b hM hp hp' hw hg
      (fun j => Nat.mul_le_mul_left 2 (hB j)) hγ t) hε hgap U hD

/-- Independent qubit erasures. The bound holds for arbitrary stabilizers,
including codes with weight-one logical operators. -/
theorem entFidelity_iid_le_of_recoveryRate (hM : S.IsGeneratedBy M)
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ i, (M i).weight ≤ w)
    {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (recoveryCeiling p w 2 t 1 + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤
      exp (-(Fintype.card ι * (recoverySlope p w 2 t * ε) ^ 2) / (32 * p)) := by
  have hh (i : κ) : (blocks id (M i).toSymp).card ≤ w := by
    rw [blocks_id]
    exact hg i
  have hl : (lossFactor id S : ℝ) ≤ 2 := by exact_mod_cast (lossFactor_bounds id S).2
  have h := fidelity_le_of_line (B := 1) id hp hp' (by simp)
    (recoverySlope_pos hp hp' hw 2 t) hl
    (meanLogical_ge_recoveryRate (γ := 1) id hM hp hp' hw hh (by simp) (by simp) t)
    hε hgap U hD
  rw [fidelity, channel_map_id hp.le (by linarith)] at h
  refine h.trans_eq (congrArg exp ?_)
  push_cast
  ring

end GroupLoss
