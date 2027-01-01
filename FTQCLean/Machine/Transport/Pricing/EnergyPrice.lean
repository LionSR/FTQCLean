/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.BlockEnergy
import FTQCLean.Codes.Quantum.ExtractionLimits.EnergyRank

/-!
# Converting expected check failures into a demand for cut crossings

This step only uses simultaneous columnwise rank bounds on all cuts
of the output. Each check costs at most its capped weight, even when
the generating family is redundant or the supplied signs conflict.
-/

open ManyBody Finset Real Matrix Pauli
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport

variable {δ J I : Type} [Fintype δ] [DecidableEq δ] [Fintype J] [Fintype I]
  {pos : δ → Point} {E : List Link} {d β r : ℕ} {C : StabCode δ}
  {G : J → Pauli δ} {η μ q : ℝ} {Y : Matrix (δ → F2) I ℂ}

/-- Unnormalized mean number of errors, counting each check with
the smaller of its weight and the specified cap. -/
noncomputable def weightedErrors (m : ℕ) (G : J → Pauli δ) (z : J → F2)
    (Y : Matrix (δ → F2) I ℂ) : ℝ :=
  ∑ j, (min (G j).support.card m : ℕ) * ‖measProj (G j) (z j + 1) * Y‖ ^ 2

theorem weightedErrors_born (m : ℕ) (G : J → Pauli δ) (z : J → F2) :
    BornTest (weightedErrors (I := I) m G z) :=
  .sum (T := fun j Y => (min (G j).support.card m : ℕ) *
    ‖measProj (G j) (z j + 1) * Y‖ ^ 2) fun j =>
      (BornTest.frobenius.pre (measProj (G j) (z j + 1))).scale _

/-- The input allowance is paid per coarse block. The check costs
are instead summed only over incidences with these blocks. -/
theorem energy_demand (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 0 < d)
    (hq : C.BlockBound q) (hG : C.IsGeneratedBy G) (z : J → F2)
    (hμ : 0 ≤ μ) (hη : 0 ≤ η) (hdisc : exp η * (1 + exp (-μ)) ^ 2 ≤ 2)
    (hY : Y ≠ 0)
    (h : ∀ U i, cutRank (sites pos U) (Y.col i) ≤ 2 ^ (β + r * crossings E U)) :
    let m := max 1 (2 * Fintype.card δ / d)
    ∃ k : ℕ, CutDemand pos E d k ∧
      (q * η - m * (β * log 2) - μ * (weightedErrors m G z Y / ‖Y‖ ^ 2)) / log 2 ≤
        (k : ℝ) * r := by
  intro m
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let w (j) := μ * (‖measProj (G j) (z j + 1) * Y‖ ^ 2 / ‖Y‖ ^ 2)
  let R := q * η - m * (β * log 2) - μ * (weightedErrors m G z Y / ‖Y‖ ^ 2)
  refine ⟨⌈R / log 2 / r⌉₊, ?_, (div_le_iff₀ hr').mp (Nat.le_ceil _)⟩
  intro F hf
  have hb := hf.block_price E hd hd' hq hG
    (by positivity : 0 ≤ r * log 2) (by positivity : 0 ≤ β * log 2) hη
    (fun j => by unfold w; positivity : ∀ j, 0 ≤ w j)
    (fun U L T hT => ?_)
  · have hw : (∑ j, (min (G j).support.card m : ℕ) * w j) =
        μ * (weightedErrors m G z Y / ‖Y‖ ^ 2) := by
      rw [weightedErrors, Finset.sum_div, Finset.mul_sum]
      exact sum_congr rfl fun j _ => by unfold w; ring
    dsimp only at hb
    rw [hw] at hb
    rw [Nat.ceil_le, div_le_iff₀ hr', div_le_iff₀ hl]
    unfold R
    linarith only [hb]
  have ht := cutEbits_le_check_energy hT.isGeneratedBy (fun j : ↥L => z j)
    hμ hdisc hY (sites pos U) _ (h U)
  rw [Nat.cast_add, Nat.cast_mul] at ht
  exact ht.trans_eq (by unfold w; ring)

end AtomArray.Transport
