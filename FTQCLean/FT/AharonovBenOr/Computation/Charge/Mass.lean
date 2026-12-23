/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Estimate

/-!
# Applying the inclusive estimate to a marginal with arbitrary classical records
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

def absolute : Gauge ℝ where
  size := abs
  nonneg := abs_nonneg
  zero := abs_zero
  add_le := abs_add_le
  zsmul_le z x := by simp [zsmul_eq_mul, abs_mul]

variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] {Ω : Type} [Fintype Ω]

theorem marginal_bound (law : FaultRecordLaw I Ω) (h : ∀ i, law.rates i ≤ δ) :
    SignedClock.Bounded absolute (fun F => ∑ o, law.joint F o) 1 δ := by
  intro T
  have hh := (law.stochastic.mono h).sum_superset_le T
  rw [prod_const] at hh
  change |∑ F with T ⊆ F, ∑ o, law.joint F o| ≤ _
  rw [abs_of_nonneg (sum_nonneg fun _ _ => law.stochastic.nonneg _), mul_one]
  exact hh

variable {H : Finset J}

theorem Chain.failure (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) (law : FaultRecordLaw I Ω) (h : ∀ i, law.rates i ≤ strength m w) :
    (∑ x : Finset I × Ω with (c.coarse wire x.1).Nonempty, law.joint x.1 x.2) ≤
      amount m w r (Fintype.card J) := by
  have hh := c.estimate wire hw (marginal_bound law h)
  rw [sum_filter, Fintype.sum_prod_type]
  refine le_trans ?_ ((le_abs_self _).trans hh)
  rw [sum_filter]
  refine le_of_eq (sum_congr rfl fun F _ => ?_)
  by_cases hF : (c.coarse wire F).Nonempty <;> simp [hF]

theorem Chain.failures {K : Finset J} (c : Chain m w r H) (d : Chain m w r K)
    (wire : J × Address m r → Option I) (hw : ReuseLE wire 1)
    (law : FaultRecordLaw I Ω) (h : ∀ i, law.rates i ≤ strength m w) :
    (∑ x : Finset I × Ω with (c.coarse wire x.1).Nonempty ∨ (d.coarse wire x.1).Nonempty,
      law.joint x.1 x.2) ≤ 2 * amount m w r (Fintype.card J) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (c.failure wire hw law h) (d.failure wire hw law h))
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := law.joint_nonneg x.1 x.2
  split_ifs <;> first | linarith | tauto

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
