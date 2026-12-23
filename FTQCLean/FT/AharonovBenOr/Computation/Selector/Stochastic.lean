/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Chains
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.OwnerLaw

/-!
# Testing the two failure sets on the same physical sample
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

open PhysicalClock SignedClock RecordChronology

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {φ : Finset I → Finset J} {δ η μ : ℝ}

variable {N Ω : Type} [Fintype N] [DecidableEq N] [Fintype Ω] [Fintype O]
    [Fintype L] [DecidableEq L] {U V : Finset L}

theorem Converts.parents (h : Converts φ δ (Seam.strength m w))
    (t : Seam.Chain m w r U) (s : Seam.Chain m w r V)
    (law : FaultRecordLaw N Ω) (owner : N → I)
    (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ δ)
    (wire : L × Address m r → Option J) (hw : ReuseLE wire 1)
    (out : Finset N × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (he : ∀ x, t.coarse wire (φ (x.1.image owner)) = ∅ →
      s.coarse wire (φ (x.1.image owner)) = ∅ → out x = ideal) :
    statDist (mix law out) ideal ≤ 2 * Seam.amount m w r (Fintype.card L) := by
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => δ) (Draw.push law owner hb)
  let bad (F : Finset I) := (t.coarse wire (φ F)).Nonempty ∨ (s.coarse wire (φ F)).Nonempty
  have ht := h.estimate t wire hw (Seam.marginal_bound p (fun _ => le_rfl))
  have hs := h.estimate s wire hw (Seam.marginal_bound p (fun _ => le_rfl))
  have hm : (∑ x : Finset N × Ω with bad (x.1.image owner), law.joint x.1 x.2) ≤
      2 * Seam.amount m w r (Fintype.card L) := by
    rw [sum_pairs law (fun F => F.image owner) bad, two_mul]
    refine le_trans ?_ (add_le_add ((le_abs_self _).trans ht) ((le_abs_self _).trans hs))
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun F _ => ?_
    have := p.stochastic.nonneg F
    change (if bad F then ∑ o, p.joint F o else 0) ≤ _
    unfold bad
    split_ifs <;> first | linarith | tauto
  refine le_trans (statDist_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hout hi _ ?_) hm
  intro x hx
  unfold bad at hx
  rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hx
  exact he x hx.1 hx.2

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
