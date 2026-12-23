/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Mass
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.OwnerLaw

/-!
# Two failure tests after mapping implementation slots to parents
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

variable {I J K Ω : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype Ω] [Fintype O] {U V : Finset K}

omit [Fintype J] in
theorem parents [Finite J] (t : Chain m w r U) (s : Chain m w r V)
    (law : FaultRecordLaw I Ω) (owner : I → J)
    (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ strength m w)
    (wire : K × Address m r → Option J) (hw : ReuseLE wire 1)
    (out : Finset I × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (he : ∀ x, t.coarse wire (x.1.image owner) = ∅ →
      s.coarse wire (x.1.image owner) = ∅ → out x = ideal) :
    statDist (mix law out) ideal ≤ 2 * amount m w r (Fintype.card K) := by
  let := Fintype.ofFinite J
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => strength m w)
    (Draw.push law owner hb)
  let bad (F : Finset J) := (t.coarse wire F).Nonempty ∨ (s.coarse wire F).Nonempty
  have hm : (∑ x : Finset I × Ω with bad (x.1.image owner), law.joint x.1 x.2) ≤
      2 * amount m w r (Fintype.card K) := by
    rw [sum_pairs law (fun F => F.image owner) bad]
    refine le_trans ?_ (t.failures s wire hw p (fun _ => le_rfl))
    rw [sum_filter, sum_filter, Fintype.sum_prod_type]
    refine le_of_eq (sum_congr rfl fun F _ => ?_)
    change (if bad F then ∑ o, p.joint F o else 0) = ∑ o, if bad F then p.joint F o else 0
    by_cases h : bad F <;> simp [h]
  refine le_trans (statDist_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hout hi _ ?_) hm
  intro x hx
  unfold bad at hx
  rw [not_or, not_nonempty_iff_eq_empty,
    not_nonempty_iff_eq_empty] at hx
  exact he x hx.1 hx.2

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
