/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Owners
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Schedule
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayClock

/-!
# One stochastic replay bound for every entangled input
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

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W Z : Alphabet T} {μ ε η δ : ℝ}
variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] {Ω : Type} [Fintype Ω]
    {U : Finset I} {b : Net W J C F} {u : Net G L A B} {wire : I × Address m r → Option J}
    {t : Chain m w r U} {P : Implementation W Z s}

theorem Respects.joint_bound (h : Respects E D u b t wire) (hw : ReuseLE wire 1)
    (he : E.IsTP) (hd : D.IsTP) (hn : b.Numbered)
    (c : P.Calibration δ) (p : P.Schedule b true) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η)
    (hq : s * η + δ ≤ strength m w)
    (a : FaultRecordLaw p.rows.net.Live Ω) (hr : ∀ i, a.rates i ≤ η)
    (d : ∀ S, Ω → p.rows.Fault S) :
    Diamond (averageBoundary E D p.rows a d - u.ideal.map)
      (2 * amount m w r (Fintype.card I)) := by
  let M (y : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    (p.replay (p.rows.flags y.1) (d y.1 y.2)).run (c.virtual V)
  let out (y : Finset p.rows.net.Live × Ω) (V : Finset J) := bridgeMap E D (M y V).map
  let z (y : Finset (p.rows.net.Live ⊕ J) × Ω) := (y.1.toLeft, y.2)
  let L := Draw.withCoins a J δ hδ h₁
  let R (y : Finset (p.rows.net.Live ⊕ J) × Ω) := out (z y) y.1.toRight
  have ho (y) : Diamond (R y) 1 :=
    bridgeMap_bound he hd (Diamond.tp
      ((p.replay _ (d (z y).1 (z y).2)).support (c.virtual y.1.toRight)).tp) zero_le_one
  have ha : averageBoundary E D p.rows a d =
      combine (fun y : Finset (p.rows.net.Live ⊕ J) × Ω => L.joint y.1 y.2) R := by
    refine Eq.trans ?_ (virtual_maps a hδ h₁ out).symm
    refine sum_congr rfl fun y _ => congrArg ((a.joint y.1 y.2 : ℂ) • ·) ?_
    exact calibrated_maps c hn (p.replay _ (d y.1 y.2))
  rw [ha]
  let owner := Draw.parent p.rows.ledger
  have hb (j) := (Draw.parent_rate a p.rows.ledger hδ h₁ hη hr j).trans hq
  have hg (y : Finset (p.rows.net.Live ⊕ J) × Ω)
      (hy : ¬(t.coarse wire (y.1.image owner)).Nonempty) : R y = u.ideal.map :=
    h _ (not_nonempty_iff_eq_empty.mp hy) _
      (c.charged p y.1 (d y.1.toLeft y.2)).toSupports
  have hh := except_diamond
    (p := fun y : Finset (p.rows.net.Live ⊕ J) × Ω => L.joint y.1 y.2)
    (fun _ => L.joint_nonneg _ _) (by rw [Fintype.sum_prod_type]; exact L.stochastic.sum_eq_one)
    ho (Diamond.tp u.ideal_tp) (fun y => (t.coarse wire (y.1.image owner)).Nonempty) hg
  exact hh.mono (mul_le_mul_of_nonneg_left (owner_probability L owner hb t hw) (by norm_num))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
