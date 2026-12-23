/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Boundary
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayLedger
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ProductLaw

/-!
# Expand the calibrated replacement at the map level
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

variable [DecidableEq J] [Fintype J] {Ω : Type} [Fintype Ω] {P : Implementation W Z s}
    {b : Net W J C F}

omit [DecidableEq J] in
theorem split_process (p : Finset (I ⊕ J) → Process (Wire A Q) (Wire B Q))
    [Fintype I] :
    ∑ S, p S = ∑ Y : Finset I, ∑ Z : Finset J, p (Y.disjSum Z) := by
  rw [← Fintype.sum_prod_type' (fun (S : Finset I) (U : Finset J) => p (S.disjSum U))]
  exact (Fintype.sum_equiv Finset.sumEquiv.toEquiv.symm _ _ (fun _ => rfl)).symm

theorem virtual_maps (p : FaultRecordLaw J Ω)
    [Fintype I] [DecidableEq I] (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (out : Finset J × Ω → Finset I → Process (Wire A Q) (Wire B Q)) :
    let a := Draw.withCoins p I δ h₀ h₁
    combine (fun y : Finset (J ⊕ I) × Ω => a.joint y.1 y.2)
      (fun y => out (y.1.toLeft, y.2) y.1.toRight) =
      combine (fun y : Finset J × Ω => p.joint y.1 y.2)
        (fun y => combine (faultWeight fun _ => δ) (out y)) := by
  intro a
  rw [combine, combine, Fintype.sum_prod_type, split_process, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  simp only [a, Draw.withCoins, toLeft_disjSum, toRight_disjSum, combine, Finset.smul_sum,
    Complex.ofReal_mul, mul_smul]

theorem calibrated_maps (c : P.Calibration δ) (hn : b.Numbered)
    {h : J → Bool} {N : Device T C F} (p : b.Replay (P.blocks J) h N true) :
    bridgeMap E D N.map =
      combine (faultWeight fun _ => δ) fun S => bridgeMap E D (p.run (c.virtual S)).map := by
  have he := p.linear.expand (d := P.blocks J) (e := W.intact J) (k := c.alternate J)
    (δ := δ) hn.covered (fun _ => c.identity)
  rw [← p.original, he, map_sum]
  simp only [map_smul]
  rfl

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
