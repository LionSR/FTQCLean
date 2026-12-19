/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillTower
import FTQCSkel.FT.LateMagic.Retime
import FTQCSkel.FT.LateMagic.Tower

/-!
# The composite of a consumer and its factories, along a schedule

The composite circuit `DistillTower.compW A M F` lists the input waits of all raw magic states,
then all factories, then the consumer. Here the same locations are listed along a schedule `Ts`
(`LateMagic.Sched`), so that a factory may run just before its output is consumed and a raw
magic state enters the computer just before its factory (Gottesman, Section 13.3, Theorem 15.5,
p. 309). Qubits, locations, flags and readout are unchanged, hence so is the ideal law.

* `LateMagic.compW`: the composite along a schedule.
* `LateMagic.compMagic`: its magic register, the leaves with their input waits; no rank is
  asked of the input waits.
-/

open Matrix Finset

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj QCoh QHam DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm) (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The composite with its input waits, along the schedule `Ts`.** -/
noncomputable abbrev compW : FCircuit Out := retime (DistillTower.compW A M F) Ts

/-- **The magic register of the composite along a schedule**: its leaves, each with an input
wait, at the step the schedule gives it. -/
noncomputable def compMagic : MagicIn (compW A M F Ts) (Rm × F.Lv) where
  ι := (DistillTower.compMagic A M F).ι
  wl := (DistillTower.compMagic A M F).wl
  inj := (DistillTower.compMagic A M F).inj
  pf κ := prepFirstH_sortT Ts.sched _ _ ((DistillTower.compMagic A M F).pf κ)
  first r := firstOn_sortT Ts.sched (DistillTower.compW A M F).C.nodup
    ((DistillTower.compMagic A M F).first r)
  wlf := (DistillTower.compMagic A M F).wlf
  wlinj := (DistillTower.compMagic A M F).wlinj
  sched := isSched_retime _ Ts

/-- **The schedule changes no ideal outcome distribution of the composite.** -/
theorem adaptLaw_compW [DecidableEq Out]
    (ρ : Matrix ((DistillTower.compW A M F).C.Q → F2)
      ((DistillTower.compW A M F).C.Q → F2) ℂ) :
    (compW A M F Ts).adaptLaw ρ = (DistillTower.compW A M F).adaptLaw ρ :=
  adaptLaw_retime _ Ts ρ

end LateMagic
