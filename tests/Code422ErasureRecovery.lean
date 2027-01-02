/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Code422ErasureRecovery
/-!
# Scheduled recovery of a known erasure

The test Bell state entangles one logical qubit with a reference. A complete
overwrite of one physical qubit followed by scheduled recovery preserves
the whole state. Separate checks cover its normalization and location ownership.
-/

open Matrix Code422.ErasureCircuit
open scoped ComplexOrder

private def bellKet (x : Logical × F2) : ℂ :=
  if x.1 = (x.2, 0) then 1 else 0

private noncomputable def bell : Matrix (Logical × F2) (Logical × F2) ℂ :=
  (1 / 2 : ℂ) • vecMulVec bellKet (star bellKet)

example : bell.PosSemidef ∧ bell.trace = 1 := by
  constructor
  · refine (posSemidef_vecMulVec_self_star bellKet).smul ?_
    have h := Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h
  · have entry (a : Logical) (r : F2) :
        bellKet (a, r) * star (bellKet (a, r)) = if a = (r, 0) then 1 else 0 := by
      by_cases h : a = (r, 0) <;> simp [bellKet, h]
    rw [bell, trace_smul, trace_vecMulVec, smul_eq_mul, dotProduct, Fintype.sum_prod_type]
    simp only [Pi.star_apply, entry]
    rw [Finset.sum_comm]
    norm_num [Fin.sum_univ_two]

private def physicalNoise : KrausFamily Word Word :=
  Register.onErasedSites InSystem erased (KrausFamily.resetBasis (fun _ => 1))

-- The first logical qubit is entangled with the reference. A physical
-- overwrite of the erased wire still permits recovery of the full Bell state.
example :
    let damaged := (physicalNoise.tensorRight F2).map ((encoder.tensorRight F2).map bell)
    (recovery.tensorRight F2).map ((resetErased.tensorRight F2).map damaged) = bell := by
  exact leadingRecovery_afterLocalChannel _ (KrausFamily.isTP_resetBasis _) _

example : bell ((0, 0), 0) ((1, 0), 1) = 1 / 2 := by
  norm_num [bell, vecMulVec, bellKet]

example : couplingLocation 0 0 = couplingLocation 0 1 :=
  couplingLocation_control_eq_target 0

example : terminalLocation 0 ≠ terminalLocation 3 := by
  intro h
  exact (by decide : (0 : Site) ≠ 3) (terminalLocation_injective h)
