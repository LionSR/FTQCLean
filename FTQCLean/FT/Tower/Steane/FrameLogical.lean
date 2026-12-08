/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Tracked
import FTQCLean.FT.Tower.FrameReduction

/-!
# The logical action of the gadgets of the Steane code

The logical coordinates of a frame of one block of the Steane code are the parities of its
`X` part and of its `Z` part (`Steane.lx`, `Steane.lz`): the commutation bits with the logical
operators `Z̄ = Z^{⊗7}` and `X̄ = X^{⊗7}`. They vanish on the stabilizer space, since the words
of `C₃` are even. In these coordinates

* the logical action `Steane.wAct` of transversal `H`, `S` and `CNOT` is the action of the
  operation of its kind on Pauli errors (Gottesman, Table 6.1);
* the targets `Steane.prepT` of the preparations lie between the stabilizer space and the
  normalizer, and their logical frames are logical `Z` errors (for `|0̄⟩`) or the images under
  the Hadamard gate of logical `Z` errors (for `|+̄⟩`);
* the ideal outcome `Steane.ideal` of a measurement of a logical frame is its logical bit, since
  the Hamming decoder leaves the parity of a word of the Hamming code unchanged.

This is `Gadgets.IsFrameLogical` for the gadgets of the Steane code
(`Steane.steane_isFrameLogical`); with `Steane.steane_isFT` and `Steane.steane_isTracked` it
gives the frame hypotheses of the threshold theorem.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1 (the
logical operators of the Steane code) and 10.2 (Definition 10.8).

## Main definitions

* `FTQCLean.Tower.Steane.lx`, `FTQCLean.Tower.Steane.lz`: the logical coordinates.

## Main statements

* `FTQCLean.Tower.Steane.steane_isFrameLogical`: the logical action of the gadgets.
* `FTQCLean.Tower.Steane.steane_isFT`: the gadgets are fault tolerant.
-/

open Finset PauliFrame Matrix

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The logical coordinates -/

/-- The parity of a word: the last entry of its class vector (the last row of `colMat` is
`1111111`). -/
def parity : (Fin 7 → F2) →ₗ[F2] F2 :=
  (LinearMap.proj (R := F2) (φ := fun _ : Fin 4 => F2) 3).comp (Matrix.mulVecLin colMat)

/-- **The logical `X` coordinate** of a frame of one block: the parity of its `X` part, its
commutation bit with `Z̄ = Z^{⊗7}`. -/
def lx : Symp (Fin 7) F2 →ₗ[F2] F2 := parity.comp Symp.x

/-- **The logical `Z` coordinate** of a frame of one block: the parity of its `Z` part, its
commutation bit with `X̄ = X^{⊗7}`. -/
def lz : Symp (Fin 7) F2 →ₗ[F2] F2 := parity.comp Symp.z

theorem parity_eq (w : Fin 7 → F2) : parity w = clsVec w 3 := rfl

theorem parity_eq_zero_of_cls (w : Fin 7 → F2) (h : cls w = 0) : parity w = 0 := by
  rw [parity_eq]
  have key : ∀ u : Fin 4 → F2, n4 u = 0 → u 3 = 0 := by decide
  exact key _ h

theorem lvN_eq_parity (w : Fin 7 → F2) (h : cls w % 8 = 0) : lvN (cls w) = parity w := by
  rw [parity_eq, cls_eq_n4]
  rw [cls_eq_n4] at h
  have key : ∀ u : Fin 4 → F2, n4 u % 8 = 0 → lvN (n4 u) = u 3 := by decide
  exact key _ h

/-! ### The fields -/

theorem lx_eq_zero (v : Symp (Fin 7) F2) (hv : v ∈ V) : lx v = 0 :=
  parity_eq_zero_of_cls _ ((mem_V_iff v).1 hv).1

theorem lz_eq_zero (v : Symp (Fin 7) F2) (hv : v ∈ V) : lz v = 0 :=
  parity_eq_zero_of_cls _ ((mem_V_iff v).1 hv).2

theorem w_logical (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep)
    (m : Symp (Fin k.arity × Fin 7) F2) :
    logFrame lx lz (wAct k m) = (Op.loc k).act (logFrame lx lz m) := by
  funext s
  cases k
  case wait => rfl
  case H =>
    rcases s with j | j <;> fin_cases j <;>
      simp [logFrame, wAct, Op.act, Op.loc, hAct, swapXZ, lx, lz]
  case S =>
    rcases s with j | j <;> fin_cases j <;>
      simp [logFrame, wAct, Op.act, Op.loc, sAct, phaseS, lx, lz]
  case cnot =>
    rcases s with j | j <;> fin_cases j <;>
      simp [logFrame, wAct, Op.act, Op.loc, cnotAct, cnotC, cnotT, lx, lz, Function.update_apply]
  all_goals first | exact absurd trivial hk | exact absurd trivial hk'

theorem V_le_T0 : V ≤ T0 := fun v hv => by
  rw [mem_V_iff] at hv
  rw [mem_T0_iff, hv.1, hv.2]
  exact ⟨rfl, rfl⟩

theorem V_le_TPlus : V ≤ TPlus := fun v hv => by
  rw [mem_V_iff] at hv
  rw [mem_TPlus_iff, hv.1, hv.2]
  exact ⟨rfl, rfl⟩

theorem T0_le_dual : T0 ≤ Symp.dual V := fun v hv => by
  rw [mem_T0_iff] at hv
  rw [mem_dualV_iff, hv.1]
  exact ⟨rfl, hv.2⟩

theorem TPlus_le_dual : TPlus ≤ Symp.dual V := fun v hv => by
  rw [mem_TPlus_iff] at hv
  rw [mem_dualV_iff, hv.2]
  exact ⟨hv.1, rfl⟩

theorem blockHat_mono {n : ℕ} {W W' : Submodule F2 (Symp (Fin 7) F2)} (h : W ≤ W') :
    blockHat n W ≤ blockHat n W' := fun _ hv =>
  mem_blockHat.2 fun j => h (mem_blockHat.1 hv j)

theorem T_logical (k : Kind) (hk : k.IsPrep) (m : Symp (Fin k.arity × Fin 7) F2)
    (hm : m ∈ prepT k) :
    ∃ u, Symp.x u = 0 ∧ (Op.loc k).act u = logFrame lx lz m := by
  cases k
  case prep0 =>
    refine ⟨logFrame lx lz m, ?_, rfl⟩
    funext j
    exact parity_eq_zero_of_cls _ ((mem_T0_iff _).1 (mem_blockHat.1 hm j)).1
  case prepPlus =>
    refine ⟨Symp.mk (Symp.z (logFrame lx lz m)) (Symp.x (logFrame lx lz m)), ?_, ?_⟩
    · funext j
      exact parity_eq_zero_of_cls _ ((mem_TPlus_iff _).1 (mem_blockHat.1 hm j)).2
    · funext s
      rcases s with j | j <;> fin_cases j <;> simp [Op.act, Op.loc, hAct]
  all_goals exact absurd hk id

theorem ideal_logical (k : Kind) (hk : k.IsMeas) (m : Symp (Fin k.arity × Fin 7) F2)
    (hm : m ∈ Symp.dual (blockHat k.arity V)) :
    ideal k 0 m = (Op.loc k).bit (logFrame lx lz m) := by
  have hd := cls_part_dual k (mem_dual_blockHat.1 hm ⟨0, Kind.arity_pos k⟩)
  change readout k m 0 = _
  rw [readout_eq k hk, strG_zero, zero_add, logicalValue_eq, lvN_eq_parity _ hd]
  cases k <;> first | exact absurd hk id | rfl

/-- **The logical action of the gadgets of the Steane code**, with the logical coordinates
`Steane.lx` and `Steane.lz`, the logical action `Steane.wAct`, the targets `Steane.prepT` and
the ideal outcome `Steane.ideal`. -/
theorem steane_isFrameLogical : steane.IsFrameLogical V wAct prepT ideal lx lz where
  iso := Steane713.code.hat_le_dual
  dist := StabCode.distGE_iff_frame.1 Steane713.distGE_code
  lx_eq_zero := lx_eq_zero
  lz_eq_zero := lz_eq_zero
  w_dual k _ _ m hm := mem_dual_blockHat.2 fun j =>
    blockFrame_wAct_mem_dual k (mem_dual_blockHat.1 hm) j
  w_logical k hk hk' m _ := w_logical k hk hk' m
  T_ge k hk := by
    cases k
    case prep0 => exact blockHat_mono V_le_T0
    case prepPlus => exact blockHat_mono V_le_TPlus
    all_goals exact absurd hk id
  T_le k hk := by
    cases k
    case prep0 => exact fun v hv => mem_dual_blockHat.2 fun j => T0_le_dual (mem_blockHat.1 hv j)
    case prepPlus =>
      exact fun v hv => mem_dual_blockHat.2 fun j => TPlus_le_dual (mem_blockHat.1 hv j)
    all_goals exact absurd hk id
  T_logical := T_logical
  ideal_logical := ideal_logical

/-! ### Fault tolerance -/

/-- **The gadgets of the Steane code are fault tolerant** for the stabilizer space `Steane.V`,
the logical action `Steane.wAct` of the gates, the targets `Steane.prepT` of the preparations
and the ideal outcome `Steane.ideal` of the measurements: ECRP and ECCP of error correction,
block-wise GPP and GCP of the gates, PPP and PCP of the preparations and MCP of the
measurements on the record `0`, all for `t = 1` (Gottesman, Definitions 10.10–10.18). -/
theorem steane_isFT : steane.IsFT V wAct prepT ideal where
  ec := steane_ec
  gate := steane_gate
  prep := steane_prep
  meas := steane_meas

end FTQCLean.Tower.Steane
