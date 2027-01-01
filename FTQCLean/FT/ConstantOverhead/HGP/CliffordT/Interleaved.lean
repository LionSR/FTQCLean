/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Vanishing
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Interleave

/-!
# The law of the end theorem as a Born rule of time-ordered products over the clock

In Gottesman's basic model a circuit proceeds in time steps, the gates of one time step acting in
parallel on disjoint qubits (`arXiv:1310.2984v3`, l.95 and l.111), and the ancilla towers and the
engine are one circuit on one register (Section 2, lines 95–125; Sections 6–7). The end theorem
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale` and its corollaries
state their failure bound for the law `Spec.towerLawM` of the protocol `ctTeleProtocol` of a
logical Clifford+T circuit, with the slot towers `slotMagicPT` of the concatenated 15-bit code at
the level `towerLevel βt V`, the raw outputs `slotOutRaw`, the controller `branchCtrl`, the final
bases `d.finalBasis`, the selection `adaptFrames` and the branches
`menuPick Np (ttUse (ttRule Ct (ttHist f)) Ct)`; their conclusion contains the guarantees
`MenuGuarantee` of the menu.

This file states that, under these guarantees, that law is, on the clock of the protocol, the Born
rule `SingleShotCSS.CSSProtocol.bornInterleavedLaw` of time-ordered products of time-step
operators, at the explicit horizon `SingleShotCSS.CSSProtocol.menuHorizon` past the engine and
past the last time step of every tower. The law of the end theorem under one law of Pauli faults
on all locations, `SingleShotBlocks.Phys.Spec.towerLawJoint`, is by definition `Spec.towerLawM` at
a law of fault sets and an adversary's kernel, so the statement applies to it as well.

## Main statements

* `SingleShotCSSFamily.ctTeleProtocol_towerLawM_eq_bornInterleaved`

## Not covered

* There is one family of operators per branch of the engine, summed with the fixed-point filter of
  the selection; there is no single adaptive circuit.
* The law is a mixture over the fault data of the adversary, with the frame shift a classical
  function of the joint record (line 125).
* The towers and the engine are two circuit types, glued as matrices; the faults of a tower enter
  through the flips of its record and its final error, not as operators of its time steps.
* Every tower runs, the towers not used by a branch included; the initial preparations of the
  register are at the time step `0`.

This is not Theorem 1 of the source. Documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, l.95, l.111, Section 2, lines 95–125, and Sections 6–7.
-/

open Finset Matrix

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean FTQCLean.Tower.Steane in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The law of the end theorem is a Born rule of time-ordered products over the clock**
(Gottesman `arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125; Sections 6–7). For the
protocol `Pr = ctTeleProtocol` of a logical Clifford+T circuit `Ct`, with the alternates
`ttAlt`, the slot towers `slotMagicPT` of the concatenated 15-bit code at the level
`r = towerLevel βt V` and their raw outputs `slotOutRaw`, the law `Spec.towerLawM` with the
controller, final bases, selection and branches of the end theorem
(`exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale`) is, under the guarantees
`MenuGuarantee` of the menu (which the end theorem asserts), for every choice `d` of the data of
the physical circuit, every law `w` of the fault sets and every adversary's kernel `κN`, the Born
rule `bornInterleavedLaw` of the operators that are each one product, in time order, over the
time steps `0, …, menuHorizon - 1` of the clock of the menu, of the Kraus operator of the time
step of the engine after the step operators of all the towers at that time step
(`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`). -/
theorem ctTeleProtocol_towerLawM_eq_bornInterleaved (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt eT V m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) :
    let Pr := F.ctTeleProtocol s hs S₀ βt eT V m B hNp hB inp Ct
    let alt := F.ttAlt m (by omega) Ct
    let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
      (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V)
    let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
      (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V)
    let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
    ∀ {C : ℕ} {C' : ℝ}, Pr.MenuGuarantee alt Zt C C' →
    ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ)
      (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
        (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
          TowerChoice (Pr.menuTowers alt Zt) → ℝ) o,
      (Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
          (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
          ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
            (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
            ((logRead (F.H m)).prod (logReadZ (F.H m)))
            (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
            (ttGamma (F.H m) (by omega) Ct))
          (fun _ => d.finalBasis)
          ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
            (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
            ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
          (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
          w κN o =
        Pr.bornInterleavedLaw (CnotCompile.injective_init hB) d alt (ttTQubit (by omega) Ct Np)
          (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V)
          (Pr.menuHorizon (CnotCompile.injective_init hB) d)
          ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
            (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
            ((logRead (F.H m)).prod (logReadZ (F.H m)))
            (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
            (ttGamma (F.H m) (by omega) Ct))
          (fun _ => d.finalBasis)
          ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
            (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
            ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
          (fun f k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k) w κN o := by
  intro Pr alt ZT outsT Zt C C' h d w κN o
  exact Pr.towerLawM_menuOuts_eq_bornInterleaved (CnotCompile.injective_init hB) d h
    (Pr.engineDepth_le_menuHorizon _ d) (Pr.menuTowerLast_lt_menuHorizon _ d) _ _ _ _ w κN o

end SingleShotCSSFamily
