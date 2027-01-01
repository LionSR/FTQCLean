/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Composite
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.InPlace
import FTQCLean.FT.Tower.Magic.SlotBranches

/-!
# The composite law of the menu as a Born rule of joint branch operators

In Gottesman (`arXiv:1310.2984v3`, Section 2, lines 95–125; Sections 6–7) the towers and the
engine are one circuit on one register. This file writes the composite law of the end theorem,
`SingleShotBlocks.Phys.Spec.towerLawM` of the towers of the menu with the outputs
`SingleShotCSS.CSSProtocol.menuOuts`, at the slot towers `FTQCLean.Tower.slotMagicPT` with their
raw outputs `FTQCLean.Tower.slotOutRaw`, as the Born rule, from `|0…0⟩` on the qubits of the
clock (the block register, the syndrome ancillas and the qubits of all the towers), of the joint
branch operators `SingleShotBlocks.Phys.Spec.jointOp`: the engine folded onto the clock
(`SingleShotBlocks.Phys.Spec.placeQ`) after the tensor product of one branch operator per tower.
The clock is the register on which the layout of the menu and the timeline in place are stated
(`SingleShotCSS.CSSProtocol.menuLayout_inPlace`,
`SingleShotCSS.CSSProtocol.inPlaceTimeline_serves`). The branches of a tower are those of its
noisy circuit (`FTQCLean.Tower.OutCirc.Branches.ofCirc`) for a Steane tower, and those of
`FTQCLean.Tower.slotRawBranches` (the slot measurement as projectors on the slot qubits) for a
slot tower (`SingleShotCSS.CSSProtocol.menuBranches`).

## Main definitions

* `FTQCLean.Tower.PairTower.castBranches`: branches of a tower read on an equal tower.
* `SingleShotCSS.CSSProtocol.menuBranches`: the branches of the towers of the menu.

## Main statements

* `SingleShotCSS.CSSProtocol.realizes_menuBranches`: the branches of the towers of the menu
  realize the outputs `menuOuts`.
* `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`: the composite law of the menu with
  slot towers is the Born rule of the joint branch operators.

**Scope restriction (one operator family per branch, mixture over fault data):** the law sums,
for each branch `b` of the engine with the fixed-point filter of the selection, the Born
probability of the operators of that branch, so there is no single adaptive circuit; it is a
mixture over the fault data of the adversary, with the frame shift a classical function of the
joint record; tower faults enter through the flips of the records and the final errors; every
tower runs; the slot measurement is one operator, at the time step of the slot measurements of
its tower. Under the guarantees of the menu, every joint operator here is one product, in time
order, over the time steps of the clock of the menu, of the Kraus operator of the time step of
the engine after the step operators of all the towers
(`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`, in
`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Interleave.lean`). Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 2, lines 95–125, and
Sections 6–7.
-/

open Finset Matrix

namespace FTQCLean.Tower.PairTower

variable {Out P : Type} [Fintype P] [DecidableEq P] {Z Z' : PairTower Out P}

/-- **Branches of a tower read on an equal tower.** -/
def castBranches (e : Z = Z') (R : Z'.out.Branches) : Z.out.Branches := by
  subst e
  exact R

omit [DecidableEq P] in
/-- Branches realizing outputs of an equal tower realize the outputs read on the tower
(`castOut`). -/
theorem realizes_castBranches (e : Z = Z') {R : Z'.out.Branches}
    {out : (Z'.out.circ.Loc → Symp Z'.out.circ.Q F2) → (Z'.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} (h : R.Realizes out) :
    (castBranches e R).Realizes (castOut e out) := by
  subst e
  exact h

end FTQCLean.Tower.PairTower

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower CSSTower
  ConstantOverheadJointNoise SingleShotCirc CSSInput

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni) (alt : Fin Nt → PairPrep H)
  (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H)))
  (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
  (RT : ∀ q, (ZT q).out.Branches)

/-- **The branches of the tower of a slot** with `T` qubit `o`: the branches of the noisy circuit
of the Steane tower when `o = none`; the branches `RT q` of the tower `ZT q` when `o = some q`. -/
noncomputable def slotOutBranches (c : Fin (Nt + Ni)) :
    (o : Option (cssLogPiv (hgpEngineCode H))) → tq c = o →
      (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.Branches
  | none, _ => OutCirc.Branches.ofCirc _
  | some q, h => PairTower.castBranches (Pr.menuPT_castAdd_tSlotPT alt tq h) (RT q)

/-- **The branches of the towers of the menu** (Gottesman `arXiv:1310.2984v3`, Section 6, lines
441–449): the branches `slotOutBranches` at a slot and the branches of the noisy circuit of the
Steane tower of an alternate preparation. -/
noncomputable def menuBranches :
    ∀ t, (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).out.Branches :=
  Fin.addCases (fun c => Pr.slotOutBranches alt tq ZT RT c (tq c) rfl)
    fun _ => OutCirc.Branches.ofCirc _

variable {ZT RT}

/-- **The branches of the towers of the menu realize the outputs of the menu** when the branches
`RT q` realize the outputs `outsT q` of the towers of encoded `T` pairs. -/
theorem realizes_menuBranches
    {outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) →
      ((ZT q).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hRT : ∀ q, (RT q).Realizes (outsT q)) (t : Fin (Nt + Ni + Nt)) :
    (Pr.menuBranches alt tq ZT RT t).Realizes (Pr.menuOuts alt tq ZT outsT t) := by
  induction t using Fin.addCases with
  | left c =>
    rw [menuBranches, menuOuts, Fin.addCases_left, Fin.addCases_left]
    have key : ∀ (o : Option (cssLogPiv (hgpEngineCode H))) (h : tq c = o),
        (Pr.slotOutBranches alt tq ZT RT c o h).Realizes (Pr.slotOut alt tq ZT outsT c o h) := by
      rintro (_ | q) h
      · exact OutCirc.realizes_ofCirc _
      · exact PairTower.realizes_castBranches (Pr.menuPT_castAdd_tSlotPT alt tq h) (hRT q)
    exact key (tq c) rfl
  | right k =>
    rw [menuBranches, menuOuts, Fin.addCases_right, Fin.addCases_right]
    exact OutCirc.realizes_ofCirc _

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The composite law of the menu with slot towers is the Born rule of joint branch operators on
the qubits of the clock** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7; Section 2,
lines 95–125). For the towers of the menu with the slot towers `slotMagicPT` of a slot code `A` at
level `n` and their raw outputs `slotOutRaw`, the law of the end theorem, `Spec.towerLawM` with
the outputs `menuOuts`, is, for every fault sample `ω` of the adversary and
every branch `b` of the engine consistent with the shifted record, the sum over the joint branches
`j` of the towers (`menuBranches`: the noisy circuit of each Steane tower, and for each slot tower
the noisy Steane tower followed by the projectors of the slot outcomes, `slotRawBranches`) and the
outcomes `m` of the engine with the given records of the Born probability
`tr (J ρ₀ J†)` of the joint operator `J = Spec.jointOp` from `|0…0⟩` on the qubits of the clock:
the block register, the syndrome ancillas and the qubits of all the towers, the engine folded onto
them along `Spec.placeQ` with qubit `o` of pair `c` on the output qubit `o` of the tower `pick b c`
(`Spec.towerLawM_eq_jointBorn`, `realizes_menuBranches`,
`FTQCLean.Tower.realizes_slotRawBranches`). -/
theorem towerLawM_menuOuts_eq_jointBorn {T : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
    {S : Type} [Fintype S] [DecidableEq S] (A : SlotCode S) (n : ℕ)
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin (Nt + Ni + Nt))
    (w : Finset (JointLoc (towerCircs
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))) E.Cells) →
      TowerRec (towerCircs
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))) →
        E.Strategy × TowerChoice (towerCircs
          (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))) → ℝ)
    (o : Out) :
    E.towerLawM
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
        (Pr.menuOuts alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
          fun q => slotOutRaw (hgpEngineCode H) q A n) ctl basb sel pick w κN o =
      ∑ ω : JointSampleOf (towerCircs
          (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
          E.Cells E.Strategy,
        w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 * ∑ b : β, ∑ r : E.labsJ → Bool,
          if sel (CSSLine.ext r + E.frameRecM
            (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                (basb b) (pick b) ω.2) = b ∧
              ctl b (CSSLine.ext r + E.frameRecM
            (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                (basb b) (pick b) ω.2) = o then
            ∑ j : ∀ t, ((Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
                  fun q => slotRawBranches (hgpEngineCode H) q A n) t).J,
              ∑ m : E.labsJ → Bool,
              if (∀ t, ((Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
                      fun q => slotRawBranches (hgpEngineCode H) q A n) t).record
                    (towerFault ω.1.1 ω.1.2.2 t) (j t) = fun l => ω.2 t l) ∧
                  (fun l : E.labsJ =>
                    ((rebase (E.circJ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val).fold
                      (E.placeQ (X := towerCircs
          (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
                        fun c o => Spec.towerOutQ
          (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                          (pick b) ⟨c, o⟩)).qrecord
                      (fun l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val
                        (CSSLine.ext r + E.frameRecM
            (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                          (basb b) (pick b) ω.2))) 0 l.val) m l) =
                    r then
                (trace (E.jointOp
              (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                    (Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
                        fun q => slotRawBranches (hgpEngineCode H) q A n) (ctl b) E.circProgJ
                    (List.Perm.refl _)
                    (fun l => (E.withFinal (basb b)).basis l.val) (pick b) ω.1.1 ω.1.2.2
                    (fun l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val
                      (CSSLine.ext r + E.frameRecM
            (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                        (basb b) (pick b) ω.2))) 0 l.val) j m *
                    (Matrix.pureProj (Pi.single 0 1)) *
                  (E.jointOp
              (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                    (Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
                        fun q => slotRawBranches (hgpEngineCode H) q A n) (ctl b) E.circProgJ
                    (List.Perm.refl _)
                    (fun l => (E.withFinal (basb b)).basis l.val) (pick b) ω.1.1 ω.1.2.2
                    (fun l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val
                      (CSSLine.ext r + E.frameRecM
            (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                        (basb b) (pick b) ω.2))) 0 l.val) j m)ᴴ)).re
              else 0
          else 0 :=
  E.towerLawM_eq_jointBorn _ _ _
    (Pr.realizes_menuBranches alt tq fun q => realizes_slotRawBranches (hgpEngineCode H) q A n)
    ctl basb sel pick w κN o

end CSSProtocol

end SingleShotCSS
