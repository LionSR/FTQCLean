/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.DistillTower

/-!
# Level reduction of one logical record of a tower with magic states

The tower `MInj.jlevel` injects the register of magic states at every level: a level is the
fault-tolerant simulation of the level below, preceded by the encoders of the register. For one
logical record `κ`, the circuit of the record at a level with Pauli faults confined to a set `Φ`
has the outcome distribution of the circuit of the record at the level below with Pauli faults
confined to the bad locations of `Φ` (`MInj.bornLawI_inj`). This file names the bad locations and
states the reduction.

## Main definitions

* `QHam.jbad lv Φ`: the bad locations of a level for the faults `Φ` of the next level.

## Main statements

* `QHam.exists_bornLawI_jbad`: level reduction of one record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (gates by magic-state injection), Lemma 14.5 and Theorem 14.6 (level reduction).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open CSSTower HTower STower ATower MTower MInj DistillTower

section Embed

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

omit [DecidableEq Q] in
/-- The embedding of a pure register state is the pure state of the embedded vector. -/
theorem embed_vecMulVec (ι : R → Q) (ψ : (R → F2) → ℂ) :
    embed ι (vecMulVec ψ (star ψ)) = vecMulVec (isoM ι *ᵥ ψ) (star (isoM ι *ᵥ ψ)) := by
  rw [embed, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

end Embed

section Levels

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The bad locations of a level** for a set `Φ` of faulty locations of the next level: the
locations whose truncated extended rectangle has at least two faults, a fault in the encoder of
a register qubit counting as faults of the whole first rectangle on this qubit. -/
noncomputable def jbad (lv : JLevel A R) (Φ : Finset lv.next.B.L) : Finset lv.B.L :=
  badX (fixT lv.B lv.regT).nodup (phiS (fixT lv.B lv.regT) lv.wl Φ)

/-- **Level reduction of one logical record** (Lemma 14.5 and Theorem 14.6 with an injection
prefix): the circuit of the record `κ` at the next level, with Pauli faults confined to `Φ`, has
the outcome distribution of the circuit of `κ` at the level with Pauli faults confined to the
bad locations of `Φ`. -/
theorem exists_bornLawI_jbad (lv : JLevel A R) (hg : LateMagic.JGood A lv)
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) (κ : A.C.L → Bool)
    {Φ : Finset lv.next.B.L} {F : lv.next.B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : lv.B.L → Fault, (∀ l, l ∉ jbad lv Φ → G l = 0) ∧
      bornLawI ((lv.toI σ).slice κ) (lv.toI σ).inp G =
        bornLawI ((lv.next.toI σ).slice κ) (lv.next.toI σ).inp F := by
  have hP : PrepFirstS (Set.range lv.ι) lv.fP := by
    rw [← lv.coe_regT]
    exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ).prepFirst
  obtain ⟨G', h1, h2⟩ := bornLawI_inj (C := fixT ((lv.toI σ).slice κ) lv.regT) hg.inj hP
    (wl := lv.wl) (fun r => firstOn_fixP (lv.mem_regT r) (hg.first r))
    (fun r => (hg.wlf κ r).1) (fun r => (hg.wlf κ r).2) hσ hF
  refine ⟨G', h1, ?_⟩
  rw [← bornLawI_fixT ((lv.toI σ).slice κ) lv.range_subset_regT (hg.pf κ)]
  exact h2

end Levels

end QHam
