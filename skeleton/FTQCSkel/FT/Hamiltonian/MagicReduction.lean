/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillTower

/-!
# Level reduction of one logical record of a tower with magic states

The tower `MInj.jlevel` injects the register of magic states at every level: a level is the
fault-tolerant simulation of the level below, preceded by the encoders of the register. For one
logical record `κ`, the circuit of the record at a level with Pauli faults confined to a set `Φ`
has the outcome distribution of the circuit of the record at the level below with Pauli faults
confined to the bad locations of `Φ` (`MInj.bornLawI_inj`). This file names the bad locations,
iterates the reduction down to the level `0`, and states what a fault path does there: without
faults the outcome is one of the ideal circuit; in a circuit whose magic states come from
distillation factories, faults that contain no malignant set of the level `0` still give an
outcome of the ideal circuit on perfect magic states.

These statements are about Pauli faults in single circuits; they are the input of the support
argument of the Hamiltonian model (`QHam.HamModel.recDistI_pos_of_W`).

## Main definitions

* `QHam.jbad lv Φ`: the bad locations of a level for the faults `Φ` of the next level.
* `QHam.jbadTo M n Φ`: the bad locations of the level `0` for the faults `Φ` of the level `n`.

## Main statements

* `QHam.exists_bornLawI_jbad`, `QHam.exists_bornLawI_jbadTo`: level reduction of one record.
* `QHam.exists_level0_of_recDistI_pos`: a record of positive probability at the level `n` gives
  its logical record positive probability at the level `0`, with faults in `jbadTo`.
* `QHam.adaptLaw_pos_of_level0`: at the level `0` without faults.
* `QHam.comp_adaptLaw_pos_of_level0`: at the level `0` of a circuit with distillation factories,
  with faults containing no malignant set.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (gates by magic-state injection), Sections 13.4-13.5 (distillation), Lemma 14.5 and
Theorem 14.6 (level reduction), used in the proof of Theorem 15.5 (p. 309).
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

/-- **The bad locations of the level `0`** for a set of faulty locations of the level `n`:
the reduction `QHam.jbad`, iterated. -/
noncomputable def jbadTo (M : MagicIn A R) :
    (n : ℕ) → Finset (jlevel M n).B.L → Finset (jlevel M 0).B.L
  | 0, Φ => Φ
  | n + 1, Φ => jbadTo M n (jbad (jlevel M n) Φ)

/-- **Level reduction of one logical record** (Lemma 14.5 and Theorem 14.6 with an injection
prefix): the circuit of the record `κ` at the next level, with Pauli faults confined to `Φ`, has
the outcome distribution of the circuit of `κ` at the level with Pauli faults confined to the
bad locations of `Φ`. -/
theorem exists_bornLawI_jbad (lv : JLevel A R) (hg : JGood A lv)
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

/-- **Level reduction of one logical record, down the tower**: the circuit of the record `κ` at
the level `n` with Pauli faults confined to `Φ` has the outcome distribution of the circuit of
`κ` at the level `0` with Pauli faults confined to `jbadTo M n Φ`. -/
theorem exists_bornLawI_jbadTo (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool) :
    ∀ (n : ℕ) {Φ : Finset (jlevel M n).B.L} {F : (jlevel M n).B.L → Fault},
      (∀ s, s ∉ Φ → F s = 0) →
      ∃ G : (jlevel M 0).B.L → Fault, (∀ l, l ∉ jbadTo M n Φ → G l = 0) ∧
        bornLawI (((jlevel M 0).toI σ).slice κ) ((jlevel M 0).toI σ).inp G =
          bornLawI (((jlevel M n).toI σ).slice κ) ((jlevel M n).toI σ).inp F := by
  intro n
  induction n with
  | zero => exact fun {Φ F} hF => ⟨F, hF, rfl⟩
  | succ n ih =>
    intro Φ F hF
    obtain ⟨G₁, h1, e1⟩ := exists_bornLawI_jbad (jlevel M n) (jgood_level M n) hσ κ hF
    obtain ⟨G, h, e⟩ := ih h1
    exact ⟨G, h, e.trans e1⟩

-- SKEL unit=g15.magic_reduction size=S route=roK_dec, recDistI_nonneg, exists_bornLawI_jbadTo
/-- **From a record of the level `n` to the level `0`.** If the circuit of the logical record
decoded from a physical record `ρ` gives `ρ` positive probability with Pauli faults confined to
`Φ`, then the circuit of this logical record at the level `0`, with Pauli faults confined to
`jbadTo M n Φ`, gives the logical record positive probability. -/
theorem exists_level0_of_recDistI_pos (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ) {Φ : Finset (jlevel M n).B.L} {F : (jlevel M n).B.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (ρ : (jlevel M n).B.L → Bool)
    (h : 0 < recDistI (((jlevel M n).toI σ).slice (((jlevel M n).toI σ).dec ρ))
      ((jlevel M n).toI σ).inp F ρ) :
    ∃ G : (jlevel M 0).B.L → Fault, (∀ l, l ∉ jbadTo M n Φ → G l = 0) ∧
      0 < bornLawI (((jlevel M 0).toI σ).slice (((jlevel M n).toI σ).dec ρ))
        ((jlevel M 0).toI σ).inp G (((jlevel M n).toI σ).dec ρ) := by
  sorry

variable [DecidableEq Out]

-- SKEL unit=g15.magic_reduction size=S route=the term of the record κ in the sum of adaptLaw
/-- **The level `0` without faults is the ideal circuit**: a logical record of positive
probability in its own circuit, on the register `σ`, has an outcome of positive probability in
the adaptive Born law of the circuit. -/
theorem adaptLaw_pos_of_level0 (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool)
    (h : 0 < bornLawI (((jlevel M 0).toI σ).slice κ) ((jlevel M 0).toI σ).inp 0 κ) :
    0 < A.adaptLaw (embed M.ι σ) (A.C.readout κ) := by
  sorry

end Levels

section Distill

variable {Out Rm : Type} [Finite Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)

-- SKEL unit=g15.magic_reduction size=M route=lawG0_waits and comp_adaptLaw, as in level0_good
/-- **The level `0` of a circuit with distillation factories, with faults containing no
malignant set**: if the faults `G` are confined to a set `Φ` that contains no malignant set of
the level `0` (no location other than an input wait of a raw magic state, and no malignant set
of leaves of a factory), a logical record of positive probability in its own circuit on the raw
magic states `|T⟩` has an outcome of positive probability in the circuit `A` on perfect magic
states. -/
theorem comp_adaptLaw_pos_of_level0 {Φ : Finset (compW A M F).C.L}
    (hΦ : ∀ S ∈ malSet A M F, ¬ S ⊆ Φ) {G : (compW A M F).C.L → Fault}
    (hG : ∀ l, l ∉ Φ → G l = 0) (κ : (compW A M F).C.L → Bool)
    (h : 0 < bornLawI (((jlevel (compMagic A M F) 0).toI sigmaT).slice κ)
      ((jlevel (compMagic A M F) 0).toI sigmaT).inp G κ) :
    0 < A.adaptLaw (embed M.ι sigmaT) ((compW A M F).C.readout κ) := by
  sorry

end Distill

end QHam
