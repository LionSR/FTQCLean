/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillTower
import FTQCLean.FT.Hamiltonian.LevelInvariants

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
    obtain ⟨G₁, h1, e1⟩ := exists_bornLawI_jbad (jlevel M n) (jgood_level M n).toLate hσ κ hF
    obtain ⟨G, h, e⟩ := ih h1
    exact ⟨G, h, e.trans e1⟩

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
  set lv := (jlevel M n).toI σ
  have hg : IGood A lv := (jgood_level M n).igood hσ
  obtain ⟨G, hG, e⟩ := exists_bornLawI_jbadTo M hσ (lv.dec ρ) n hF
  refine ⟨G, hG, ?_⟩
  rw [e]
  unfold bornLawI
  refine Finset.sum_pos' (fun r _ => ?_) ⟨ρ, Finset.mem_univ ρ, ?_⟩
  · exact ite_nonneg (recDistI_nonneg (lv.slice (lv.dec ρ)) hg.inp.psd F r) le_rfl
  · rwa [ite_eq_left (ILevel.roK_dec hg ρ)]

variable [DecidableEq Out]

/-- **The level `0` without faults is the ideal circuit**: a logical record of positive
probability in its own circuit, on the register `σ`, has an outcome of positive probability in
the adaptive Born law of the circuit. -/
theorem adaptLaw_pos_of_level0 (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool)
    (h : 0 < bornLawI (((jlevel M 0).toI σ).slice κ) ((jlevel M 0).toI σ).inp 0 κ) :
    0 < A.adaptLaw (embed M.ι σ) (A.C.readout κ) := by
  have hψ : (embed M.ι σ).PosSemidef := (isDensity_embed M.inj hσ).psd
  have e1 : bornLawI (((jlevel M 0).toI σ).slice κ) ((jlevel M 0).toI σ).inp 0 κ =
      recDistI (((jlevel M 0).toI σ).slice κ) ((jlevel M 0).toI σ).inp 0 κ :=
    (Finset.sum_ite_eq' Finset.univ κ _).trans (ite_eq_left (Finset.mem_univ κ))
  have e2 : recDistI (((jlevel M 0).toI σ).slice κ) ((jlevel M 0).toI σ).inp 0 κ =
      recDistI (reflag A.C (A.had κ) (A.ph κ) A.C.readout) (embed M.ι σ) 0 κ :=
    rfl
  rw [e1, e2] at h
  unfold FCircuit.adaptLaw
  refine Finset.sum_pos' (fun r _ => ?_) ⟨κ, Finset.mem_univ κ, ?_⟩
  · exact ite_nonneg (recDistI_nonneg (reflag A.C (A.had r) (A.ph r) A.C.readout) hψ 0 r) le_rfl
  · rwa [ite_eq_left rfl]

end Levels

section Distill

variable {Out Rm : Type} [Finite Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)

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
  classical
  have hinr : ∀ l, (Sum.inr l : (compW A M F).C.L) ∉ Φ := fun l h =>
    hΦ {Sum.inr l} (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩))
      (Finset.singleton_subset_iff.mpr h)
  have hE : ∀ l, G (.inr l) = 0 := fun l => hG _ (hinr l)
  set lv := (jlevel (compMagic A M F) 0).toI sigmaT
  have hg : IGood (compW A M F) lv := (jgood_level _ 0).igood (isDensity_sigmaL F)
  have hpos : 0 < lv.lawG (fun _ => G) ((compW A M F).C.readout κ) := by
    unfold ILevel.lawG
    refine Finset.sum_pos' (fun κ' _ => ite_nonneg
      ((isProbDist_bornLawI (lv.slice κ') hg.inp G).nonneg κ') le_rfl)
      ⟨κ, Finset.mem_univ κ, ?_⟩
    rwa [ite_eq_left rfl]
  rw [lawG0_waits A M F G hE] at hpos
  obtain ⟨h1, h2, h3⟩ := phiT_props (leafQ_injective A M F)
  have hP : ∀ z ∈ waitList A M F, ∃ q, z.2 = .wait q := fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨_, rfl⟩
  have hB : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ Finset.univ.filter fun x => G (.inl (r, x)) ≠ 0 := by
    intro r S hS h
    refine hΦ _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩)) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hne := (Finset.mem_filter.mp (h hx)).2
    by_contra hn
    exact hne (hG _ hn)
  refine hpos.trans_eq (congrFun (comp_adaptLaw A M F _ ((norm_wK _ _ hP _).trans h3) _ hB
    (fun r x hx => ?_) fun q hq => ?_) _)
  · refine facT_wK _ _ hP _ (fun z hz hzq => ?_) _ (h1 (r, x))
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    have : y = (r, x) := leafQ_injective A M F (Op.wait.inj hzq)
    subst this
    by_contra hne
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  · refine zeroAt_wK _ _ hP _ (fun z hz hzq => ?_) _ (h2 _ fun y e => gr_ne_inl A M F hq e)
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    exact gr_ne_inl A M F hq (Op.wait.inj hzq)

end Distill

end QHam
