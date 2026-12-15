/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivThreshold
import FTQCLean.FT.Tower.CoherentInputGram
import FTQCLean.FT.Tower.CoherentInputLift

/-!
# Logical Pauli frames through the scheduled tower with injection

This file covers the frame half of Lemma 15.7 (p. 312) for the scheduled tower with injection
at every level (`QHam.jlevelW`). The fault paths considered are those whose level-`0` bad set
consists of input waits of raw magic states ("leaves") only.

A binary symplectic path of a slice of the level `0` avoids these leaves and starts from a Pauli
frame of the raw register. It lifts to a path of the level `n` that avoids both fault paths, and
the decoder turns the record flip of the lifted path into the record flip of the path of the
level `0`. Consequently a monomial frame of the configurations of the level `n` carries the fault
runs from `ψ` to those from `X^{u.1} Z^{u.2} ψ`, and the decoded Gram form is covariant.

This generalizes `QIn.liftL`, `QIn.exists_frame_of_path` and `QIn.gramI_pmat` in two ways: from
the input tower to the tower with injection and wait fills, and from good fault paths with
empty bad set to bad sets of leaves.

## Main definitions

* `QHam.lvn A M F n`, `QHam.lv0 A M F`: the level `n` of the scheduled tower of the composite
  circuit on perfect `|T⟩` states, and its level `0` without fills.
* `QHam.leafW A M F`: the input waits of the raw magic states (the leaves).
* `QHam.leafBad A M F n Φ`: the raw magic qubits whose input wait is in the level-`0` bad set
  of `Φ`.
* `QHam.runW A M F n N ψ`: the fault run of the level `n` with location operators `N` from the
  raw register state `ψ`.
* `QHam.gR A M F κ' κ`: the level-`0` effect of the logical record `κ` in the slice `κ'`, pulled
  back to the raw register.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.2 and 13.4-13.5 for magic states.
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The level `n` of the scheduled tower of the composite circuit on perfect `|T⟩` states.** -/
noncomputable abbrev lvn (n : ℕ) : ILevel (compW A M F) :=
  (jlevelW (compMagic A M F) n).toI sigmaT

/-- **The level `0` of the composite circuit** (without wait fills) on perfect `|T⟩` states:
the circuit itself, whose logical record is its record. -/
noncomputable abbrev lv0 : ILevel (compW A M F) :=
  (jlevel (compMagic A M F) 0).toI sigmaT

/-- **The input waits of the raw magic states** among the locations of the composite circuit. -/
noncomputable def leafW : Finset (compW A M F).C.L := univ.image Sum.inl

open scoped Classical in
/-- **The bad leaves of a fault path of the level `n`**: the raw magic qubits whose input wait
belongs to the level-`0` bad set of the fault path. -/
noncomputable def leafBad (n : ℕ) (Φ : Finset (jlevelW (compMagic A M F) n).B.L) :
    Finset (Rm × F.Lv) :=
  univ.filter fun x => Sum.inl x ∈ jbadToW (compMagic A M F) n Φ

/-- **The fault run of the level `n`** with the location operators `N`, from the raw register
state `ψ` placed in the raw magic qubits of the level. -/
noncomputable def runW (n : ℕ)
    (N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (ψ : (Rm × F.Lv → F2) → ℂ) :
    Cfg (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q → ℂ :=
  QRead.runF (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ ψ))
    (jlevelW (compMagic A M F) n).B.prog N

/-- **The ideal effect of a logical record on the raw register**: the level-`0` effect
`∑_{m ↦ κ} K_mᴴ K_m` of the record `κ` in the slice `κ'`, pulled back along the placement of
the raw register. -/
noncomputable def gR (κ' κ : (compW A M F).C.L → Bool) :
    Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ :=
  (isoM (jlevel (compMagic A M F) 0).ι)ᴴ *
    @id (Matrix ((jlevel (compMagic A M F) 0).B.Q → F2) ((jlevel (compMagic A M F) 0).B.Q → F2) ℂ)
      (gE ((lv0 A M F).slice κ') κ) *
    isoM (jlevel (compMagic A M F) 0).ι

-- SKEL unit=g15.dist_lift size=L route=induction on n as QIn.liftL; liftI per level
/-- **The lift of a leaf-avoiding path to every level of the scheduled tower** (the frame half of
Lemma 15.7). Let a binary symplectic path of the slice `κ'` of the level `0` avoid a set `Ψ₀` of
locations. Suppose it starts from the frame `X^{u.1} Z^{u.2}` of the raw register, placed in the
raw magic qubits. Then for any two fault paths of the level `n` whose level-`0` bad sets lie in
`Ψ₀`, there are:
* a frame `W₀` acting on the placed raw register as `X^{u.1} Z^{u.2}`;
* a path of the slice `κ'` of the level `n` from `W₀` that avoids both fault paths;
* the record flip `F'` of that path, which the decoder of `κ'` turns into the record flip of
  the level-`0` path. -/
theorem liftW (κ' : (compW A M F).C.L → Bool) (Ψ₀ : Finset (compW A M F).C.L)
    (u : Fr (Rm × F.Lv)) (wf : Fr (compW A M F).C.Q) (Fl : (compW A M F).C.L → Bool)
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) (Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L)
    (hΦ : jbadToW (compMagic A M F) n Φ ∪ jbadToW (compMagic A M F) n Φ' ⊆ Ψ₀) :
    ∃ (W₀ W' : Fr (jlevelW (compMagic A M F) n).B.Q)
      (F' : (jlevelW (compMagic A M F) n).B.L → Bool),
      (∀ ψ, pmat W₀.1 W₀.2 *ᵥ (isoM (jlevelW (compMagic A M F) n).ι *ᵥ ψ) =
        isoM (jlevelW (compMagic A M F) n).ι *ᵥ (pmat u.1 u.2 *ᵥ ψ)) ∧
      SPath ((lvn A M F n).slice κ').basis ((lvn A M F n).slice κ').had
        ((lvn A M F n).slice κ').ph (Φ ∪ Φ') (lvn A M F n).B.prog W₀ W' F' ∧
      ∀ ρ, (lvn A M F n).roK κ' (ρ + regRec (lvn A M F n).B.prog F') =
        (lvn A M F n).roK κ' ρ +
          (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool) := by
  sorry

/-- **A logical Pauli frame through the level `n`.** For a leaf-avoiding path of the slice `κ'`
of the level `0` from the raw frame `u`, and two fault paths whose level-`0` bad sets lie in the
avoided set, one monomial symmetry of the configurations of the level `n` does both of:
* it shifts the decoded record by the record flip of the path;
* it maps the fault runs on both paths from `ψ` to those from `X^{u.1} Z^{u.2} ψ`. -/
theorem exists_frame_jlevelW (κ' : (compW A M F).C.L → Bool) {Ψ₀ : Finset (compW A M F).C.L}
    {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q} {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ∪ jbadToW (compMagic A M F) n Φ' ⊆ Ψ₀)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ V : PFrame (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q,
      (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧
      (∀ p, readQ ((lvn A M F n).slice κ') (V.shiftE p) =
        readQ ((lvn A M F n).slice κ') p +
          (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) ∧
      (∀ ψ, runW A M F n N (pmat u.1 u.2 *ᵥ ψ) = V.act (runW A M F n N ψ)) ∧
      ∀ ψ, runW A M F n N' (pmat u.1 u.2 *ᵥ ψ) = V.act (runW A M F n N' ψ) := by
  obtain ⟨W₀, W', F', hlog, hs, hdec⟩ := liftW A M F κ' Ψ₀ u wf Fl hpath n Φ Φ' hΦ
  set D := (lvn A M F n).slice κ'
  let U : PFrame D.L D.Q := ⟨0, fun _ _ => 1, ⟨W₀.1, W₀.2, 0⟩⟩
  obtain ⟨V, hV, -, -, hfl⟩ := exists_achain_of_spath D D.prog U W' F' D.nodup
    (fun _ _ => ⟨rfl, rfl⟩) hs
  have hsub : ∀ x ∈ D.prog, x ∈ D.prog := fun _ h => h
  have hcph : ∀ l b, star (V.cph l b) * V.cph l b = 1 :=
    chain_cph_unit (chain_of_achain _ (idealM_mem_frames _ ∅) (empty_subset _) hV hsub)
      fun _ _ => by simp [U]
  have hrun : ∀ {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ},
      N ∈ Frames D Ψ → Ψ ⊆ Φ ∪ Φ' →
        ∀ ψ, runW A M F n N (pmat u.1 u.2 *ᵥ ψ) = V.act (runW A M F n N ψ) := by
    intro Ψ N hN hΨ ψ
    have h := foldl_slotC_act N _ U V (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ ψ))
      (chain_of_achain D hN hΨ hV hsub)
    rw [act_cfgOf' U rfl fun _ _ => rfl] at h
    unfold runW QRead.runF
    rw [← hlog ψ]
    exact h
  refine ⟨V, hcph, fun p => ?_, hrun hN subset_union_left, hrun hN' subset_union_right⟩
  have key : ∀ s : D.L → Bool, (lvn A M F n).roK κ' (regRec D.prog (s + V.flip)) =
      (lvn A M F n).roK κ' (regRec D.prog s) +
        (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool) := fun s => by
    have e : regRec D.prog V.flip = regRec D.prog F' := regRec_congr _ fun y hy => hfl y hy
    rw [regRec_add, e]
    exact hdec _
  exact key p.1

/-- **Logical Pauli covariance of the decoded Gram form at the level `n`.** For a leaf-avoiding
path from the raw frame `u` with record flip `t`, the decoded Gram form at `κ` of the runs from
`X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` equals the decoded Gram form at `κ + t` of the runs
from `ψ` and `φ`. -/
theorem gramW_pmat (κ' : (compW A M F).C.L → Bool) {Ψ₀ : Finset (compW A M F).C.L}
    {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q} {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ∪ jbadToW (compMagic A M F) n Φ' ⊆ Ψ₀)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ')
    (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool) :
    gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N (pmat u.1 u.2 *ᵥ ψ))
        (runW A M F n N' (pmat u.1 u.2 *ᵥ φ)) κ =
      gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ)
        (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) := by
  obtain ⟨V, hc, hsh, h1, h2⟩ := exists_frame_jlevelW A M F κ' hpath n hΦ hN hN'
  rw [h1, h2, PFrame.act_eq_mono, PFrame.act_eq_mono]
  exact gramQ_symm _ V.shiftE V.mono (PFrame.star_mul_self_mono hc) _ hsh _ _ κ

end QHam
