/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCLean.FT.Hamiltonian.PreUnivThreshold
import FTQCLean.FT.Hamiltonian.PreWordGram

/-!
# The statistical distance on the scheduled tower with its prewaits

This file carries the bound of `QHam.exists_statDist_distillW_le_rw` (Theorem 15.5, p. 309, for
Clifford + `T` words with the statistical distance) to the levels with their prewaits
`QHam.jlevelP`, in which every qubit but the register qubits of the raw magic states is coupled
to the bath from time `0` (Definition 15.2, p. 308).

A fault path of the level with its prewaits is good when its part at the locations of the level
is good (`QHam.goodP`).
* The bad part is bounded by grouping the fault paths by that part (`QHam.preW`), as in
  `QHam.exists_wrongProbFF_distillP_le`: no rate is needed at the prewaits.
* The Gram form of two good fault runs with prewaits is a combination of Gram forms of good
  fault runs of the level (`QHam.exists_gram_pfill`), each of which is the consumer's law times
  a constant on the records with the factory part of the slice (`QHam.gram_pair_rw`). So the
  good slices factor through the consumer's law (`QHam.exists_qlawW_factor`).
The gluing lemma `QHam.statDist_ffFam_le` holds on every level of the composite circuit.

## Main definitions

* `QHam.lvnP`: the level `n` with its prewaits, on perfect `|T⟩` states.
* `QHam.goodP`: the good fault paths of the level with its prewaits.

## Main statements

* `QHam.gram_pair_rwP`: the Gram form of two good fault runs of the level with its prewaits.
* `QHam.exists_statDist_distillP_le_rw`: the statistical distance at every number of rounds and
  every level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7
(p. 312).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation

section Factor

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The level `n` of the scheduled tower of the composite circuit with its prewaits**, on
perfect `|T⟩` states. -/
noncomputable abbrev lvnP (n : ℕ) : ILevel (compW A M F) :=
  (jlevelP (compMagic A M F) n).toI sigmaT

/-- **The good fault paths of the level `n` with its prewaits**: those whose part at the
locations of the level is good; the faults at the prewaits are not counted. -/
def goodP (n : ℕ) (Ω : Finset (lvnP A M F n).B.L) : Prop :=
  goodW A M F (Λ := .self _) (compMagic A M F) n Ω.toLeft

/-- Goodness of a fault path with prewaits is decided as at the level without them. -/
noncomputable instance (n : ℕ) : DecidablePred (goodP A M F n) := fun Ω =>
  inferInstanceAs (Decidable (goodW A M F (Λ := .self _) (compMagic A M F) n Ω.toLeft))

/-- **The Gram form of two good fault runs of the level `n` with its prewaits** (Lemma 15.7 for
the factories, every qubit coupled before its first location). As `QHam.gram_pair_rw`, for two
fault runs of the slice `κ'` of the level with its prewaits on fault paths whose parts at the
locations of the level are good. -/
theorem gram_pair_rwP (hF : F.OutputPair) (n : ℕ) :
    GramFactors (Λ := .self _) (lvnP A M F n) (isoM (jlevelP (compMagic A M F) n).ι *ᵥ tT)
      (goodP A M F n) := by
  classical
  intro κ' Ω Ω' hΩ hΩ' N N' hN hN'
  have hg := jgood_levelW (compMagic A M F) n
  set D := (lvn A M F n).slice κ' with hD
  set φ := isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT with hφ
  obtain ⟨m, c, N₁, N₂, h1, h2, h3⟩ := exists_gram_pfill D (jtimeW (compMagic A M F) n)
    (jlevelW (compMagic A M F) n).preT (isSched_jtimeW (compMagic A M F) n)
    (jlevelW (compMagic A M F) n).range_subset_preT
    (hg.pf κ') φ (fun q hq => zeroAt_isoM hg.inj _ fun h => hq (Or.inl h)) hN hN'
  choose d hd using fun i =>
    gram_pair_rw (Λ := .self _) (S := compMagic A M F) ⟨rfl, rfl⟩ hF n κ' hΩ hΩ' (h1 i) (h2 i)
  refine ⟨∑ i, c i * d i, fun κ hκ => ?_⟩
  have e : readQ ((lvnP A M F n).slice κ') = fun p : Cfg ((lvnP A M F n).slice κ').L D.Q =>
      D.readout (regRec D.prog fun l => p.1 (Sum.inl l)) := funext fun p =>
    congrArg D.readout (funext fun l => regRec_pfill D _ _ p.1 l)
  have e' : ∀ i, gramQ (readQ D) (QRead.runF (QRead.cfgOf φ) D.prog (N₁ i))
      (QRead.runF (QRead.cfgOf φ) D.prog (N₂ i)) κ = ∑ r, if D.readout r = κ then
        gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1) (QRead.runF (QRead.cfgOf φ) D.prog (N₁ i))
          (QRead.runF (QRead.cfgOf φ) D.prog (N₂ i)) r else 0 := fun i =>
    QIn.gramQ_comp (fun p : Cfg D.L D.Q => regRec D.prog p.1) D.readout _ _ κ
  refine (congrArg (fun f => gramQ f _ _ κ) e).trans ?_
  refine (QIn.gramQ_comp (fun p : Cfg ((lvnP A M F n).slice κ').L D.Q =>
    regRec D.prog fun l => p.1 (Sum.inl l)) D.readout _ _ κ).trans ?_
  rw [sum_mul]
  have e3 : ∀ r, (if D.readout r = κ then ∑ i, c i * gramQ (fun p : Cfg D.L D.Q =>
      regRec D.prog p.1) (QRead.runF (QRead.cfgOf φ) D.prog (N₁ i))
        (QRead.runF (QRead.cfgOf φ) D.prog (N₂ i)) r else 0) = ∑ i, c i *
      if D.readout r = κ then gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
        (QRead.runF (QRead.cfgOf φ) D.prog (N₁ i)) (QRead.runF (QRead.cfgOf φ) D.prog (N₂ i)) r
      else 0 := fun r => by
    split_ifs
    · rfl
    · simp
  refine (sum_congr rfl fun r _ => (congrArg (fun z => if D.readout r = κ then z else 0)
    (h3 r)).trans (e3 r)).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, ← e' i, mul_assoc]
  exact congrArg (c i * ·) (hd i κ hκ)

end Factor

universe u

/-- **The Hamiltonian model on the scheduled tower with its prewaits, with the statistical
distance, at every number of rounds and every level.** As
`QHam.exists_statDist_distillW_le_rw`, on the level `n` with its prewaits, with at most two
coupling terms at every location of the level and none required at the prewaits; the bound is
the same. -/
theorem exists_statDist_distillP_le_rw : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModel ((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l : (jlevelW (compMagic A M (Fac.depth r)) n).B.L,
        locCount Mh.cloc Mh.steps (some (Sum.inl l)) ≤ 2) →
      2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (fun p => (compW A M (Fac.depth r)).C.readout
            (((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT).dec
              (regRec (jlevelP (compMagic A M (Fac.depth r)) n).B.prog p.1)))
            (Mh.evolution
              (vec 0 (isoM (jlevelP (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀)))
          (A.adaptLaw (embed M.ι sigmaT)) ≤
          distBound a b A M r n (2 * η) * (2 + 2 * distBound a b A M r n (2 * η)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_not_goodW_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN h₀ hh₀
  have hg : IGood (compW A M (Fac.depth r)) (lvnP A M (Fac.depth r) n) :=
    (jgood_levelP _ n).igood isDensity_sigmaT
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hM := Mh.property.isRegular
  have hW := hM.isFFFaultFamily hg
    (sum_norm_isoM (jgood_levelP (compMagic A M (Fac.depth r)) n).inj isDensity_sigmaT) hη
  have h := statDist_ffFam_le (Λ := .self _) (good := goodP A M (Fac.depth r) n) hg hW
    (gram_pair_rwP A M (Fac.depth r) (Fac.outputPair_depth r) n) hh₀.le
    (fun g hc => (congrArg norm (hM.sum_ffFam_fam hg _ hc h₀)).trans
      (((hM.withCtrl hc).norm_evolution _).trans
        ((norm_vec_isoM (jgood_levelP _ n).inj isDensity_sigmaT h₀).trans hh₀)))
    (e := distBound a b A M r n (2 * η)) fun g hc => ?_
  · exact le_of_eq_of_le (congrArg (fun v => statDist (outDistQ _ v) _)
      (hM.sum_ffFam_fam_id hg _ h₀).symm) h
  · refine (congrArg norm ?_).trans_le (hab (Λ := .self _) (S := compMagic A M (Fac.depth r))
      ⟨rfl, rfl⟩ n (by positivity) h2η ha2 hN (isLocallyBounded_of_le
        (isLocallyBounded_preW (hW.bound g hc)) (fun l => by positivity)
        fun l => mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) hη0))
    exact (sum_preW _ fun Φ => ¬ goodW A M (Fac.depth r) (Λ := .self _)
      (compMagic A M (Fac.depth r)) n Φ).symm

end QHam
