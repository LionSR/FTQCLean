/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwFactor

/-!
# Theorem 15.5 for Clifford + `T` words with the statistical distance

This file proves the threshold theorem for circuits that consume magic states distilled inside the
simulation, with the statistical distance as the measure of the error. The hypothesis of the
general statement is a locally bounded family of fault-path operators (Lemma 15.7, p. 312), for
the locations of the composite circuit in any order that gives the same branch operators
(`QHam.exists_statDist_of_isFFFaultFamily`). Its proof joins three facts:
* the operators on the fault paths that are not good have a small sum
  (`QHam.exists_sum_not_goodW_le`);
* the good fault runs of every record factor through the law of the consumer
  (`QHam.gram_pair_rw`), by the Gram form of two fault runs with operators on the union of their
  bad leaves and the record-conditional correctness of the factories
  (`DistillTower.Fac.outputPair_depth`);
* the laws of the records glue to the outcome distribution (`QHam.statDist_ffFam_le`).

The Hamiltonian models of Definition 15.2 (p. 308) give such families (Lemma 15.6,
`HamNoise.HamModel.IsRegular.isFFFaultFamily`). This gives Theorem 15.5 (p. 309) for words of
Clifford and `T` gates, `QHam.Thm155WordDistance`.

## Main statements

* `QHam.exists_statDist_of_isFFFaultFamily`: the statistical distance at every number of rounds
  and every level, for families of fault-path operators.
* `QHam.exists_statDist_ffHamModel_le`, `QHam.exists_statDist_distillW_le_rw`: the same for
  Hamiltonian models with feed-forward.
* `QHam.exists_ffSimulates_of_le`: the simulation at every number of rounds and every level.
* `QHam.thm155WordDistance_rw`: Theorem 15.5 for words with the statistical distance.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7
(p. 312); Sections 13.2 and 13.4-13.5 for magic states.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

universe u

/-- **The outcome distribution of a family of fault-path operators, at every number of rounds and
every level** (Theorem 15.5 in the form given by Lemma 15.7). There are constants `a, b ≥ 1` with
the following property. Take a circuit `A` consuming magic states, each fed by a factory of `r`
rounds, the composite circuit with its locations in any order (`QHam.Listing`), a magic register
`S` consisting of its leaves, and a locally bounded family of fault-path operators with the rate
`p` of the level `n` of the scheduled tower, from perfect raw magic states, with `p ≤ 1`, `a p ≤ 1`
and `N₀ (a p) ^ (2 ^ n) ≤ 1`. If the total operators with feed-forward have normalized values at an
initial state `h₀` of the bath with `‖h₀‖ ≤ 1`, then the outcome distribution is within statistical
distance `e (2 + 2 e)` of the law of `A` on perfect magic states, `e` the bound `QHam.malBound` on
the bad fault paths. -/
theorem exists_statDist_of_isFFFaultFamily : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
      {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜},
      IsLeafReg A M (Fac.depth r) S → ∀ (n : ℕ) {H₀ : Type u} [NormedAddCommGroup H₀]
        [NormedSpace ℂ H₀] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        {W : ((compW A M (Fac.depth r)).C.L → Bool) → Finset (SMagic.lvn S n).B.L →
          H₀ →L[ℂ] StateSp (Cfg (SMagic.lvn S n).B.L (SMagic.lvn S n).B.Q) H} {p : ℝ},
        IsFFFaultFamily (SMagic.lvn S n) (isoM (jlevelW S n).ι *ᵥ tT) W (fun _ => p) →
        0 ≤ p → p ≤ 1 → a * p ≤ 1 →
        (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * p) ^ 2 ^ n ≤ 1 →
        ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
          (∀ g, IsCausalMap (relist (compW A M (Fac.depth r)) Λ) g →
            ‖(∑ Φ, ffFam (SMagic.lvn S n) g W Φ) h₀‖ = 1) →
          ∀ e : ℝ, e = malBound a b (Fintype.card (jlevelW S 0).B.L)
              (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n p →
            statDist (outDistQ (fun q => (compW A M (Fac.depth r)).C.readout
                ((SMagic.lvn S n).dec (regRec (SMagic.lvn S n).B.prog q.1)))
                ((∑ Φ, ffFam (SMagic.lvn S n) id W Φ) h₀))
              (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_not_goodW_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out Rm _ _ _ _ A M r Λ 𝓜 _ S hS n H₀ _ _ H _ _ W p hW hp hp1 hap hN h₀ h1 hn e he
  have hg : IGood _ (SMagic.lvn S n) := (SMagic.jgood_levelW S n).igood isDensity_sigmaT
  exact statDist_ffFam_le hg hW (hd := Classical.decPred _)
    (gram_pair_rw hS (Fac.outputPair_depth r) n) h1 hn fun g hc =>
      (hab hS n hp hp1 hap hN (hW.bound g hc)).trans_eq he.symm

/-- **The Hamiltonian model on the scheduled tower with distillation factories, with the
statistical distance, at every number of rounds and every level.** There are constants
`a, b ≥ 1` with the following property. Take a circuit `A` consuming magic states, each fed by a
factory of `r` rounds, the composite circuit with its locations in any order, a magic register
consisting of its leaves, and a model with feed-forward of the level `n` of the scheduled tower.
Assume:
* its coupling terms have norm at most `η`;
* there are at most two of them at every location;
* `2 a η ≤ 1` and `N₀ (2 a η) ^ (2 ^ n) ≤ 1`.
Start from perfect raw magic states and a normalized bath state. Then the distribution of the
outcomes is within statistical distance `e (2 + 2 e)` of the law of `A` on perfect magic states,
where `e = (1 + c) ^ N (1 + malCost r ω) ^ K - 1` (`QHam.malBound`), with `c = N₀ (2 a η) ^ (2 ^ n)`
and `ω = b (4 η + c)`. -/
theorem exists_statDist_ffHamModel_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
      {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜},
      IsLeafReg A M (Fac.depth r) S → ∀ (n : ℕ) {H : Type u} [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (Mh : FFHamModel (SMagic.lvn S n) H k)
        {η : ℝ}, (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
        (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) → 2 * η ≤ 1 → a * (2 * η) ≤ 1 →
        (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * (2 * η)) ^ 2 ^ n ≤ 1 →
        ∀ h₀ : H, ‖h₀‖ = 1 → ∀ e : ℝ, e = malBound a b (Fintype.card (jlevelW S 0).B.L)
            (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n (2 * η) →
          statDist (outDistQ (fun q => (compW A M (Fac.depth r)).C.readout
              ((SMagic.lvn S n).dec (regRec (SMagic.lvn S n).B.prog q.1)))
              (Mh.evolution (vec 0 (isoM (jlevelW S n).ι *ᵥ tT) h₀)))
            (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_of_isFFFaultFamily.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out Rm _ _ _ _ A M r Λ 𝓜 _ S hS n H _ _ _ k Mh η hη hm h2η haη hN h₀ hh₀ e he
  have hj := SMagic.jgood_levelW S n
  have hg : IGood _ (SMagic.lvn S n) := hj.igood isDensity_sigmaT
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hφ : ∑ y, ‖(isoM (jlevelW S n).ι *ᵥ tT) y‖ ^ 2 = 1 := sum_norm_isoM hj.inj isDensity_sigmaT
  have hM := Mh.property.isRegular
  have hW := HamNoise.HamModel.isFFFaultFamily_mul (m := 2) (hM.isFFFaultFamily hg hφ hη) hη hm
  rw [Nat.cast_ofNat] at hW
  have h := hab hS n hW (by positivity) h2η haη hN h₀ hh₀.le (fun g hc =>
    (congrArg norm (hM.sum_ffFam_fam hg _ hc h₀)).trans
      (((hM.withCtrl hc).norm_evolution _).trans
        ((norm_vec_isoM hj.inj isDensity_sigmaT h₀).trans hh₀))) e he
  exact le_of_eq_of_le (congrArg (fun v => statDist (outDistQ _ v) _)
    (hM.sum_ffFam_fam_id hg _ h₀).symm) h

/-- **The Hamiltonian model on the scheduled tower with distillation factories, with the
statistical distance, at every number of rounds and every level**:
`QHam.exists_statDist_ffHamModel_le` for the composite circuit in its own order. -/
theorem exists_statDist_distillW_le_rw : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModel ((jlevelW (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) → 2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (fun p => (compW A M (Fac.depth r)).C.readout
            (((jlevelW (compMagic A M (Fac.depth r)) n).toI sigmaT).dec
              (regRec (jlevelW (compMagic A M (Fac.depth r)) n).B.prog p.1)))
            (Mh.evolution
              (vec 0 (isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀)))
          (A.adaptLaw (embed M.ι sigmaT)) ≤
          distBound a b A M r n (2 * η) * (2 + 2 * distBound a b A M r n (2 * η)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_ffHamModel_le.{u}
  exact ⟨a, b, ha, hb, fun A M r n k Mh _ hη hm h1 h2 hN h₀ hh₀ =>
    hab (Λ := .self _) (S := compMagic A M (Fac.depth r)) ⟨rfl, rfl⟩ n Mh hη hm h1 h2 hN h₀ hh₀
      _ rfl⟩

/-- **A level of the scheduled tower with distillation factories simulates the circuit** in the
Hamiltonian model (`QHam.FFSimulates`), at every number of rounds and every level: the constants and
the hypotheses are those of `QHam.exists_statDist_ffHamModel_le`, and the model is
`QHam.exists_ffHamModelW`. -/
theorem exists_ffSimulates_of_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
      {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜},
      IsLeafReg A M (Fac.depth r) S → ∀ (n : ℕ) (H : Type u) [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [CompleteSpace H] {η e δ : ℝ}, 0 ≤ η → 2 * η ≤ 1 →
        a * (2 * η) ≤ 1 → (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * (2 * η)) ^ 2 ^ n ≤ 1 →
        e = malBound a b (Fintype.card (jlevelW S 0).B.L)
          (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n (2 * η) →
        e * (2 + 2 * e) ≤ δ →
        FFSimulates H (SMagic.lvn S n) (jtimeW S n) (isoM (jlevelW S n).ι *ᵥ tT)
          (A.adaptLaw (embed M.ι sigmaT)) η δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_ffHamModel_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out Rm _ _ _ _ A M r Λ 𝓜 _ S hS n H _ _ _ η e δ hη0 h2η haη hN he heδ HB hB hBm hBc g hgs
    hgm hgc hgη
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ :=
    exists_ffHamModelW S isDensity_sigmaT n HB hB hBm hBc g hgs hgm hgc hη0 hgη
  exact ⟨Mh, h1, h2, h5, fun h₀ hh₀ => (hab hS n Mh h3 h4 h2η haη hN h₀ hh₀ e he).trans heδ⟩

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
statistical distance** (Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2). The
simulation, its schedule and the model are constructed. There is a threshold `pT > 0` with the
following property. Take any bath `H`, any word `gl` of Clifford gates and `T`, `T†` on the
register `|0…0⟩`, any coupling strength `η < pT` and any `ε > 0`. Then there are a number `r`
of rounds of distillation and a level `n` of the scheduled tower of the word such that the
following holds. For every continuous self-adjoint Hamiltonian of the bath and every continuous
self-adjoint coupling of each qubit to the bath of norm at most `η`, there is a Hamiltonian model
with feed-forward of the level with its constructed schedule, in which every qubit is coupled to
the bath at all times between its first and its last location. From every normalized state of
the bath, the distribution of the outcomes is within statistical distance `ε` of the output
distribution of the word.

Restrictions with respect to the book's statement:

* exact words of Clifford gates and `T`, `T†`, the ancillas of the gates included. The raw
  magic states are perfect `|T⟩` on the input qubits of the factories at the physical level.
  Each is present from its first location, a wait followed by its encoders, which are coupled
  to the bath. A faulty preparation of the raw states is modelled by these locations only;
* the qubits of the computer at a time step are the alive ones: a qubit is coupled to the bath
  from its first location to its last, not before its preparation and not after its measurement
  (see the module docstring of `FTQCLean.FT.Hamiltonian.UnivThreshold`);
* the numbers `r` and `n` are not given in closed form. The level `0` is scheduled with one
  location per time step, so the size bound is quadratic in the size of the circuit with its
  factories;
* the controller is noiseless and instantaneous. The bath is any complete inner product space
  with a pure initial state. The Hamiltonian of the bath and the couplings are bounded,
  self-adjoint and continuous in time. The cells of the record are noiseless, as in
  Definition 15.2. -/
theorem thm155WordDistance_rw : Thm155WordDistance.{u} := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ffSimulates_of_le.{u}
  refine ⟨1 / (13440 * a * b), by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, h⟩ := exists_rounds_level_word ha hb (by positivity : 0 ≤ 2 * η)
    (two_mul_lt_of_lt hηT) hδ gl
  obtain ⟨hs, h2η, haη, hN, -, -, he⟩ := h n le_rfl
  refine ⟨r, n, hs, ?_⟩
  rw [← adaptLaw_ccirc_word]
  exact hab (Λ := .self _) (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ⟨rfl, rfl⟩
    n H hη0 h2η haη hN rfl he

end QHam
