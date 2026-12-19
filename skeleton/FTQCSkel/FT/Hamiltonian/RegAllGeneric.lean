/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MixedThreshold
import FTQCLean.FT.Hamiltonian.PreTowerS
import FTQCLean.FT.Hamiltonian.PreUnivThreshold
import FTQCLean.FT.Hamiltonian.PreWordFactor
import FTQCSkel.FT.Hamiltonian.RegAllModel
import FTQCSkel.FT.Hamiltonian.RegAllFFModel

/-!
# Theorem 15.5 for every Hamiltonian model with integrable terms

The forms of Theorem 15.5 (p. 309) that hold for every Hamiltonian model of a level of a tower
(the schedule and the attribution of the coupling terms to the locations being part of the
model), for the models of Definition 15.2 (p. 308) with no regularity in time
(`QHam.HamModelReg`, `QHam.FFHamModelReg`): the terms of the system Hamiltonian, the Hamiltonian
of the bath and the coupling terms are integrable in time. Each follows from the form for the
models continuous during each time step, of whose evolutions the evolution is a limit.

## Main statements

* `QHam.exists_level_polylog_of_hamModelReg`, `QHam.exists_level_polylog_statDist_of_hamModelReg`,
  `QHam.exists_level_polylog_statDist_of_hamModelReg_mixed`,
  `QHam.exists_level_polylog_statDist_of_hamModelReg_pre`: the Clifford tower.
* `QHam.exists_statDist_distillW_le_reg`, `QHam.exists_statDist_distillP_le_reg`,
  `QHam.exists_wrongProbFF_distillW_le_reg`, `QHam.exists_wrongProbFF_distillP_le_reg`: the
  scheduled tower with distillation factories, without and with its prewaits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded QCohAKP

section Clifford

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 with no regularity in time, for
the Clifford tower** (Gottesman, Theorem 15.5, p. 309, with Definition 15.2, p. 308). As
`QHam.exists_level_polylog_of_hamModel`, for every Hamiltonian model of the level-`L` simulation
whose terms are integrable in time (`QHam.HamModelReg`): the final state gives an outcome that
the ideal circuit never gives with probability at most `(δ ‖h₀‖) ^ 2`.

**Scope restriction (relative to Theorem 15.5):** those of
`QHam.exists_level_polylog_of_hamModel` other than the continuity in time; the Hamiltonian of
the bath is bounded at each time. -/
theorem exists_level_polylog_of_hamModelReg (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModelReg (towerS C L) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H,
        wrongProbQ C (towerS C L) (M.evolution (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · obtain ⟨L, -, hL⟩ := exists_level_polylog_of_hamModel (H := ℂ) C hC hη0 hm0 hlt hδ hδ1
    refine ⟨L, fun r M _ _ h₀ => ?_, hL⟩
    have h0 : wrongProbQ C (towerS C L) (M.evolution (initVec _ _ h₀)) = 0 :=
      sum_eq_zero fun p _ => by
        rw [Subsingleton.elim (M.evolution (initVec _ _ h₀) p) 0, norm_zero,
          zero_pow two_ne_zero]
    rw [h0]
    positivity
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog_of_hamModel (H := H) C hC hη0 hm0 hlt hδ hδ1
  refine ⟨L, fun r M hη hm h₀ => ?_, hcard⟩
  have hS : IsClosed {U : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H |
      wrongProbQ C (towerS C L) (U (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2} := by
    refine isClosed_le ?_ continuous_const
    unfold wrongProbQ
    fun_prop
  exact M.evolution_mem_of_isClosed hη hS fun M' hs _ hc hη' =>
    hL r M' hη' (by rw [hc, hs]; exact hm) h₀

variable [Fintype Out]

/-- **Theorem 15.5 in the Hamiltonian model with no regularity in time, as a statistical
distance, with its overhead and the schedule as part of the model.** As
`QHam.exists_level_polylog_statDist_of_hamModel`, for every Hamiltonian model of the level-`L`
simulation whose terms are integrable in time (`QHam.HamModelReg`): from a normalized bath
state the outcome distribution is within statistical distance `5 δ` of the ideal one.

**Scope restriction (relative to Theorem 15.5):** those of
`QHam.exists_level_polylog_statDist_of_hamModel` other than the continuity in time; the
Hamiltonian of the bath is bounded at each time. -/
theorem exists_level_polylog_statDist_of_hamModelReg (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModelReg (towerS C L) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
          5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨L, hL, hcard⟩ :=
    exists_level_polylog_statDist_of_hamModel (H := H) C hC hη0 hm0 hlt hδ hδ1
  refine ⟨L, fun r M hη hm h₀ hn₀ => ?_, hcard⟩
  have hS : IsClosed {U : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H |
      statDist (outDistQ (readQ (towerS C L)) (U (initVec _ _ h₀))) (C.bornLaw 0) ≤ 5 * δ} := by
    refine isClosed_le ?_ continuous_const
    unfold statDist outDistQ
    fun_prop
  exact M.evolution_mem_of_isClosed hη hS fun M' hs _ hc hη' =>
    hL r M' hη' (by rw [hc, hs]; exact hm) h₀ hn₀

/-- **Theorem 15.5 in the Hamiltonian model with no regularity in time, with its overhead, the
schedule as part of the model and a mixed initial state of the bath.** As
`QHam.exists_level_polylog_statDist_of_hamModel_mixed`, for every Hamiltonian model of the
level-`L` simulation whose terms are integrable in time (`QHam.HamModelReg`). -/
theorem exists_level_polylog_statDist_of_hamModelReg_mixed (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModelReg (towerS C L) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ {J : Type} (ρ : BathMixture H J),
        statDist (ρ.law fun h => outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h)))
          (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨L, h1, h2⟩ :=
    exists_level_polylog_statDist_of_hamModelReg (H := H) C hC hη0 hm0 hlt hδ hδ1
  exact ⟨L, fun r M hη hm _ ρ => ρ.statDist_law_le (h1 r M hη hm), h2⟩

/-- **Theorem 15.5 in the Hamiltonian model with no regularity in time, as a statistical
distance, with its overhead, the schedule as part of the model and the qubits coupled before
their first location.** As `QHam.exists_level_polylog_statDist_of_hamModel_pre`, for every
Hamiltonian model of the level with its prewaits whose terms are integrable in time
(`QHam.HamModelReg`).

Restricted relative to the book: a qubit is coupled only at the steps of its locations and
before its first one; the bath starts in a pure state; the Hamiltonian of the bath is bounded
at each time. -/
theorem exists_level_polylog_statDist_of_hamModelReg_pre (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ σ : (towerS C L).L → ℕ, IsSched (towerS C L).prog σ →
        ∀ (r : ℕ) (M : HamModelReg (pfill (towerS C L) σ ∅) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some (Sum.inl l)) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (pfill (towerS C L) σ ∅)) (M.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨L, hL, hcard⟩ :=
    exists_level_polylog_statDist_of_hamModel_pre (H := H) C hC hη0 hm0 hlt hδ hδ1
  refine ⟨L, fun σ hσ r M hη hm h₀ hn₀ => ?_, hcard⟩
  have hS : IsClosed {U : CoherentTower.Op
      (Cfg (pfill (towerS C L) σ ∅).L (pfill (towerS C L) σ ∅).Q) H |
      statDist (outDistQ (readQ (pfill (towerS C L) σ ∅)) (U (initVec _ _ h₀)))
        (C.bornLaw 0) ≤ 5 * δ} := by
    refine isClosed_le ?_ continuous_const
    unfold statDist outDistQ
    fun_prop
  exact M.evolution_mem_of_isClosed hη hS fun M' hs _ hc hη' =>
    hL σ hσ r M' hη' (by rw [hc, hs]; exact hm) h₀ hn₀

end Clifford

universe u

/-- **The Hamiltonian model with no regularity in time on the scheduled tower with distillation
factories, with the statistical distance, at every number of rounds and every level.** As
`QHam.exists_statDist_distillW_le_rw`, with the same constants and the same bound, for every
model with feed-forward of the level whose terms are integrable in time
(`QHam.FFHamModelReg`). -/
theorem exists_statDist_distillW_le_reg : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModelReg ((jlevelW (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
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
          ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) *
            (2 + 2 * ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillW_le_rw.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN h₀ hh₀
  refine Mh.evolution_mem_of_isClosed (S := {U | statDist (outDistQ _ (U (vec 0 _ h₀))) _ ≤ _})
    hη (isClosed_le (by unfold statDist outDistQ; fun_prop) continuous_const)
    fun M' hs _ hc hη' => hab A M r n M' hη' (by rw [hc, hs]; exact hm) h2η ha2 hN h₀ hh₀

/-- **The Hamiltonian model with no regularity in time on the scheduled tower with its
prewaits, with the statistical distance, at every number of rounds and every level.** As
`QHam.exists_statDist_distillP_le_rw`, with the same constants and the same bound, for every
model with feed-forward of the level with its prewaits whose terms are integrable in time
(`QHam.FFHamModelReg`). -/
theorem exists_statDist_distillP_le_reg : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModelReg ((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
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
          ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) *
            (2 + 2 * ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillP_le_rw.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN h₀ hh₀
  refine Mh.evolution_mem_of_isClosed (S := {U | statDist (outDistQ _ (U (vec 0 _ h₀))) _ ≤ _})
    hη (isClosed_le (by unfold statDist outDistQ; fun_prop) continuous_const)
    fun M' hs _ hc hη' => hab A M r n M' hη' (by rw [hc, hs]; exact hm) h2η ha2 hN h₀ hh₀

/-- **The Hamiltonian model with no regularity in time on the scheduled tower with distillation
factories, at every number of rounds and every level.** As
`QHam.exists_wrongProbFF_distillW_le`, with the same constants and the same bound on the
probability of an outcome that the circuit never gives, for every model with feed-forward of
the level whose terms are integrable in time (`QHam.FFHamModelReg`). -/
theorem exists_wrongProbFF_distillW_le_reg : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [DecidableEq Out] [Finite Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModelReg ((jlevelW (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) → 2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H,
        wrongProbFF (A.adaptLaw (embed M.ι sigmaT))
            ((jlevelW (compMagic A M (Fac.depth r)) n).toI sigmaT)
            (Mh.evolution
              (vec 0 (isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀)) ≤
          (((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) * ‖h₀‖) ^ 2 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_wrongProbFF_distillW_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN h₀
  refine Mh.evolution_mem_of_isClosed (S := {U | wrongProbFF _ _ (U (vec 0 _ h₀)) ≤ _})
    hη (isClosed_le (by unfold wrongProbFF; fun_prop) continuous_const)
    fun M' hs _ hc hη' => hab A M r n M' hη' (by rw [hc, hs]; exact hm) h2η ha2 hN h₀

/-- **The Hamiltonian model with no regularity in time on the scheduled tower with its
prewaits, at every number of rounds and every level.** As
`QHam.exists_wrongProbFF_distillP_le`, with the same constants and the same bound, for every
model with feed-forward of the level with its prewaits whose terms are integrable in time
(`QHam.FFHamModelReg`). -/
theorem exists_wrongProbFF_distillP_le_reg : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [DecidableEq Out] [Finite Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModelReg ((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l : (jlevelW (compMagic A M (Fac.depth r)) n).B.L,
        locCount Mh.cloc Mh.steps (some (Sum.inl l)) ≤ 2) →
      2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H,
        wrongProbFF (A.adaptLaw (embed M.ι sigmaT))
            ((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT)
            (Mh.evolution
              (vec 0 (isoM (jlevelP (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀)) ≤
          (((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) * ‖h₀‖) ^ 2 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_wrongProbFF_distillP_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN h₀
  refine Mh.evolution_mem_of_isClosed (S := {U | wrongProbFF _ _ (U (vec 0 _ h₀)) ≤ _})
    hη (isClosed_le (by unfold wrongProbFF; fun_prop) continuous_const)
    fun M' hs _ hc hη' => hab A M r n M' hη' (by rw [hc, hs]; exact hm) h2η ha2 hN h₀

end QHam
