/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegularityUniv
import FTQCLean.FT.Hamiltonian.MixedWordDistance
import FTQCLean.FT.Hamiltonian.LinearWord

/-!
# Theorem 15.5 for words and gate sets with no regularity in time, in every form

`QHam.thm155WordDistance_reg` is Theorem 15.5 (p. 309) for words of Clifford gates and `T` with
the statistical distance, for every Hamiltonian of the bath integrable in time and every
strongly measurable coupling of norm at most `η` (Definition 15.2, p. 308, states no regularity
in time). This file gives the same for the other forms of the theorem on the scheduled tower of
a word: a mixed initial state of the bath, circuits over a finite gate set, the explicit size
bounds, and the probability of the outcomes that the word never gives. In all of them the
Hamiltonian model with feed-forward of the level (schedule, system Hamiltonian, locations of
the coupling terms) is chosen before the bath Hamiltonian and the coupling.

## Main definitions

* `QHam.FFSimulatesRegMixed`, `QHam.FFSimulatesWrongReg`, `QHam.FFSimulatesWrongRegMixed`.

## Main statements

* `QHam.ffSimulatesReg_of_forall_model`, `QHam.ffSimulatesWrongReg_of_forall_model`: a bound
  for all models continuous during each step with the schedule and the coupling locations of a
  model passes to every integrable bath Hamiltonian and coupling on this model.
* `QHam.thm155WordDistance_mixed_reg`, `QHam.thm155GateSetDistance_reg`,
  `QHam.thm155GateSetDistance_mixed_reg`.
* `QHam.thm155WordDistance_overhead_reg`, `QHam.thm155WordDistance_linear_reg`,
  `QHam.thm155GateSetDistance_overhead_reg`, `QHam.thm155GateSetDistance_linear_reg` and their
  mixed forms.
* `QHam.exists_threshold_word_hamiltonian_reg`, `QHam.exists_threshold_word_hamiltonian_mixed_reg`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309); Section 15.1.1.
-/

open Matrix Finset MeasureTheory

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

section Simulates

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` in the Hamiltonian model with coupling strength `η`,
up to impossible outcomes of probability `δ`, with no regularity in time.** As
`QHam.FFSimulatesReg`, with the total probability of the outcomes of `ideal`-probability zero
at most `δ`, from every normalized state of the bath. -/
def FFSimulatesWrongReg {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η δ : ℝ) : Prop :=
  ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc lv.B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
          ∀ h₀ : H, ‖h₀‖ = 1 → wrongProbFF ideal lv (N.evolution (vec 0 φ₀ h₀)) ≤ δ

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` up to impossible outcomes of probability `δ`, from
every mixed state of the bath, with no regularity in time**: `QHam.FFSimulatesWrongReg` with
the probability averaged over a mixed state `ρ` of the bath. The model, the bath Hamiltonian
and the coupling do not depend on `ρ`. -/
def FFSimulatesWrongRegMixed {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η δ : ℝ) : Prop :=
  ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc lv.B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
          ∀ {J : Type} (ρ : BathMixture H J),
            ρ.avg (fun h => wrongProbFF ideal lv (N.evolution (vec 0 φ₀ h))) ≤ δ

omit [DecidableEq Out] in
/-- **The pure form implies the mixed form** for the probability of impossible outcomes, with
no regularity in time. -/
theorem FFSimulatesWrongReg.mixed {A : FCircuit Out} {lv : ILevel A} {σt : lv.B.L → ℕ}
    {φ₀ : (lv.B.Q → F2) → ℂ} {ideal : Out → ℝ} {η δ : ℝ}
    (h : FFSimulatesWrongReg H lv σt φ₀ ideal η δ) :
    FFSimulatesWrongRegMixed H lv σt φ₀ ideal η δ := by
  obtain ⟨M, h1, h⟩ := h
  refine ⟨M, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨N, h2, h3, h4⟩ := h HB hB hBm hBi g hgs hgm hgi hgη
  exact ⟨N, h2, h3, fun ρ => ρ.avg_le (fun _ _ => wrongProbFF_nonneg _ _ _) h4⟩

open scoped Classical in
omit [DecidableEq Out] in
/-- **A bound on the impossible outcomes for all models continuous during each time step passes
to every integrable bath Hamiltonian and coupling.** Let `Mh` be a model with feed-forward of
the level with the schedule `σt` that carries, for every integrable bath Hamiltonian and every
measurable coupling of the qubits of norm at most `η`, coupling terms of norm at most `η` with
the sum of the couplings of the alive qubits. If every model with the number of steps and the
locations of the coupling terms of `Mh` and coupling terms of norm at most `η` gives impossible
outcomes with probability at most `δ`, the level simulates `ideal` up to `δ` with no regularity
in time. -/
theorem ffSimulatesWrongReg_of_forall_model {A : FCircuit Out} {lv : ILevel A}
    {σt : lv.B.L → ℕ} {φ₀ : (lv.B.Q → F2) → ℂ} {ideal : Out → ℝ} {η δ : ℝ}
    (Mh : FFHamModel lv H (Fintype.card lv.B.Q - 1)) (h1 : Mh.time = σt)
    (hN : ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) →
      IntegrableOn HB (Set.Icc 0 (Mh.steps : ℝ)) →
      ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc lv.B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (Mh.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : Mh.Noise, N.HB = HB ∧
          (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖N.hSB a s‖ ≤ η) ∧
          ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive lv.B.prog σt j q, g q (j + s))
    (hall : ∀ M' : FFHamModel lv H (Fintype.card lv.B.Q - 1), M'.steps = Mh.steps →
      M'.cloc = Mh.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
      ∀ h₀ : H, ‖h₀‖ = 1 → wrongProbFF ideal lv (M'.evolution (vec 0 φ₀ h₀)) ≤ δ) :
    FFSimulatesWrongReg H lv σt φ₀ ideal η δ := by
  refine ⟨Mh, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨N, hNB, hNη, hNsum⟩ := hN HB hB hBm hBi g hgs hgm hgi hgη
  refine ⟨N, hNB, hNsum, fun h₀ hh₀ => ?_⟩
  exact N.evolution_mem_of_isClosed (S := {U | wrongProbFF ideal lv (U (vec 0 φ₀ h₀)) ≤ δ}) hNη
    (isClosed_le (by unfold wrongProbFF; fun_prop) continuous_const)
    fun M' hst _ _ hcl hη' => hall M' hst hcl hη' h₀ hh₀

variable [Fintype Out]

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` within statistical distance `ε` from every mixed
state of the bath, with no regularity in time**: `QHam.FFSimulatesReg` with the outcome
distribution from a mixed state `ρ` of the bath, the mixture of those from its pure states.
The model, the bath Hamiltonian and the coupling do not depend on `ρ`. -/
def FFSimulatesRegMixed {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc lv.B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
          ∀ {J : Type} (ρ : BathMixture H J),
            statDist (ρ.law fun h => outDistQ
              (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
              (N.evolution (vec 0 φ₀ h))) ideal ≤ ε

variable {A : FCircuit Out} {lv : ILevel A} {σt : lv.B.L → ℕ} {φ₀ : (lv.B.Q → F2) → ℂ}
  {ideal ideal' : Out → ℝ} {η ε ε' δ : ℝ}

/-- **The pure form implies the mixed form** for the statistical distance, with no regularity
in time. -/
theorem FFSimulatesReg.mixed (h : FFSimulatesReg H lv σt φ₀ ideal η ε) :
    FFSimulatesRegMixed H lv σt φ₀ ideal η ε := by
  obtain ⟨M, h1, h⟩ := h
  refine ⟨M, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨N, h2, h3, h4⟩ := h HB hB hBm hBi g hgs hgm hgi hgη
  exact ⟨N, h2, h3, fun ρ => ρ.statDist_law_le h4⟩

/-- **The target of a simulation with no regularity in time may be replaced by a close
distribution**, with the same model and the same noise. -/
theorem FFSimulatesReg.triangle (h : FFSimulatesReg H lv σt φ₀ ideal η ε)
    (h' : statDist ideal ideal' ≤ ε') (hδ : ε + ε' ≤ δ) :
    FFSimulatesReg H lv σt φ₀ ideal' η δ := by
  obtain ⟨M, h1, h⟩ := h
  refine ⟨M, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨N, h2, h3, h4⟩ := h HB hB hBm hBi g hgs hgm hgi hgη
  exact ⟨N, h2, h3, fun h₀ hh₀ => by
    linarith [h4 h₀ hh₀, statDist_triangle (outDistQ (fun p => A.C.readout
      (lv.dec (regRec lv.B.prog p.1))) (N.evolution (vec 0 φ₀ h₀))) ideal ideal']⟩

open scoped Classical in
/-- **A bound on the statistical distance for all models continuous during each time step
passes to every integrable bath Hamiltonian and coupling.** As
`QHam.ffSimulatesWrongReg_of_forall_model`, with the statistical distance between the
distribution of the outcomes and `ideal`. -/
theorem ffSimulatesReg_of_forall_model
    (Mh : FFHamModel lv H (Fintype.card lv.B.Q - 1)) (h1 : Mh.time = σt)
    (hN : ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) →
      IntegrableOn HB (Set.Icc 0 (Mh.steps : ℝ)) →
      ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc lv.B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (Mh.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : Mh.Noise, N.HB = HB ∧
          (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖N.hSB a s‖ ≤ η) ∧
          ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive lv.B.prog σt j q, g q (j + s))
    (hall : ∀ M' : FFHamModel lv H (Fintype.card lv.B.Q - 1), M'.steps = Mh.steps →
      M'.cloc = Mh.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
          (M'.evolution (vec 0 φ₀ h₀))) ideal ≤ ε) :
    FFSimulatesReg H lv σt φ₀ ideal η ε := by
  refine ⟨Mh, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨N, hNB, hNη, hNsum⟩ := hN HB hB hBm hBi g hgs hgm hgi hgη
  refine ⟨N, hNB, hNsum, fun h₀ hh₀ => ?_⟩
  exact N.evolution_mem_of_isClosed (S := {U | statDist (outDistQ
      (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1))) (U (vec 0 φ₀ h₀))) ideal ≤ ε}) hNη
    (isClosed_le (by unfold statDist outDistQ; fun_prop) continuous_const)
    fun M' hst _ _ hcl hη' => hall M' hst hcl hη' h₀ hh₀

end Simulates

universe u

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance, a mixed
initial state of the bath and no regularity in time of the bath and of the coupling**
(Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2, p. 308). As
`QHam.thm155WordDistance_reg`, with the outcome distribution from every mixed state of the
bath.

Restrictions with respect to the book's statement: those of `QHam.thm155WordDistance_reg`
except the pure initial state of the bath. -/
theorem thm155WordDistance_mixed_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesRegMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155WordDistance_reg.{u}
  refine ⟨pT, hpT, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance and no
regularity in time of the bath and of the coupling** (Gottesman, Theorem 15.5, p. 309, in the
model of Definition 15.2, p. 308, with Section 15.1.1). As `QHam.thm155GateSetDistance`, for
every Hamiltonian of the bath integrable over the computation and every strongly measurable
coupling of each qubit of norm at most `η`; the model of the level is chosen before them.

Restrictions with respect to the book's statement: those of `QHam.thm155GateSetDistance` other
than the continuity in time; the Hamiltonian of the bath is bounded at each time. -/
theorem thm155GateSetDistance_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155WordDistance_reg.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  exact ⟨gl, hlen, r, n, hsz, hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a mixed
initial state of the bath and no regularity in time of the bath and of the coupling**:
`QHam.thm155GateSetDistance_reg` with the outcome distribution from every mixed state of the
bath. -/
theorem thm155GateSetDistance_mixed_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesRegMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance_reg.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, r, n, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, hlen, r, n, hsz, hS.mixed⟩

end GateSet

/-- **The excess factor of the bounds on the distilled tower is at most `3 ε`.** Let `b > 0`
and `η, c ≥ 0` with `3360 b (4 η) ≤ 1` and `840 b c ≤ 1`, and let `9 ε ≤ 1`. If
`(1 + c) ^ N ≤ 1 + ε` and `(1 + (1 / 2) ^ 2 ^ r / 210) ^ k ≤ 1 + ε`, then the factor
`P = (1 + c) ^ N (1 + malCost r (b (4 η + c))) ^ k` satisfies `0 ≤ P - 1 ≤ 3 ε`. -/
theorem pow_mul_malCost_sub_one_le {b η c ε : ℝ} {r N k : ℕ} (hb : 0 < b) (hη : 0 ≤ η)
    (hηb : 3360 * (b * (4 * η)) ≤ 1) (hc : 0 ≤ c) (hbc : b * c ≤ 1 / 840) (hε : 9 * ε ≤ 1)
    (hN : (1 + c) ^ N ≤ 1 + ε) (hk : (1 + (1 / 2 : ℝ) ^ 2 ^ r / 210) ^ k ≤ 1 + ε) :
    0 ≤ (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^ k - 1 ∧
      (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^ k - 1 ≤ 3 * ε := by
  have hω0 : 0 ≤ b * (4 * η + c) := by positivity
  have hω : 210 * (b * (4 * η + c)) ≤ 1 / 2 := by nlinarith
  have hmal0 := malCost_nonneg r hω0
  have hmal : malCost r (b * (4 * η + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    (malCost_le r hω0 (by linarith)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hω _) (by norm_num))
  have hQ : (1 + malCost r (b * (4 * η + c))) ^ k ≤ 1 + ε :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hk
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (4 * η + c))) ^ k := one_le_pow₀ (by linarith)
  refine ⟨by nlinarith, ?_⟩
  have := mul_le_mul hN hQ (by linarith) (by linarith)
  nlinarith

/-- **Every level of the scheduled tower of a word simulates the word within statistical
distance `ε ≥ 1`** in the Hamiltonian model with no regularity in time: the model with its
noise exists at every coupling strength, the evolution preserves the norm, and two probability
distributions are within distance `1`. -/
theorem ffSimulatesReg_wlev_of_one_le (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type} [Fintype ι] [DecidableEq ι]
    (gl : List (RGate ι)) (r n : ℕ) {η ε : ℝ} (hη : 0 ≤ η) (hε : 1 ≤ ε) :
    FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n) (isoM (wlev gl r n).ι *ᵥ tT)
      (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε := by
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  obtain ⟨Mh, h1, -, hN⟩ := exists_ffHamModelW_noise (H := H) F isDensity_sigmaT n
  refine ⟨Mh, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨Nz, hNB, -, hNsum⟩ := hN HB hB hBm hBi g hgs hgm hgi hη hgη
  refine ⟨Nz, hNB, hNsum, fun h₀ hh₀ => ?_⟩
  have hE : ‖Nz.evolution (vec 0 (isoM (jlevelW F n).ι *ᵥ tT) h₀)‖ = 1 := by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary
      (Nz.evolution_mem_unitary ((jgood_levelW F n).igood isDensity_sigmaT)),
      norm_vec_isoM_tT F n hh₀]
  exact (statDist_le_one (isProbDist_outDistQ _ hE) (FProg.isProbDist_wordLaw gl)).trans hε

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance, an
explicit size and no regularity in time of the bath and of the coupling** (Gottesman,
Theorem 15.5, p. 309, in the model of Definition 15.2). As `QHam.thm155WordDistance_overhead`,
with the same threshold, the same constant and the same levels, for every Hamiltonian of the
bath integrable over the computation and every strongly measurable coupling of each qubit of
norm at most `η`; the model of the level is chosen before them.

Restrictions with respect to the book's statement: those of
`QHam.thm155WordDistance_overhead` other than the continuity in time (the size is quadratic in
`T`); the Hamiltonian of the bath is bounded at each time. -/
theorem thm155WordDistance_overhead_reg : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) ε ∧
        FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillW_le_rw.{u}
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_le hb
  refine ⟨1 / (13440 * a * b), by positivity, K, hK,
    fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (Fintype.card ι) hδ
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  have hBL : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      locB r gl.length (Fintype.card ι) := by
    have := card_compW_ccirc_le gl.get r
    omega
  refine ⟨r, n, le_trans ?_ hsz, ?_⟩
  · exact_mod_cast (card_jlevelW_le F n).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBL 2)))
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact ffSimulatesReg_wlev_of_one_le H gl r n hη0 hδ1.le
  obtain ⟨hr, hlev⟩ := hacc hδ1
  have hηa : 2 * (a * (2 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hηb : 3360 * (b * (4 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hb0 : 0 < b := by linarith
  have hN₀ : (Fintype.card (jlevelW F 0).B.L : ℝ) ≤
      3 * (locB r gl.length (Fintype.card ι) : ℝ) ^ 2 := by
    have h := card_jlevelW_le F 0
    rw [pow_zero, one_mul] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hBL 2))
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hN : N ≤ locB r gl.length (Fintype.card ι) := by
    have := QCohU.card_comp_ccirc_le gl r
    unfold locB
    exact_mod_cast this
  obtain ⟨hn1, hn2, hn3⟩ := hlev N₀ (a * (2 * η)) N (by positivity) (by linarith)
    (by positivity) hN₀ hN
  have hr' := hr _ (card_TIdx_le gl.get)
  set ε : ℝ := δ / 9 with hε
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith
  obtain ⟨Mh, h1, h4, hNz⟩ := exists_ffHamModelW_noise (H := H) F isDensity_sigmaT n
  refine ffSimulatesReg_of_forall_model Mh h1
    (fun HB hB hBm hBi g hgs hgm hgi hgη => hNz HB hB hBm hBi g hgs hgm hgi hη0 hgη)
    fun M' hst hcl hη' h₀ hh₀ => ?_
  rw [← adaptLaw_ccirc_word]
  refine (hab (ccirc gl.get) (cmag gl.get) r n M' hη' (fun l => by rw [hcl, hst]; exact h4 l)
    (by nlinarith) (by linarith) hn3 h₀ hh₀).trans ?_
  set c := N₀ * (a * (2 * η)) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  obtain ⟨hPQ0, hPQ⟩ := pow_mul_malCost_sub_one_le hb0 hη0 hηb hc0 hbc hε1 hn1 hr'
  nlinarith

/-- **Theorem 15.5 for words, with the statistical distance, a mixed initial state of the bath,
an explicit size and no regularity in time**: `QHam.thm155WordDistance_overhead_reg` with the
outcome distribution from every mixed state of the bath. -/
theorem thm155WordDistance_mixed_overhead_reg : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) ε ∧
        FFSimulatesRegMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, K, hK, h⟩ := thm155WordDistance_overhead_reg.{u}
  refine ⟨pT, hpT, K, hK, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

/-- **Theorem 15.5 for words, with the statistical distance, a size linear in the size of the
circuit and no regularity in time of the bath and of the coupling**: as
`QHam.thm155WordDistance_linear`, for every integrable Hamiltonian of the bath and every
measurable coupling of norm at most `η`. The restrictions are those of
`QHam.thm155WordDistance_linear` other than the continuity in time. -/
theorem thm155WordDistance_linear_reg : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) ε ∧
        FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, K, hK, h⟩ := thm155WordDistance_overhead_reg.{u}
  refine ⟨pT, hpT, 12 * K, by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1.trans (quadBound_le_polyBound hK 29 (le_wordSize gl) (sq_le_wordSize gl) hε),
    h2⟩

/-- **Theorem 15.5 for words, with the statistical distance, a mixed initial state of the bath,
a size linear in the size of the circuit and no regularity in time**:
`QHam.thm155WordDistance_linear_reg` with the outcome distribution from every mixed state of
the bath. -/
theorem thm155WordDistance_mixed_linear_reg : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) ε ∧
        FFSimulatesRegMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, K, hK, h⟩ := thm155WordDistance_linear_reg.{u}
  refine ⟨pT, hpT, K, hK, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, an
explicit size and no regularity in time of the bath and of the coupling**: as
`QHam.thm155GateSetDistance_overhead`, for every integrable Hamiltonian of the bath and every
measurable coupling of norm at most `η`. The restrictions are those of
`QHam.thm155GateSetDistance_overhead` other than the continuity in time. -/
theorem thm155GateSetDistance_overhead_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 37 (c.length + 2 * Fintype.card ι) ε ∧
        FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, K₁, hK₁, h⟩ := thm155WordDistance_overhead_reg.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  obtain ⟨K, hK, hcomp⟩ := quadBound_comp hK₁ hK₂
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  exact ⟨gl, r, n, hsz.trans (hcomp c.length gl.length (Fintype.card ι) hε hlen),
    hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a mixed
initial state of the bath, an explicit size and no regularity in time**:
`QHam.thm155GateSetDistance_overhead_reg` with the outcome distribution from every mixed state
of the bath. -/
theorem thm155GateSetDistance_mixed_overhead_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 37 (c.length + 2 * Fintype.card ι) ε ∧
        FFSimulatesRegMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance_overhead_reg.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, r, n, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, r, n, hsz, hS.mixed⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a size
linear in the size of the compiled circuit and no regularity in time of the bath and of the
coupling**: as `QHam.thm155GateSetDistance_linear`, for every integrable Hamiltonian of the
bath and every measurable coupling of norm at most `η`. The restrictions are those of
`QHam.thm155GateSetDistance_linear` other than the continuity in time. -/
theorem thm155GateSetDistance_linear_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) (ε / 2) ∧
        FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, K₁, hK₁, h⟩ := thm155WordDistance_linear_reg.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  refine ⟨K₁ + K₂, by positivity, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  have hmono : ∀ (a T : ℕ) {K K' : ℝ}, K ≤ K' →
      FProg.polyBound K a T (ε / 2) ≤ FProg.polyBound K' a T (ε / 2) := fun a T K K' hKK => by
    have hT : (1 : ℝ) ≤ 2 + T / (ε / 2) := by
      have : (0 : ℝ) ≤ T / (ε / 2) := by positivity
      linarith
    unfold FProg.polyBound
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK (Nat.cast_nonneg T))
      (pow_nonneg (Real.log_nonneg hT) a)
  exact ⟨gl, r, n, hlen.trans (hmono 4 _ (by linarith)), hsz.trans (hmono 29 _ (by linarith)),
    hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a mixed
initial state of the bath, a size linear in the size of the compiled circuit and no regularity
in time**: `QHam.thm155GateSetDistance_linear_reg` with the outcome distribution from every
mixed state of the bath. -/
theorem thm155GateSetDistance_mixed_linear_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) (ε / 2) ∧
        FFSimulatesRegMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance_linear_reg.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, r, n, hlen, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, r, n, hlen, hsz, hS.mixed⟩

end GateSet

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
simulation, its schedule and the model constructed, and no regularity in time of the bath and
of the coupling** (Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2). As
`QHam.exists_threshold_word_hamiltonian`, with the same threshold and the same levels: for
every Hamiltonian of the bath integrable over the computation and every strongly measurable
coupling of each qubit of norm at most `η`, an outcome that the word never gives has
probability at most `δ`. The model of the level is chosen before the bath Hamiltonian and the
coupling.

Restrictions with respect to the book's statement: those of
`QHam.exists_threshold_word_hamiltonian` other than the continuity in time; the Hamiltonian of
the bath is bounded at each time. -/
theorem exists_threshold_word_hamiltonian_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesWrongReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_wrongProbFF_distillW_le.{u}
  refine ⟨1 / (13440 * a * b), by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  have hηa : 2 * (a * (2 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hηb : 3360 * (b * (4 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hb0 : 0 < b := by linarith
  set ε : ℝ := min 1 δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith [min_le_left 1 δ]
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith [min_le_right 1 δ]
  obtain ⟨r, hr⟩ := exists_one_add_pow_two_pow_le (x := 1 / 2) (a := 210) (by norm_num)
    (by norm_num) (Fintype.card (TIdx gl.get)) hε0
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hx0 : 0 ≤ a * (2 * η) := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => N₀ * (a * (2 * η)) ^ 2 ^ n) Filter.atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (a * (2 * η)) ^ 2 ^ n) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 (by linarith)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    simpa using h1.const_mul N₀
  have hpow : Filter.Tendsto (fun n : ℕ => (1 + N₀ * (a * (2 * η)) ^ 2 ^ n) ^ N)
      Filter.atTop (nhds 1) := by
    simpa using (hlim.const_add 1).pow N
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := (((hpow.eventually (ge_mem_nhds (by linarith : 1 < 1 + ε))).and
    (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (840 * b))))).and
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  refine ⟨r, n, ?_, ?_⟩
  · refine (card_jlevelW_le F n).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
        locB r gl.length (Fintype.card ι) := by
      have := card_compW_ccirc_le gl.get r
      omega
    exact Nat.pow_le_pow_left h 2
  obtain ⟨Mh, h1, h4, hNz⟩ := exists_ffHamModelW_noise (H := H) F isDensity_sigmaT n
  refine ffSimulatesWrongReg_of_forall_model Mh h1
    (fun HB hB hBm hBi g hgs hgm hgi hgη => hNz HB hB hBm hBi g hgs hgm hgi hη0 hgη)
    fun M' hst hcl hη' h₀ hh₀ => ?_
  rw [← adaptLaw_ccirc_word]
  refine (hab (ccirc gl.get) (cmag gl.get) r n M' hη' (fun l => by rw [hcl, hst]; exact h4 l)
    (by nlinarith) (by linarith) hn3 h₀).trans ?_
  set c := N₀ * (a * (2 * η)) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  obtain ⟨hPQ0, hPQ⟩ := pow_mul_malCost_sub_one_le hb0 hη0 hηb hc0 hbc hε1 hn1 hr
  rw [hh₀, mul_one]
  nlinarith

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with a mixed
initial state of the bath and no regularity in time**:
`QHam.exists_threshold_word_hamiltonian_reg` with the probability of an outcome that the word
never gives averaged over every mixed state of the bath. -/
theorem exists_threshold_word_hamiltonian_mixed_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesWrongRegMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η δ := by
  obtain ⟨pT, hpT, h⟩ := exists_threshold_word_hamiltonian_reg.{u}
  refine ⟨pT, hpT, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hδ
  exact ⟨r, n, h1, h2.mixed⟩

end QHam
