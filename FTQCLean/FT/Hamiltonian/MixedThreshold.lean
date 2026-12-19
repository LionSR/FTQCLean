/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivThreshold
import FTQCLean.FT.Hamiltonian.MixedBath

/-!
# Theorem 15.5 in the Hamiltonian model with a mixed initial state of the bath

Definition 15.2 (p. 308) allows any initial state of the bath. The forms of Theorem 15.5 on
main take a unit vector `h₀` of the bath; their Hamiltonian model is chosen before `h₀` and works
for every `h₀`. With the bath in a mixed state `ρ = ∑ i, w i |h i⟩⟨h i|` (`QHam.BathMixture`)
the outcome distribution is the mixture of those from the `h i`, so the bounds carry over by
convexity: the statistical distance to the ideal distribution, and the probability of an
outcome the ideal circuit never gives, are at most the bounds for the pure states.

No purification is needed. A purification of `ρ` would enlarge the bath by a reference system on
which the Hamiltonian acts trivially; the norms of the coupling terms, and with them the rates of
Lemma 15.6, would be unchanged. But the theorems already quantify over every unit vector of the
bath with the model fixed, which is the stronger form the convexity argument uses.

## Main definitions

* `QHam.HamSimulatesMixed`, `QHam.FFSimulatesWrongMixed`, `QHam.FFSimulatesMixed`: the forms of
  `QHam.HamSimulates`, `QHam.FFSimulatesWrong`, `QHam.FFSimulates` with a mixed state of the bath;
  each is equivalent to its pure form (`QHam.hamSimulatesMixed_iff` and its analogues).

## Main statements

* `QHam.exists_level_statDist_clifford_hamiltonian_mixed`,
  `QHam.exists_level_polylog_statDist_towerW_mixed`: Theorem 15.5 for Clifford circuits with the
  schedule constructed.
* `QHam.exists_level_polylog_statDist_of_hamModel_mixed`: the same with the schedule as part of
  the model, on the tower of main.
* `QHam.exists_threshold_word_hamiltonian_mixed`: Theorem 15.5 for Clifford + `T` words, with the
  probability of an impossible outcome as the measure of the error.

Each keeps the restrictions of its pure form, except the pure initial state of the bath.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

section Simulates

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

omit [DecidableEq Out] [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The probability of an impossible outcome is nonnegative. -/
theorem wrongProbFF_nonneg {A : FCircuit Out} (ideal : Out → ℝ) (lv : ILevel A)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) : 0 ≤ wrongProbFF ideal lv Ψ :=
  sum_nonneg fun _ _ => by positivity

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` up to impossible outcomes of probability `δ`, from
every mixed state of the bath**: `QHam.FFSimulatesWrong` with the probability of an outcome of
`ideal`-probability zero averaged over a mixed state `ρ` of the bath (Definition 15.2, any
initial state of the bath). The model does not depend on `ρ`. -/
def FFSimulatesWrongMixed {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η δ : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) → Continuous HB →
    ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ q s, IsSelfAdjoint (g q s)) →
      (∀ q s, g q s ∈ qloc lv.B.L H {q}) → (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
        ∀ {J : Type} (ρ : BathMixture H J),
          ρ.avg (fun h => wrongProbFF ideal lv (M.evolution (vec 0 φ₀ h))) ≤ δ

omit [DecidableEq Out] in
/-- **The pure form implies the mixed form** for the probability of impossible outcomes. -/
theorem FFSimulatesWrong.mixed {A : FCircuit Out} {lv : ILevel A} {σt : lv.B.L → ℕ}
    {φ₀ : (lv.B.Q → F2) → ℂ} {ideal : Out → ℝ} {η δ : ℝ}
    (h : FFSimulatesWrong H lv σt φ₀ ideal η δ) : FFSimulatesWrongMixed H lv σt φ₀ ideal η δ := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun ρ => ρ.avg_le (fun _ _ => wrongProbFF_nonneg _ _ _) h4⟩

omit [DecidableEq Out] in
/-- **The mixed form is equivalent to the pure form** for the probability of impossible
outcomes: a unit vector of the bath is a mixed state (`QHam.BathMixture.pure`). -/
theorem ffSimulatesWrongMixed_iff {A : FCircuit Out} {lv : ILevel A} {σt : lv.B.L → ℕ}
    {φ₀ : (lv.B.Q → F2) → ℂ} {ideal : Out → ℝ} {η δ : ℝ} :
    FFSimulatesWrongMixed H lv σt φ₀ ideal η δ ↔ FFSimulatesWrong H lv σt φ₀ ideal η δ := by
  refine ⟨fun h HB hB hBm hBc g hgs hgm hgc hgη => ?_, FFSimulatesWrong.mixed⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun h₀ hh₀ => by simpa [BathMixture.avg_pure] using h4 (.pure h₀ hh₀)⟩

variable [Fintype Out]

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` within statistical distance `ε` from every mixed state
of the bath**: `QHam.FFSimulates` with the outcome distribution from a mixed state `ρ` of the
bath, the mixture of those from its pure states. The model does not depend on `ρ`. -/
def FFSimulatesMixed {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) → Continuous HB →
    ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ q s, IsSelfAdjoint (g q s)) →
      (∀ q s, g q s ∈ qloc lv.B.L H {q}) → (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
        ∀ {J : Type} (ρ : BathMixture H J),
          statDist (ρ.law fun h => outDistQ (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
            (M.evolution (vec 0 φ₀ h))) ideal ≤ ε

/-- **The pure form implies the mixed form** for the statistical distance with feed-forward. -/
theorem FFSimulates.mixed {A : FCircuit Out} {lv : ILevel A} {σt : lv.B.L → ℕ}
    {φ₀ : (lv.B.Q → F2) → ℂ} {ideal : Out → ℝ} {η ε : ℝ}
    (h : FFSimulates H lv σt φ₀ ideal η ε) : FFSimulatesMixed H lv σt φ₀ ideal η ε := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun ρ => ρ.statDist_law_le h4⟩

/-- **The mixed form is equivalent to the pure form** for the statistical distance with
feed-forward. -/
theorem ffSimulatesMixed_iff {A : FCircuit Out} {lv : ILevel A} {σt : lv.B.L → ℕ}
    {φ₀ : (lv.B.Q → F2) → ℂ} {ideal : Out → ℝ} {η ε : ℝ} :
    FFSimulatesMixed H lv σt φ₀ ideal η ε ↔ FFSimulates H lv σt φ₀ ideal η ε := by
  refine ⟨fun h HB hB hBm hBc g hgs hgm hgc hgη => ?_, FFSimulates.mixed⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun h₀ hh₀ => by simpa [BathMixture.law_pure] using h4 (.pure h₀ hh₀)⟩

open scoped Classical in
variable (H) in
/-- **The circuit `D` with the schedule `σ` simulates `P` within `ε` from every mixed state of
the bath**: `QHam.HamSimulates` with the outcome distribution from a mixed state `ρ` of the
bath, the mixture of those from its pure states. The model does not depend on `ρ`. -/
def HamSimulatesMixed (D : STower.Circuit Out) (σ : D.L → ℕ) (P : Out → ℝ) (η ε : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) → Continuous HB →
    ∀ (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H), (∀ q s, IsSelfAdjoint (g q s)) →
      (∀ q s, g q s ∈ qloc D.L H {q}) → (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : HamModel D H (Fintype.card D.Q - 1), M.time = σ ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with Busy D.prog σ j q, g q (j + s)) ∧
        ∀ {J : Type} (ρ : BathMixture H J),
          statDist (ρ.law fun h => outDistQ (readQ D) (M.evolution (initVec _ _ h))) P ≤ ε

/-- **The pure form implies the mixed form** for a scheduled circuit. -/
theorem HamSimulates.mixed {D : STower.Circuit Out} {σ : D.L → ℕ} {P : Out → ℝ} {η ε : ℝ}
    (h : HamSimulates H D σ P η ε) : HamSimulatesMixed H D σ P η ε := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun ρ => ρ.statDist_law_le h4⟩

/-- **The mixed form is equivalent to the pure form** for a scheduled circuit. -/
theorem hamSimulatesMixed_iff {D : STower.Circuit Out} {σ : D.L → ℕ} {P : Out → ℝ} {η ε : ℝ} :
    HamSimulatesMixed H D σ P η ε ↔ HamSimulates H D σ P η ε := by
  refine ⟨fun h HB hB hBm hBc g hgs hgm hgc hgη => ?_, HamSimulates.mixed⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun h₀ hh₀ => by simpa [BathMixture.law_pure] using h4 (.pure h₀ hh₀)⟩

end Simulates

section Clifford

variable {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2, for every Clifford circuit, with
the schedule constructed and a mixed initial state of the bath.** As
`QHam.exists_level_statDist_clifford_hamiltonian`: below the threshold `2 η < 1 / c`,
`c = QHam.cohW`, for every Clifford circuit `C` whose locations act on prepared qubits and every
`ε > 0`, from some level on, the simulation `QHam.towerH C L` has, for every bath, every
Hamiltonian of the bath, every coupling of each qubit to the bath of norm at most `η` and every
mixed initial state of the bath, an outcome distribution within statistical distance `ε` of the
ideal one.

Restricted relative to the book: Clifford circuits; the coupling of a qubit acts from its first
to its last location. -/
theorem exists_level_statDist_clifford_hamiltonian_mixed (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulatesMixed H (towerH C L) (timeH C L) (C.bornLaw 0) η ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_clifford_hamiltonian (H := H) C hC hη hlt hε
  exact ⟨L₀, fun L hL => (h L hL).mixed⟩

/-- **Theorem 15.5 for Clifford circuits with its overhead, the schedule constructed and a mixed
initial state of the bath.** As `QHam.exists_level_polylog_statDist_towerW`, for every mixed
initial state of the bath: for a scheduled Clifford circuit `C` with its waiting steps as
locations, `T` locations, `0 < 2 η < 1 / c`, `c = QHam.cohW`, and `0 < δ ≤ 1`, the level `L`
simulates the ideal distribution within `5 δ` and has at most
`810000² x ^ (log₂ 810000) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (2 c η)))`.

Restricted relative to the book: Clifford circuits; the coupling of a qubit acts from its first
to its last location. -/
theorem exists_level_polylog_statDist_towerW_mixed (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 < η) (hlt : 2 * η < 1 / cohW) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, HamSimulatesMixed H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η (5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohW * δ)) /
          Real.log (1 / (cohW * (2 * η)))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  obtain ⟨L, h1, h2⟩ :=
    exists_level_polylog_statDist_towerW (H := H) C τ hC hτ hfull hη hlt hδ hδ1
  exact ⟨L, h1.mixed, h2⟩

/-- **Theorem 15.5 in the Hamiltonian model with its overhead, the schedule as part of the model
and a mixed initial state of the bath.** As `QHam.exists_level_polylog_statDist_of_hamModel`:
for a Clifford circuit `C` of `T` locations acting on prepared qubits, `0 < m η < 1 / 10484640`
and `0 < δ ≤ 1`, there is a level `L` such that every Hamiltonian model of the level-`L`
simulation with coupling terms of norm at most `η`, at most `m` at each location, gives from
every mixed state of the bath an outcome distribution within statistical distance `5 δ` of the
ideal one, and the level-`L` circuit has at most `450 x ^ (log₂ 450) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (c m η)))`, `c = 10484640`.

Restricted relative to the book: Clifford circuits; the schedule and the attribution of the
coupling terms to the locations are hypotheses on the model. -/
theorem exists_level_polylog_statDist_of_hamModel_mixed (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModel (towerS C L) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ {J : Type} (ρ : BathMixture H J),
        statDist (ρ.law fun h => outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h)))
          (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨L, h1, h2⟩ :=
    exists_level_polylog_statDist_of_hamModel (H := H) C hC hη0 hm0 hlt hδ hδ1
  exact ⟨L, fun r M hη hm _ ρ => ρ.statDist_law_le (h1 r M hη hm), h2⟩

end Clifford

universe u

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with a mixed
initial state of the bath.** As `QHam.exists_threshold_word_hamiltonian`: there is a threshold
`pT > 0` such that for every bath `H`, every word `gl` of Clifford gates and `T`, `T†` on the
register `|0…0⟩`, every coupling strength `η < pT` and every `δ > 0`, there are a number `r` of
rounds of distillation and a level `n` of the scheduled tower of the word such that, for every
continuous self-adjoint Hamiltonian of the bath and every continuous self-adjoint coupling of
each qubit to the bath of norm at most `η`, there is a Hamiltonian model with feed-forward of
the level with its constructed schedule in which, from every mixed state of the bath, an outcome
that the word never gives has probability at most `δ`.

Restrictions with respect to the book's statement: those of
`QHam.exists_threshold_word_hamiltonian` except the pure initial state of the bath (the
probability of an impossible outcome instead of the statistical distance; exact Clifford + `T`
words with perfect raw magic states; coupling of a qubit from its first to its last location;
noiseless instantaneous controller; bounded continuous Hamiltonians). -/
theorem exists_threshold_word_hamiltonian_mixed : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesWrongMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η δ := by
  obtain ⟨pT, hpT, h⟩ := exists_threshold_word_hamiltonian.{u}
  refine ⟨pT, hpT, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hδ
  exact ⟨r, n, h1, h2.mixed⟩

end QHam
