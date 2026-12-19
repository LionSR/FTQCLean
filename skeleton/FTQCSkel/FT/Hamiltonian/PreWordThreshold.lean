/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.GateSetThreshold
import FTQCSkel.FT.Hamiltonian.PreWordFactor

/-!
# Theorem 15.5 with the statistical distance, every qubit coupled before its first location

`QHam.thm155WordDistance_rw` and `QHam.thm155GateSetDistance` couple a qubit of the scheduled
tower to the bath only between its first and its last location. This file proves the same
statements on the levels with their prewaits (`QHam.jlevelP`): every qubit of the level but the
register qubits of the raw magic states is coupled to the bath from time `0` to its last
location (`QHam.preCoupled_iff`), as in Definition 15.2 (p. 308), where the coupling acts from
the initialization at time `0` (Lemma 15.6, p. 309). The threshold, the levels and the size
bound are those of the statements without prewaits.

## Remaining restrictions on the coupling

* A qubit is not coupled to the bath after its last location. In Definition 15.2 measurements
  are coherent and their results are kept in noiseless qubits, so a measured qubit is no longer
  a noisy qubit of the computer. A coupling of the measured qubit after its measurement is a
  different model: its operators on the bath depend on the outcome, so the fault runs of two
  fault paths no longer have a Gram form proportional to the ideal law (the weight depends on
  the record), and the outcome distribution of the rest of the computation changes through the
  bath. The same holds for a qubit whose last location is not a measurement.
* A register qubit, which receives a raw magic state, is coupled from its first location, the
  wait of the raw state: a coupling before it would act on the raw state during a number of
  steps that grows with the level.
* A level with no location has no prewait.

## Main definitions

* `QHam.FFSimulatesPre`, `QHam.FFSimulatesPreMixed`: a level with its prewaits simulates a
  distribution within a statistical distance, from a pure or a mixed state of the bath.

## Main statements

* `QHam.thm155WordDistance_pre`, `QHam.thm155WordDistance_pre_mixed`: Theorem 15.5 for words of
  Clifford and `T` gates with the statistical distance.
* `QHam.thm155GateSetDistance_pre`, `QHam.thm155GateSetDistance_pre_mixed`: Theorem 15.5 for
  circuits over a finite gate set.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7
(p. 312); Section 15.1.1.
-/

open Matrix

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

section Simulates

variable {Out : Type} [DecidableEq Out] [Fintype Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
variable (H) in
/-- **A level with its prewaits simulates `ideal` within statistical distance `ε` in the
Hamiltonian model with coupling strength `η`** (Definition 15.2 with one coupling term per
qubit). For every continuous self-adjoint Hamiltonian `HB` of the bath and every continuous
self-adjoint coupling `g q` of each qubit `q` to the bath with `‖g q s‖ ≤ η`, there is a
Hamiltonian model with feed-forward of the level `lv` with its prewaits along the schedule `τ`,
with the bath `HB`, in which the coupling at every time is the sum of the `g q` over the
coupled qubits (`QHam.PreCoupled`, `QHam.preCoupled_iff`), such that from the register state
`φ₀` and every normalized state of the bath the distribution of the outcomes is within
statistical distance `ε` of `ideal`.

Restricted relative to Definition 15.2: a qubit is not coupled after its last location; a
register qubit is not coupled before its first location; a level with no location has no
prewait. -/
def FFSimulatesPre {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
    (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (φ₀ : ((lv.pfillW τ).B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
    (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc (lv.pfillW τ).B.L H (∅ : Finset (lv.pfillW τ).B.Q)) → Continuous HB →
    ∀ (g : (lv.pfillW τ).B.Q → ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
      (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (lv.pfillW τ).B.L H {q}) →
      (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : FFHamModel ((lv.pfillW τ).toI σ) H (Fintype.card (lv.pfillW τ).B.Q - 1),
        M.time = ptime lv.B.prog τ lv.preT ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with PreCoupled lv τ j q, g q (j + s)) ∧
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (outDistQ (fun p => A.C.readout (((lv.pfillW τ).toI σ).dec
            (regRec (lv.pfillW τ).B.prog p.1))) (M.evolution (vec 0 φ₀ h₀))) ideal ≤ ε

open scoped Classical in
variable (H) in
/-- **A level with its prewaits simulates `ideal` within statistical distance `ε` from every
mixed state of the bath**: `QHam.FFSimulatesPre` with the outcome distribution from a mixed
state `ρ` of the bath, the mixture of those from its pure states. The model does not depend on
`ρ`. -/
def FFSimulatesPreMixed {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
    (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (φ₀ : ((lv.pfillW τ).B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
    (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc (lv.pfillW τ).B.L H (∅ : Finset (lv.pfillW τ).B.Q)) → Continuous HB →
    ∀ (g : (lv.pfillW τ).B.Q → ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
      (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (lv.pfillW τ).B.L H {q}) →
      (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : FFHamModel ((lv.pfillW τ).toI σ) H (Fintype.card (lv.pfillW τ).B.Q - 1),
        M.time = ptime lv.B.prog τ lv.preT ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with PreCoupled lv τ j q, g q (j + s)) ∧
        ∀ {J : Type} (ρ : BathMixture H J),
          statDist (ρ.law fun h => outDistQ (fun p => A.C.readout (((lv.pfillW τ).toI σ).dec
            (regRec (lv.pfillW τ).B.prog p.1))) (M.evolution (vec 0 φ₀ h))) ideal ≤ ε

variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {lv : JLevel A R}
  {τ : lv.B.L → ℕ} {σ : Matrix (R → F2) (R → F2) ℂ} {φ₀ : ((lv.pfillW τ).B.Q → F2) → ℂ}
  {ideal ideal' : Out → ℝ} {η ε ε' δ : ℝ}

/-- **The pure form implies the mixed form** for a level with its prewaits. -/
theorem FFSimulatesPre.mixed (h : FFSimulatesPre H lv τ σ φ₀ ideal η ε) :
    FFSimulatesPreMixed H lv τ σ φ₀ ideal η ε := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun ρ => ρ.statDist_law_le h4⟩

/-- **The mixed form is equivalent to the pure form** for a level with its prewaits. -/
theorem ffSimulatesPreMixed_iff :
    FFSimulatesPreMixed H lv τ σ φ₀ ideal η ε ↔ FFSimulatesPre H lv τ σ φ₀ ideal η ε := by
  refine ⟨fun h HB hB hBm hBc g hgs hgm hgc hgη => ?_, FFSimulatesPre.mixed⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun h₀ hh₀ => by simpa [BathMixture.law_pure] using h4 (.pure h₀ hh₀)⟩

/-- **The target of a simulation with prewaits may be replaced by a close distribution.** -/
theorem FFSimulatesPre.triangle (h : FFSimulatesPre H lv τ σ φ₀ ideal η ε)
    (h' : statDist ideal ideal' ≤ ε') (hδ : ε + ε' ≤ δ) :
    FFSimulatesPre H lv τ σ φ₀ ideal' η δ := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun h₀ hh₀ => by
    linarith [h4 h₀ hh₀, statDist_triangle (outDistQ (fun p => A.C.readout
      (((lv.pfillW τ).toI σ).dec (regRec (lv.pfillW τ).B.prog p.1)))
      (M.evolution (vec 0 φ₀ h₀))) ideal ideal']⟩

end Simulates

universe u

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
statistical distance and every qubit coupled before its first location** (Gottesman,
Theorem 15.5, p. 309, in the model of Definition 15.2, p. 308). As
`QHam.thm155WordDistance_rw`, with the same threshold, the same levels and the same size bound,
on the levels with their prewaits: every qubit of the level but the register qubits is coupled
to the bath from time `0` to its last location, a register qubit from its first location to its
last (`QHam.preCoupled_iff`). From every normalized state of the bath, the distribution of the
outcomes is within statistical distance `ε` of the output distribution of the word.

Restrictions with respect to the book's statement:

* a qubit is not coupled to the bath after its last location (see the module docstring);
* a register qubit, which receives a raw magic state, is not coupled before its first location,
  the wait of the raw state; a level with no location has no prewait;
* the size bound counts the locations of the level without its prewaits;
* the other restrictions of `QHam.thm155WordDistance_rw`: exact words with perfect raw magic
  states, `r` and `n` not in closed form, a noiseless controller and noiseless record cells, a
  pure initial state of the bath (removed in `QHam.thm155WordDistance_pre_mixed`), bounded
  continuous Hamiltonians. -/
theorem thm155WordDistance_pre : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesPre H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillP_le_rw.{u}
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
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ :=
    exists_ffHamModelP F isDensity_sigmaT n HB hB hBm hBc g hgs hgm hgc hη0 hgη
  refine ⟨Mh, h1, h2, h5, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  refine (hab (ccirc gl.get) (cmag gl.get) r n Mh h3 (fun l => h4 (Sum.inl l)) (by nlinarith)
    (by linarith) hn3 h₀ hh₀).trans ?_
  set c := N₀ * (a * (2 * η)) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  have hω0 : 0 ≤ b * (4 * η + c) := by positivity
  have hω : 210 * (b * (4 * η + c)) ≤ 1 / 2 := by nlinarith
  have hmal := malCost_le r hω0 (by linarith)
  have hmal0 := malCost_nonneg r hω0
  have hmal' : malCost r (b * (4 * η + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    hmal.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω _)
      (by norm_num))
  have hQ : (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) ≤ 1 + ε :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) :=
    one_le_pow₀ (by linarith)
  have hPQ : (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) - 1
      ≤ 3 * ε := by
    have := mul_le_mul hn1 hQ (by linarith) (by linarith)
    nlinarith
  have hPQ0 : 0 ≤ (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^
      Fintype.card (TIdx gl.get) - 1 := by nlinarith
  nlinarith

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance, a mixed
initial state of the bath and every qubit coupled before its first location** (Gottesman,
Theorem 15.5, p. 309, in the model of Definition 15.2, p. 308): `QHam.thm155WordDistance_pre`
with the outcome distribution from every mixed state of the bath; the model does not depend on
the state.

Restrictions with respect to the book's statement: those of `QHam.thm155WordDistance_pre`
except the pure initial state of the bath. -/
theorem thm155WordDistance_pre_mixed : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesPreMixed H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155WordDistance_pre.{u}
  refine ⟨pT, hpT, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance and every
qubit coupled before its first location** (Gottesman, Theorem 15.5, p. 309, in the model of
Definition 15.2, p. 308, with Section 15.1.1). As `QHam.thm155GateSetDistance`, with the same
threshold, the same compiled word, the same levels and the same size bound, on the levels with
their prewaits: every qubit of the level but the register qubits is coupled to the bath from
time `0` to its last location (`QHam.preCoupled_iff`).

Restrictions with respect to the book's statement: those of `QHam.thm155WordDistance_pre`
except the exact Clifford + `T` words. The circuit is over a finite gate set, as in
Section 15.1.1. -/
theorem thm155GateSetDistance_pre : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesPre H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155WordDistance_pre.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  exact ⟨gl, hlen, r, n, hsz, hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a mixed
initial state of the bath and every qubit coupled before its first location** (Gottesman,
Theorem 15.5, p. 309, in the model of Definition 15.2, p. 308, with Section 15.1.1):
`QHam.thm155GateSetDistance_pre` with the outcome distribution from every mixed state of the
bath; the model does not depend on the state.

Restrictions with respect to the book's statement: those of `QHam.thm155GateSetDistance_pre`
except the pure initial state of the bath. -/
theorem thm155GateSetDistance_pre_mixed : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesPreMixed H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance_pre.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, r, n, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, hlen, r, n, hsz, hS.mixed⟩

end GateSet

end QHam
