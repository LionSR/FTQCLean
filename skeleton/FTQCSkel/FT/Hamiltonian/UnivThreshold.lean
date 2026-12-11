/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicThreshold
import FTQCLean.FT.Hamiltonian.WaitThreshold
import FTQCSkel.FT.Hamiltonian.UnivModel
import FTQCSkel.FT.Hamiltonian.UnivRates
import FTQCSkel.FT.Hamiltonian.UnivSupport

/-!
# Theorem 15.5 for Clifford + `T` words on the scheduled tower

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308), for words of
Clifford and `T` gates, with the fault-tolerant simulation, its schedule and the Hamiltonian
model constructed: the simulation is the tower `QHam.jlevelW` of the word with its magic states
distilled in 15-to-1 factories and injected at every level; every qubit is in a location at
every time step between its first and its last location, and is coupled to the bath during all
these steps.

## The computer qubits at a time step

Definition 15.2 couples every qubit of the computer to the bath. Here the qubits of the
computer at a time step are the qubits that are alive (`QHam.Alive`): prepared at this step or
before, and not yet past their last location. This is the reading under which the fault-path
expansion of Lemma 15.6 has a term for every coupling term, and it cannot be weakened for
measured qubits by the present proof: if the bath may act on a qubit after its measurement
without a fault being counted, it can read a logical outcome from the measured block and switch
its later couplings on or off accordingly; the fault paths with no bad rectangle then reproduce
the ideal distribution up to a factor that depends on the outcome, so the good part of the
evolution is no longer proportional to the ideal one.

## Main definitions

* `QHam.FFSimulatesWrong`, `QHam.FFSimulates`: a scheduled level simulates a distribution in
  the Hamiltonian model, with the probability of impossible outcomes, or the statistical
  distance, as the measure of the error.
* `QHam.wlev gl r n`, `QHam.wtim gl r n`: the level `n` of the scheduled tower of the word `gl`
  with `r` rounds of distillation, and its schedule.
* `QHam.Thm155WordDistance`: the statement of Theorem 15.5 for words with the statistical
  distance. It is a statement only.

## Main statements

* `QHam.exists_wrongProbFF_distillW_le`: the bound at every number of rounds and every level.
* `QHam.exists_threshold_word_hamiltonian`: Theorem 15.5 for words, with the probability of an
  impossible outcome as the measure of the error.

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

section Simulates

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` in the Hamiltonian model with coupling strength `η`,
up to impossible outcomes of probability `δ`** (Definition 15.2 with one coupling term per
qubit). For every continuous self-adjoint Hamiltonian `HB` of the bath and every continuous
self-adjoint coupling `g q` of each qubit `q` to the bath with `‖g q s‖ ≤ η`, there is a
Hamiltonian model with feed-forward of the level with the schedule `σt` and the bath `HB`, in
which the coupling at every time is the sum of the `g q` over the qubits alive during the time
step, such that from the register state `φ₀` and every normalized state of the bath the outcomes
of `ideal`-probability zero have total probability at most `δ`. -/
def FFSimulatesWrong {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η δ : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) → Continuous HB →
    ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ q s, IsSelfAdjoint (g q s)) →
      (∀ q s, g q s ∈ qloc lv.B.L H {q}) → (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
        ∀ h₀ : H, ‖h₀‖ = 1 → wrongProbFF ideal lv (M.evolution (vec 0 φ₀ h₀)) ≤ δ

variable [Fintype Out]

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` within statistical distance `ε` in the Hamiltonian
model with coupling strength `η`**: as `QHam.FFSimulatesWrong`, with the statistical distance
between the distribution of the outcomes (the readout of the logical record decoded from the
register) and `ideal` at most `ε`. -/
def FFSimulates {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) → Continuous HB →
    ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ q s, IsSelfAdjoint (g q s)) →
      (∀ q s, g q s ∈ qloc lv.B.L H {q}) → (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (outDistQ (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
            (M.evolution (vec 0 φ₀ h₀))) ideal ≤ ε

end Simulates

universe u

/-- **The Hamiltonian model on the scheduled tower with distillation factories, at every number
of rounds and every level.** There are constants `a, b ≥ 1` such that, for a circuit `A`
consuming magic states, each fed by a factory of `r` rounds, and every Hamiltonian model with
feed-forward on the level `n` of its scheduled tower with coupling terms of norm at most `η`, at
most two at every location, `2 a η ≤ 1` and `N₀ (2 a η) ^ (2 ^ n) ≤ 1`: from perfect raw magic
states and any state `h₀` of the bath, an outcome that `A` never gives on perfect magic states
has probability at most `(((1 + c) ^ N (1 + malCost r ω) ^ K - 1) ‖h₀‖) ^ 2`, with
`c = N₀ (2 a η) ^ (2 ^ n)`, `ω = b (4 η + c)`, `N₀` the number of locations of the level `0`
with its waits, `N` that of the composite and `K` the number of magic qubits of `A`. -/
theorem exists_wrongProbFF_distillW_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [DecidableEq Out] [Finite Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModel ((jlevelW (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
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
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, fun A M r n k Mh η hη hm h2η ha2 hN h₀ => ?_⟩
  set N₀ : ℝ := (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have h2η0 : 0 ≤ 2 * η := by positivity
  have hW : IsLocallyBounded Mh.W
      (rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η)) := by
    refine isLocallyBounded_of_le
      (Mh.isLocallyBounded_W ((jgood_levelW _ n).igood isDensity_sigmaT) hη)
      (fun l => by positivity) fun l => ?_
    have e : rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η) l = 2 * η := by
      unfold rate2; split_ifs <;> rfl
    rw [e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) hη0
  have hP := hab (compMagic A M (Fac.depth r)) n Mh.W h2η0 h2η0 h2η ha2 hN hW
  have hc : 0 ≤ N₀ * (a * (2 * η)) ^ 2 ^ n := by positivity
  have hω : 0 ≤ b * (2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n) := by positivity
  have hB := norm_sum_malSet_le A M r hc hω hP
  have e : 2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n =
      4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n := by ring
  rw [e] at hB
  exact @wrongProbFF_le_of_badW _ _ _ _ _ _ _ _ _ (compMagic A M (Fac.depth r)) n tT
    sum_norm_tT _ Mh _
    (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
    (fun Φ : Finset (compW A M (Fac.depth r)).C.L => inferInstance)
    (fun κ Ω₀ G hΩ hG hpos => (comp_adaptLaw_pos_of_level0 A M _
      (fun S hS hSΩ => hΩ ⟨S, hS, hSΩ⟩) hG κ hpos).ne') h₀ _ hB

section Words

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The level `n` of the scheduled tower of the word `gl` with `r` rounds of distillation**:
the consumer `ccirc gl.get` fed by `r`-round 15-to-1 factories, the raw magic states injected at
every level, every level scheduled and filled with waits. -/
noncomputable abbrev wlev (gl : List (RGate ι)) (r n : ℕ) :
    JLevel (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r))
      (TIdx gl.get × (Fac.depth r).Lv) :=
  jlevelW (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) n

/-- The schedule of the level `n` of the scheduled tower of a word. -/
noncomputable abbrev wtim (gl : List (RGate ι)) (r n : ℕ) : (wlev gl r n).B.L → ℕ :=
  jtimeW (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) n

end Words

/-- **Theorem 15.5 for words of Clifford and `T` gates with the statistical distance** (the
statement; no proof is given here). There is a threshold `pT > 0` such that for every bath,
every word `gl` on the register `|0…0⟩`, every coupling strength `η < pT` and every `ε > 0`,
some level of the scheduled tower of the word, of the size stated, simulates the output
distribution of the word within statistical distance `ε` in the Hamiltonian model. -/
def Thm155WordDistance : Prop :=
  ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
simulation, its schedule and the model constructed** (Gottesman, Theorem 15.5, p. 309, in the
model of Definition 15.2). There is a threshold `pT > 0` such that for every bath `H`, every
word `gl` of Clifford gates and `T`, `T†` on the register `|0…0⟩`, every coupling strength
`η < pT` and every `δ > 0`, there are a number `r` of rounds of distillation and a level `n` of
the scheduled tower of the word such that: for every continuous self-adjoint Hamiltonian of the
bath and every continuous self-adjoint coupling of each qubit to the bath of norm at most `η`,
there is a Hamiltonian model with feed-forward of the level with its constructed schedule, in
which every qubit is coupled to the bath at all times between its first and its last location,
and from every normalized state of the bath an outcome that the word never gives has
probability at most `δ`.

Restrictions with respect to the book's statement:

* the error is the probability of the outcomes impossible for the word, not the statistical
  distance to its output distribution (`QHam.Thm155WordDistance` is the statement with the
  distance): the good fault paths leave faults at the input waits of the raw magic states,
  whose bath parts depend on the logical record through the feed-forward, and the decoded Gram
  form of such paths is not available;
* exact words of Clifford gates and `T`, `T†`, the ancillas of the gates included; the raw
  magic states are perfect `|T⟩` on the input qubits of the factories at the physical level,
  each present from its first location, a wait followed by its encoders, which are coupled to
  the bath: a faulty preparation of the raw states is modelled by these locations only;
* the qubits of the computer at a time step are the alive ones: a qubit is coupled to the bath
  from its first location to its last, not before its preparation and not after its measurement
  (see the module docstring);
* the numbers `r` and `n` are not given in closed form, and the level `0` is scheduled with one
  location per time step, so that the size bound is quadratic in the size of the circuit with
  its factories;
* the controller is noiseless and instantaneous; the bath is any complete inner product space
  with a pure initial state; the Hamiltonian of the bath and the couplings are bounded,
  self-adjoint and continuous in time; the cells of the record are noiseless, as in
  Definition 15.2. -/
theorem exists_threshold_word_hamiltonian : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesWrong H ((wlev gl r n).toI sigmaT) (wtim gl r n)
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
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ :=
    exists_ffHamModelW F isDensity_sigmaT n HB hB hBm hBc g hgs hgm hgc hη0 hgη
  refine ⟨Mh, h1, h2, h5, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  refine (hab (ccirc gl.get) (cmag gl.get) r n Mh h3 h4 (by nlinarith) (by linarith) hn3
    h₀).trans ?_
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
  rw [hh₀, mul_one]
  nlinarith

end QHam
