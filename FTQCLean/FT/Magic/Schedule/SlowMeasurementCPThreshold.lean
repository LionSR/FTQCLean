/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.RawPreparation
import FTQCLean.FT.Magic.Schedule.DepthSchedule
import FTQCLean.FT.Magic.Schedule.SlowSchedule
import FTQCLean.FT.Magic.Schedule.LateEntryWord

/-!
# Slow measurements in parallel circuits under adversarial quantum operations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.2 (pp. 289-291):
the threshold theorem holds when a measurement outcome is known only `d` time steps after the
measurement, with a threshold that does not depend on `d`. The file
`FTQCLean.FT.Magic.Schedule.SlowMeasurementThreshold` proves this for circuits performed one
location after the other, under local stochastic Pauli faults. Here:

* the circuit is run along **any schedule** (`LateMagic.FeedForwardSchedule`): gates on different
  qubits and the distillation factories in parallel, every waiting step of an alive qubit being a
  noisy location;
* the noise is **adversarial local stochastic with any quantum operations** at the faulty locations
  and an environment that the adversary keeps (`QHam.cpNoisyPrep` with the shared `AdvNoise`), the
  preparations of the raw magic states being locations as well (Section 13.4), or independent
  coherent noise of small amplitude (`QCohU.UNoise`).

The circuit is run at half speed along its schedule, so that a step of the circuit without gates
follows every step with gates. At the level `n` of the scheduled tower a step is `468 ^ n` physical
time steps, filled with error correction; an outcome decoded with a delay `d ≤ 468 ^ n` is still
known before the gates that depend on it. The delay only raises the level, not the threshold.

## Main definitions

* `SlowMeas.IsSlowLevel M n d`: the level `n` is scheduled in parallel time steps without
  uncounted waits, and its controller uses no outcome before `d + 1` steps after its measurement.
* `SlowMeas.slowReg`: the scheduled tower of a circuit and its factories at half speed.

## Main statements

* `SlowMeas.threshold_magic_cp`, `SlowMeas.threshold_magic_unoise`: any circuit with feed-forward
  consuming magic states, along any schedule.
* `SlowMeas.slow_word_threshold_cp`, `SlowMeas.slow_word_threshold_unoise`: Clifford + `T` words.
* `SlowMeas.slow_word_threshold_parallel`: words along their parallel schedule, every gate as early
  as its qubits and the controller allow (`LateMagic.wordDepthSched`).
* `SlowMeas.slow_gateSet_threshold_cp`: circuits over a finite gate set.

## Restrictions

* For the independent coherent noise (`_unoise`), the noise of a preparation of a raw magic state is
  counted with that of the first location on its qubit.
* A classical controller without faults; it is slow, not faulty (Section 15.3.1 treats faults).
* The threshold, the number of rounds and the level are not in closed form.
-/

open Matrix Finset

namespace SlowMeas

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation CompilingMultiQubit
  CompilingBudget SolovayKitaev CompilingEmbedded QHam HilbertMB.MemTower QCohU LateMagic

universe u

/-! ### Levels with slow measurements -/

/-- **A level with measurement outcomes `d` steps late** (Gottesman, Section 15.3.2): two locations
on a common qubit are performed at different steps, a location acts on every alive qubit at every
step (every wait is a noisy location), and the gate at a location is chosen from the outcomes of
the locations performed at least `d + 1` steps earlier. -/
def IsSlowLevel {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
    {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) (n d : ℕ) : Prop :=
  IsSched (jlevelW M n).B.prog (jtimeW M n) ∧ IsFull (jlevelW M n).B.prog (jtimeW M n) ∧
    FLatent (physCirc M n) (d + 1)

section Reg

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm]

/-- **The scheduled tower at half speed**: the composite of a consumer `A` of magic states and its
factories, along the schedule `Ts` run at half speed, with the raw magic states on the leaves. -/
noncomputable abbrev slowReg (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)
    (Ts : FeedForwardSchedule (DistillTower.compW A M F)) :
    SReg (LateMagic.compW A M F (Ts.scale 2 two_pos)) (Rm × F.Lv) :=
  compMagic A M F (Ts.scale 2 two_pos)

/-- The magic register of the tower at half speed consists of the leaves of the factories. -/
theorem isLeafReg_slowReg (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)
    (Ts : FeedForwardSchedule (DistillTower.compW A M F)) :
    IsLeafReg A M F (Λ := (Ts.scale 2 two_pos).listing) (slowReg A M F Ts) := ⟨rfl, rfl⟩

/-- **Every level `n ≥ d` tolerates measurement outcomes `d` steps late.** -/
theorem isSlowLevel_slowReg (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)
    (Ts : FeedForwardSchedule (DistillTower.compW A M F)) {d n : ℕ} (h : d ≤ n) :
    IsSlowLevel (slowReg A M F Ts) n d :=
  ⟨isSched_jtimeW _ n, isFull_jtimeW _ n, fLatent_physCirc_two A M F Ts
    ((h.trans (Nat.lt_two_pow_self).le).trans (Nat.pow_le_pow_left (by norm_num) n))⟩

end Reg

/-! ### Circuits consuming magic states, along any schedule -/

/-- **A threshold for circuits with slow measurements under adversarial quantum operations, along
any schedule** (Gottesman, Section 15.3.2, with Definition 14.1 and Section 13.2). There is a
threshold `pT > 0` with the following property. Take any circuit `A` with feed-forward consuming
magic states, any rate `p < pT` and any `δ > 0`. There is a number `r` of rounds of distillation
such that for every schedule `Ts` of the circuit with its factories and every delay `d`, all high
enough levels `n` of the scheduled tower at half speed
* never use an outcome earlier than `d + 1` time steps after its measurement
  (`SlowMeas.IsSlowLevel`), and
* under every adversarial local stochastic noise with quantum operations, an environment `H` and
  rates at most `p`, on the preparations of the raw magic states too, give the outcome distribution
  of `A` on perfect magic states within `δ`.
The threshold depends on neither the schedule nor the delay. -/
theorem threshold_magic_cp : ∃ pT : ℝ, 0 < pT ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MInj.MagicIn A Rm) {p : ℝ}, 0 ≤ p → p < pT → ∀ {δ : ℝ}, 0 < δ →
      ∃ r : ℕ, ∀ (Ts : FeedForwardSchedule (DistillTower.compW A M (Fac.depth r))) (d : ℕ),
        ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSlowLevel (slowReg A M (Fac.depth r) Ts) n d ∧
          ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
            {I : Type} [Fintype I]
            (ν : AdvNoise (cpNoisyPrep (isLeafReg_slowReg A M (Fac.depth r) Ts) n H) I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (A.adaptLaw (embed M.ι sigmaT)) ≤ δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_cpNoisy_le.{u}
  refine ⟨(1 / (6720 * a * b)) ^ 2 / 2, by positivity, ?_⟩
  intro Out Rm _ _ _ _ A M p hp hpT δ hδ
  have hlt : √(2 * p) < 1 / (6720 * a * b) :=
    (Real.sqrt_lt' (by positivity)).mpr (by linarith)
  obtain ⟨h1, h2, h3⟩ := rates_of_lt ha hb (Real.sqrt_nonneg _) hlt
  obtain ⟨r, hr⟩ := exists_rounds_forall_level (by positivity) (by positivity)
    (Real.sqrt_nonneg _) h2 h3 hδ (Fintype.card Rm)
  refine ⟨r, fun Ts d => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hr (Fintype.card (jlevelW (slowReg A M (Fac.depth r) Ts) 0).B.L)
    (Fintype.card (DistillTower.comp A M (Fac.depth r)).C.L)
  refine ⟨max n₀ d, fun n hn => ⟨isSlowLevel_slowReg A M _ Ts ((le_max_right _ _).trans hn), ?_⟩⟩
  intro H _ _ _ I _ ν hν
  obtain ⟨hN, -, -, he⟩ := hn₀ n ((le_max_left _ _).trans hn)
  obtain ⟨ν', h, hν'⟩ := exists_cpNoisy_of_prep _ n ν hp hν
  exact h ▸ (hab (isLeafReg_slowReg A M (Fac.depth r) Ts) n ν' (by positivity) hν' h1
    (h2.trans (by norm_num)) hN _ rfl).trans he

/-- **A threshold for circuits with slow measurements under independent coherent noise, along any
schedule** (Gottesman, Sections 15.3.2 and 15.8.2): as `SlowMeas.threshold_magic_cp`, for pure
noise of amplitude `q < qT` at every location (`QCohU.UNoise`), for example systematic
over-rotations, from every normalized state of the bath. -/
theorem threshold_magic_unoise : ∃ qT : ℝ, 0 < qT ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MInj.MagicIn A Rm) {q : ℝ}, 0 ≤ q → q < qT → ∀ {δ : ℝ}, 0 < δ →
      ∃ r : ℕ, ∀ (Ts : FeedForwardSchedule (DistillTower.compW A M (Fac.depth r))) (d : ℕ),
        ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSlowLevel (slowReg A M (Fac.depth r) Ts) n d ∧
          ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
            (N : UNoise (SMagic.lvn (slowReg A M (Fac.depth r) Ts) n) H q) (h₀ : H), ‖h₀‖ = 1 →
            statDist (LateMagic.injLaw A M (Fac.depth r) (Ts.scale 2 two_pos) n N.val h₀)
              (A.adaptLaw (embed M.ι sigmaT)) ≤ δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_unoise_le.{u}
  refine ⟨1 / (6720 * a * b), by positivity, ?_⟩
  intro Out Rm _ _ _ _ A M q hq hqT δ hδ
  obtain ⟨h1, h2, h3⟩ := rates_of_lt ha hb hq hqT
  obtain ⟨r, hr⟩ := exists_rounds_forall_level (by positivity) (by positivity) hq h2 h3 hδ
    (Fintype.card Rm)
  refine ⟨r, fun Ts d => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hr (Fintype.card (jlevelW (slowReg A M (Fac.depth r) Ts) 0).B.L)
    (Fintype.card (DistillTower.comp A M (Fac.depth r)).C.L)
  refine ⟨max n₀ d, fun n hn => ⟨isSlowLevel_slowReg A M _ Ts ((le_max_right _ _).trans hn), ?_⟩⟩
  intro H _ _ _ N h₀ hh₀
  obtain ⟨hN, -, -, he⟩ := hn₀ n ((le_max_left _ _).trans hn)
  exact (hab (isLeafReg_slowReg A M (Fac.depth r) Ts) n hq N h1 (h2.trans (by norm_num)) hN h₀ hh₀
    _ rfl).trans he

/-! ### Clifford + `T` words and circuits over a finite gate set -/

/-- **A threshold for Clifford + `T` words with slow measurements under adversarial quantum
operations, along any schedule** (Gottesman, Section 15.3.2, pp. 289-291): the statement of
`SlowMeas.slow_word_threshold` for parallel circuits, noisy waits and noisy preparations of the raw
magic states included, and for adversarial local stochastic noise with quantum operations and an
environment. The threshold depends on neither the word nor the delay nor the schedule. -/
theorem slow_word_threshold_cp : ∃ pT : ℝ, 0 < pT ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {p : ℝ}, 0 ≤ p → p < pT →
      ∀ {δ : ℝ}, 0 < δ → ∃ r : ℕ,
        ∀ (Ts : FeedForwardSchedule (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)))
          (d : ℕ),
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          IsSlowLevel (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n d ∧
          ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
            {I : Type} [Fintype I] (ν : AdvNoise (cpNoisyPrep
              (isLeafReg_slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n H) I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨pT, hpT, h⟩ := threshold_magic_cp.{u}
  refine ⟨pT, hpT, fun {ι} _ _ gl p hp hlt δ hδ => ?_⟩
  have h' := h (ccirc gl.get) (cmag gl.get) hp hlt hδ
  rwa [adaptLaw_cmag] at h'

/-- **A threshold for Clifford + `T` words with slow measurements under independent coherent noise,
along any schedule**: `SlowMeas.threshold_magic_unoise` for words. -/
theorem slow_word_threshold_unoise : ∃ qT : ℝ, 0 < qT ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q : ℝ}, 0 ≤ q → q < qT →
      ∀ {δ : ℝ}, 0 < δ → ∃ r : ℕ,
        ∀ (Ts : FeedForwardSchedule (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)))
          (d : ℕ),
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          IsSlowLevel (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n d ∧
          ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
            (N : UNoise (SMagic.lvn
              (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n) H q) (h₀ : H),
            ‖h₀‖ = 1 → statDist (LateMagic.injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r)
              (Ts.scale 2 two_pos) n N.val h₀) (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨qT, hqT, h⟩ := threshold_magic_unoise.{u}
  refine ⟨qT, hqT, fun {ι} _ _ gl q hq hlt δ hδ => ?_⟩
  have h' := h (ccirc gl.get) (cmag gl.get) hq hlt hδ
  rwa [adaptLaw_cmag] at h'

/-- **A threshold for Clifford + `T` words performed in parallel with slow measurements, under
adversarial quantum operations** (Gottesman, Section 15.3.2): `SlowMeas.slow_word_threshold_cp` for
the parallel schedule of the word (`LateMagic.wordDepthSched`), in which every gate is performed as
early as its qubits and the measurement of its ancilla allow, with the factories of the magic states
in the windows before their use. The schedule does not depend on the number of rounds. -/
theorem slow_word_threshold_parallel : ∃ pT : ℝ, 0 < pT ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {p : ℝ}, 0 ≤ p → p < pT →
      ∀ {δ : ℝ}, 0 < δ → ∀ d : ℕ, ∃ r n : ℕ,
        IsSlowLevel (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r)
          (compSched _ _ _ (wordDepthSched gl.get))) n d ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
          {I : Type} [Fintype I] (ν : AdvNoise (cpNoisyPrep
            (isLeafReg_slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r)
              (compSched _ _ _ (wordDepthSched gl.get))) n H) I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨pT, hpT, h⟩ := slow_word_threshold_cp.{u}
  refine ⟨pT, hpT, fun gl p hp hlt δ hδ d => ?_⟩
  obtain ⟨r, hr⟩ := h gl hp hlt hδ
  obtain ⟨n₀, hn₀⟩ := hr (compSched _ _ _ (wordDepthSched gl.get)) d
  exact ⟨r, n₀, hn₀ n₀ le_rfl⟩

section GateSet

variable {G : Type} {μ : G → Type} [∀ g, Fintype (μ g)] [∀ g, DecidableEq (μ g)]

/-- **A threshold for quantum circuits with slow measurements under adversarial quantum operations,
along any schedule** (Gottesman, Section 15.3.2 with Section 15.1.1). There is a threshold
`pT > 0`, and for every finite gate set `U` a constant `K`, such that every circuit `c` of gates of
the set, every `p < pT` and every `δ > 0` have a Clifford + `T` word of at most
`K n log (2 + 2 n / δ) ^ 4` gates (`n` the number of gates of `c`) and a number `r` of rounds of
distillation, such that for every schedule and every delay `d` all high enough levels at half speed
use no outcome before `d + 1` steps after its measurement and give the outcome distribution of `c`
on `|0…0⟩` within `δ`. -/
theorem slow_gateSet_threshold_cp : ∃ pT : ℝ, 0 < pT ∧
    ∀ [Finite G] [∀ g, Nonempty (μ g)] (U : ∀ g, Matrix.unitaryGroup (μ g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, μ g ↪ ι))
        {p : ℝ}, 0 ≤ p → p < pT → ∀ {δ : ℝ}, 0 < δ → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧ ∃ r : ℕ,
        ∀ (Ts : FeedForwardSchedule (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)))
          (d : ℕ),
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          IsSlowLevel (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n d ∧
          ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
            {I : Type} [Fintype I] (ν : AdvNoise (cpNoisyPrep
              (isLeafReg_slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n H) I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨pT, hpT, h⟩ := slow_word_threshold_cp.{u}
  refine ⟨pT, hpT, fun U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c p hp hlt δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, hr⟩ := h gl hp hlt (half_pos hδ)
  refine ⟨gl, hlen, r, fun Ts d => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hr Ts d
  refine ⟨n₀, fun n hn => ⟨(hn₀ n hn).1, fun H _ _ _ I _ ν hν => ?_⟩⟩
  have h1 := (hn₀ n hn).2 H ν hν
  linarith [statDist_triangle ν.out (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSet

end SlowMeas
