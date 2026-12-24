/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.InjectOverhead
import FTQCLean.FT.LateMagic.Schedule

/-!
# Theorem 15.5 for words with magic states that enter when they are needed

The Hamiltonian word theorem and the injected coherent word theorem (Gottesman, Theorem 15.5,
p. 309, in the model of Definition 15.2; Section 15.8.2; Theorem 14.7) on the tower
`QHam.jlevelW` of the word circuit with its factories along the schedule
`LateMagic.wsched`: a raw magic state is not in the computer before the step of the gate that
consumes it. The number of locations of the simulation is at most `K V log (2 + V / ε) ^ 29`,
`V = LateMagic.wordT` the number of locations of the word circuit along its schedule, waiting
steps included.

**Scope restriction (register waits):** `V` is at most `(4 k + 2) (m + 2) + 4 k + 2 m` for `k`
gates on `m` qubits (`LateMagic.wordT_le`), of the order of `k m` and not of `k + 2 m`: the
gates are scheduled one after the other and a register qubit that waits is in a location at
every step. For a register of bounded size the size is linear in `k` up to the polylogarithmic
factor. The gate-set forms (`QHam.thm155GateSetDistance_overhead`) are not restated here.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel
  NonMarkovianLimit MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded QHam HilbertMB.MemTower QCohU
open scoped ComplexOrder

universe u

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The level `n` of the scheduled tower of the word `gl` with `r` rounds of distillation**:
the consumer `ccirc gl.get` fed by `r`-round 15-to-1 factories, the raw magic states injected at
every level, every level scheduled and filled with waits. -/
noncomputable abbrev wlev (gl : List (RGate ι)) (r n : ℕ) :
    JLevel (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r))
      (TIdx gl.get × (Fac.depth r).Lv) :=
  jlevelW (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) n

/-- The schedule of the level `n` of the scheduled tower of a word. -/
noncomputable abbrev wtim (gl : List (RGate ι)) (r n : ℕ) : (wlev gl r n).B.L → ℕ :=
  jtimeW (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) n

/-- The invariants of the level `n` of the scheduled tower of a word on perfect raw `|T⟩`
states. -/
theorem igood_wlev (gl : List (RGate ι)) (r n : ℕ) :
    IGood (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r))
      ((wlev gl r n).toI sigmaT) :=
  (SMagic.jgood_levelW _ n).igood isDensity_sigmaT

/-- **The number of rounds and the level for a word along its schedule in closed form**: for
`a, b ≥ 1` there is a constant `K` such that every word `gl` and every `δ > 0` have a number `r` of
rounds of distillation and a level `n` of at most `K V log (2 + V / δ) ^ 29` locations,
`V = LateMagic.wordT`, at which, if `δ ≤ 1`, every rate `x` below the threshold `1 / (6720 a b)`
satisfies the hypotheses of `QHam.exists_sum_not_goodW_le`, and the bound `e` on the bad fault paths
satisfies `e (2 + 2 e) ≤ δ`. -/
theorem exists_rounds_level_word_late {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
      (Fintype.card (wlev gl r n).B.L : ℝ) ≤
        HilbertMB.MemTower.FProg.polyBound K 29 (wordT gl.get) δ ∧
      (δ ≤ 1 → ∀ {x : ℝ}, 0 ≤ x → x < 1 / (6720 * a * b) → x ≤ 1 ∧ a * x ≤ 1 ∧
        (Fintype.card (wlev gl r 0).B.L : ℝ) * (a * x) ^ 2 ^ n ≤ 1 ∧
          ∀ e : ℝ, e = malBound a b (Fintype.card (wlev gl r 0).B.L)
            (Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L)
            (Fintype.card (TIdx gl.get)) r n x → e * (2 + 2 * e) ≤ δ) := by
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_late hb
  refine ⟨K, hK, fun {ι} _ _ gl δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (wordT gl.get)
    (by have := le_wordT gl.get; omega) hδ
  have hBL := card_wlev_zero_le gl.get r
  refine ⟨r, n, le_trans (by exact_mod_cast
    (card_jlevelW_le_level0 _ n).trans (Nat.mul_le_mul_left _ hBL)) hsz, fun hδ1 x hx hxT => ?_⟩
  obtain ⟨hr, hlev⟩ := hacc hδ1
  obtain ⟨h1, h2, h3⟩ := rates_of_lt ha hb hx hxT
  have hN : Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      lateB r (wordT gl.get) :=
    ((Fintype.card_le_of_injective
      (Sum.inr : (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L →
        (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L)
      Sum.inr_injective).trans (card_le_card_jlevelW_zero (compMagic (ccirc gl.get) (cmag gl.get)
        (Fac.depth r) (wsched gl.get r)))).trans hBL
  obtain ⟨hn1, hn2, hn3⟩ := hlev _ (a * x) _ (by positivity) h2 (Nat.cast_nonneg _)
    (by exact_mod_cast hBL) hN
  refine ⟨h1, by linarith, hn3, fun e he => ?_⟩
  rw [he]
  exact (malBound_le (by linarith) (by linarith) hx h3 hδ.le hδ1 hn1 hn2
    (hr _ (card_TIdx_le gl.get))).2.2

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
statistical distance and a size linear in the size of the scheduled word circuit** (Gottesman,
Theorem 15.5, p. 309, in the model of Definition 15.2). There are a threshold `pT > 0` and a
constant `K` with the following property. Take any bath `H`, any word `gl` of Clifford gates and
`T`, `T†` on the register `|0…0⟩`, any coupling strength `η < pT` and any `ε > 0`. Then there
are a number `r` of rounds of distillation and a level `n` of the tower of the word with late
magic states, with at most `K V log (2 + V / ε) ^ 29` locations, `V = LateMagic.wordT` the
number of locations of the word circuit along its schedule, such that for every continuous
self-adjoint Hamiltonian of the bath and every continuous self-adjoint coupling of each qubit to
the bath of norm at most `η`, there is a Hamiltonian model with feed-forward of the level with
its constructed schedule in which, from every normalized state of the bath, the distribution of
the outcomes is within statistical distance `ε` of the output distribution of the word.

Restrictions with respect to the book's statement:

* `V` counts the waiting steps of the word circuit scheduled one gate after the other, every
  preparation and every magic state one step before its first use: `V` is of the order of
  `k m` for `k` gates on `m` qubits, not of `k + 2 m` (see the module docstring);
* the others are those of `QHam.thm155WordDistance_rw`, except that a raw magic state is
  present only from the window of the gate that consumes it. -/
theorem thm155WordDistance_late : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          HilbertMB.MemTower.FProg.polyBound K 29 (wordT gl.get) ε ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ffSimulates_of_le.{u}
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_word_late ha hb
  refine ⟨1 / (13440 * a * b), by positivity, K, hK,
    fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl hδ
  refine ⟨r, n, hsz, ?_⟩
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact ffSimulates_of_one_le
      (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) n H
      (FProg.isProbDist_wordLaw gl) hη0 hδ1.le
  obtain ⟨h2η, haη, hN, he⟩ := hacc hδ1 (by positivity : 0 ≤ 2 * η) (two_mul_lt_of_lt hηT)
  rw [← adaptLaw_ccirc_word]
  exact hab (Λ := (wsched gl.get r).listing)
    (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) ⟨rfl, rfl⟩ n H
    hη0 h2η haη hN rfl (he _ rfl)

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance, a mixed
initial state of the bath and a size linear in the size of the scheduled word circuit**
(Gottesman, Theorem 15.5, p. 309): `LateMagic.thm155WordDistance_late` with the outcome
distribution from every mixed state of the bath; the same restrictions. -/
theorem thm155WordDistance_mixed_late : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          HilbertMB.MemTower.FProg.polyBound K 29 (wordT gl.get) ε ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, K, hK, h⟩ := thm155WordDistance_late.{u}
  refine ⟨pT, hpT, K, hK, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

/-- **The outcome distribution of the level `n` of the scheduled tower** of the consumer `A` fed
by the factories `F`, listed along the schedule `Ts`, under the coherent noise `N`, from perfect raw
`|T⟩` states on the leaves of the factories (physical qubits, not encoded) and the bath state `h₀`:
the Born law of the final state of computer and bath, read out by the decoded logical record. -/
noncomputable def injLaw {Out Rm : Type} [DecidableEq Out] [Fintype Rm] [DecidableEq Rm] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
    (F : Fac) (Ts : Sched (DistillTower.compW A M F)) (n : ℕ) {q : ℝ}
    (N : FFNoise (SMagic.lvn (compMagic A M F Ts) n) H q) (h₀ : H) : Out → ℝ :=
  outDistQ (fun p => (compW A M F Ts).C.readout ((SMagic.lvn (compMagic A M F Ts) n).dec
      (regRec (SMagic.lvn (compMagic A M F Ts) n).B.prog p.1)))
    (N.evolution (vec 0 (isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ tT) h₀))

/-- **The threshold for independent coherent noise, Clifford + `T` words, with the magic states
injected inside the tower when they are needed** (Gottesman, Section 15.8.2 with Theorem 15.5
and Theorem 14.7). There are a threshold `qT > 0` and a constant `K` with the following
property. Take any bath `H`, any word `gl` of Clifford gates and `T`, `T†` on the register
`|0…0⟩`, any amplitude `q₀ < qT` and any `δ > 0`. Then there are a number `r` of rounds of
distillation and a level `n` of the tower of the word with late magic states, with at most
`K V log (2 + V / δ) ^ 29` locations, `V = LateMagic.wordT` the number of locations of the word
circuit along its schedule, such that under every independent coherent noise of amplitude `q₀`
on the level, from perfect raw `|T⟩` states on the leaves of the factories and every normalized
state of the bath, the outcome distribution is within statistical distance `δ` of the
measurement distribution of the word.

Restriction: `V` is of the order of `k m` for `k` gates on `m` qubits, not of `k + 2 m` (see
the module docstring). -/
theorem threshold_word_inject_late : ∃ qT : ℝ, 0 < qT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ} (hq₀ : 0 ≤ q₀),
      q₀ < qT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          HilbertMB.MemTower.FProg.polyBound K 29 (wordT gl.get) δ ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_unoise_le.{u}
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_word_late ha hb
  refine ⟨1 / (6720 * a * b), by positivity, K, hK,
    fun H _ _ _ ι _ _ gl q₀ hq₀ hqT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl hδ
  refine ⟨r, n, hsz, fun Nz h₀ hh₀ => ?_⟩
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact (statDist_unoise_le_one
      (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) n hq₀ Nz hh₀
      (FProg.isProbDist_wordLaw gl)).trans hδ1.le
  obtain ⟨hq1, haq, hN, he⟩ := hacc hδ1 hq₀ hqT
  rw [← adaptLaw_cmag]
  exact (hab (Λ := (wsched gl.get r).listing)
    (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) ⟨rfl, rfl⟩ n hq₀
    Nz hq1 haq hN h₀ hh₀ _ rfl).trans (he _ rfl)

/-- **The book's example with the magic states injected inside the tower when they are
needed** (Gottesman, Section 15.8.2, systematic over-rotations):
`LateMagic.threshold_word_inject_late` for the over-rotation of every location by an angle of
absolute value at most `θ₀`; the same size and the same restriction. -/
theorem threshold_word_rot_inject_late : ∃ θT : ℝ, 0 < θT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀),
      θ₀ < θT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          HilbertMB.MemTower.FProg.polyBound K 29 (wordT gl.get) δ ∧
        ∀ θ : ((wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r) n
              ((UNoise.rot θ hθ).toFFNoise H hθ0 (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨qT, hqT, K, hK, h⟩ := threshold_word_inject_late.{u}
  refine ⟨qT, hqT, K, hK, fun H _ _ _ ι _ _ gl θ₀ hθ0 hθ₀ δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hθ0 hθ₀ hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot θ hθ) h₀ hn₀⟩

end

end LateMagic
