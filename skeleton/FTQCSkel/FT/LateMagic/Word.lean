/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivThreshold
import FTQCLean.FT.Coherent.InjectThreshold
import FTQCLean.FT.Hamiltonian.WordOverhead
import FTQCLean.FT.Coherent.InjectOverhead
import FTQCSkel.FT.LateMagic.Coherent
import FTQCSkel.FT.LateMagic.Schedule

/-!
# Theorem 15.5 for words with magic states that enter when they are needed

The Hamiltonian word theorem and the injected coherent word theorem (Gottesman, Theorem 15.5,
p. 309, in the model of Definition 15.2; Section 15.8.2; Theorem 14.7) on the tower
`LateMagic.jlevelW` of the word circuit with its factories along the schedule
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

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The schedule of the level `n` of the scheduled tower of a word. -/
noncomputable abbrev wtim (gl : List (RGate ι)) (r n : ℕ) : (wlev gl r n).B.L → ℕ :=
  jtimeW (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) n

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The invariants of the level `n` of the scheduled tower of a word on perfect raw `|T⟩`
states. -/
theorem igood_wlev (gl : List (RGate ι)) (r n : ℕ) :
    IGood (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r))
      ((wlev gl r n).toI sigmaT) :=
  (jgood_levelW _ n).igood isDensity_sigmaT

end

section

/-- **The initial state of a level of the scheduled tower has norm one**: the encoded perfect
magic states, the register `|0⟩` on every other cell and a normalized state `h₀` of the bath. -/
theorem norm_vec_isoM_tT {Out : Type} {R : Type} [Fintype R] [DecidableEq R]
    {A : FCircuit Out} (M : MagicIn A R) (n : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {h₀ : H} (hh₀ : ‖h₀‖ = 1) :
    ‖(vec 0 (isoM (jlevelW M n).ι *ᵥ tT) h₀ :
      StateSp (Cfg ((jlevelW M n).toI sigmaT).B.L ((jlevelW M n).toI sigmaT).B.Q) H)‖ = 1 := by
  have h1 := QRead.norm_vec_zero (L := ((jlevelW M n).toI sigmaT).B.L)
    (isoM (jlevelW M n).ι *ᵥ tT) h₀
  have h2 : ∑ y, ‖(isoM (jlevelW M n).ι *ᵥ tT) y‖ ^ 2 = 1 := by
    have h3 := (isDensity_embed (jgood_levelW M n).inj isDensity_sigmaT).trace_eq
    rw [sigmaT, embed_vecMulVec, Matrix.trace_vecMulVec] at h3
    rw [← re_dotProduct_star', h3, Complex.one_re]
  rw [h2, one_mul, hh₀] at h1
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1

end

section

/-- **Every level of the scheduled tower of a word simulates the word within statistical
distance `ε ≥ 1`** in the Hamiltonian model: the model exists at every coupling strength, its
evolution preserves the norm, and two probability distributions are within distance `1`. -/
theorem ffSimulates_wlev_of_one_le (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (r n : ℕ)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 1 ≤ ε) :
    FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n) (isoM (wlev gl r n).ι *ᵥ tT)
      (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨Mh, h1, h2, -, -, h5⟩ :=
    exists_ffHamModelW _ isDensity_sigmaT n HB hB hBm hBc g hgs hgm hgc hη hgη
  refine ⟨Mh, h1, h2, h5, fun h₀ hh₀ => ?_⟩
  have hΨ := norm_vec_isoM_tT
    (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) n hh₀
  have hE := norm_evolution_eq_one ((jgood_levelW _ n).igood isDensity_sigmaT) Mh hΨ
  exact (statDist_le_one (isProbDist_outDistQ _ hE) (FProg.isProbDist_wordLaw gl)).trans hε

end

section

/-- **The outcome distribution of a level of the scheduled tower of a word under independent
coherent noise is within statistical distance `1` of that of the word**: the noise is isometric,
so both are probability distributions. -/
theorem statDist_injLaw_le_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (r n : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (N : UNoise ((wlev gl r n).toI sigmaT) q₀) {h₀ : H}
    (hh₀ : ‖h₀‖ = 1) :
    statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r) n
        (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀) (FProg.wordLaw gl) ≤ 1 := by
  have hN : ∀ κ, ((N.toFFNoise H hq₀ (igood_wlev gl r n)).N κ).IsIsometric :=
    fun κ => N.toQNoise_isIsometric H hq₀ κ
  refine statDist_le_one (isProbDist_outDistQ _ ?_) (FProg.isProbDist_wordLaw gl)
  rw [FFNoise.norm_evolution _ (igood_wlev gl r n) hN (QRead.vec_zero_clearOff _ _)]
  exact norm_vec_isoM_tT _ n hh₀

end

section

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
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillW_le_rw.{u}
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_late hb
  refine ⟨1 / (13440 * a * b), by positivity, K, hK,
    fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  have hkV : gl.length ≤ wordT gl.get := by
    have := le_wordT gl.get
    omega
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (wordT gl.get) hkV hδ
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)
  have hBL : Fintype.card (jlevelW F 0).B.L ≤ lateB r (wordT gl.get) :=
    card_wlev_zero_le gl.get r
  refine ⟨r, n, le_trans ?_ hsz, ?_⟩
  · exact_mod_cast (card_jlevelW_le F n).trans (Nat.mul_le_mul_left _ hBL)
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact ffSimulates_wlev_of_one_le H gl r n hη0 hδ1.le
  obtain ⟨hr, hlev⟩ := hacc hδ1
  have hηa : 2 * (a * (2 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hηb : 3360 * (b * (4 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hb0 : 0 < b := by linarith
  have hN₀ : (Fintype.card (jlevelW F 0).B.L : ℝ) ≤ (lateB r (wordT gl.get) : ℝ) := by
    exact_mod_cast hBL
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hN : N ≤ lateB r (wordT gl.get) :=
    ((Fintype.card_le_of_injective
      (Sum.inr : (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L →
        (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L)
      Sum.inr_injective).trans (card_le_card_jlevelW_zero F)).trans hBL
  obtain ⟨hn1, hn2, hn3⟩ := hlev N₀ (a * (2 * η)) N (by positivity) (by linarith)
    (by positivity) hN₀ hN
  have hr' := hr _ (card_TIdx_le gl.get)
  set ε : ℝ := δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ :=
    exists_ffHamModelW F isDensity_sigmaT n HB hB hBm hBc g hgs hgm hgc hη0 hgη
  refine ⟨Mh, h1, h2, h5, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  refine (hab (ccirc gl.get) (cmag gl.get) r n (wsched gl.get r) Mh h3 h4 (by nlinarith)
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
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr'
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

end

section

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

end

section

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
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_inject_le.{u}
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_late hb
  refine ⟨1 / (6720 * a * b), by positivity, K, hK,
    fun H _ _ _ ι _ _ gl q₀ hq₀ hqT δ hδ => ?_⟩
  have hkV : gl.length ≤ wordT gl.get := by
    have := le_wordT gl.get
    omega
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (wordT gl.get) hkV hδ
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)
  have hBL : Fintype.card (jlevelW F 0).B.L ≤ lateB r (wordT gl.get) :=
    card_wlev_zero_le gl.get r
  refine ⟨r, n, le_trans ?_ hsz, fun Nz h₀ hh₀ => ?_⟩
  · exact_mod_cast (card_jlevelW_le F n).trans (Nat.mul_le_mul_left _ hBL)
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact (statDist_injLaw_le_one gl r n hq₀ Nz hh₀).trans hδ1.le
  obtain ⟨hr, hlev⟩ := hacc hδ1
  have hqa : 2 * (a * q₀) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hqT
    nlinarith
  have hqb : 3360 * (b * (2 * q₀)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hqT
    nlinarith
  have hb0 : 0 < b := by linarith
  have hq1 : q₀ ≤ 1 := by nlinarith
  have hN₀ : (Fintype.card (jlevelW F 0).B.L : ℝ) ≤ (lateB r (wordT gl.get) : ℝ) := by
    exact_mod_cast hBL
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hN : N ≤ lateB r (wordT gl.get) :=
    ((Fintype.card_le_of_injective
      (Sum.inr : (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L →
        (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L)
      Sum.inr_injective).trans (card_le_card_jlevelW_zero F)).trans hBL
  obtain ⟨hn1, hn2, hn3⟩ := hlev N₀ (a * q₀) N (by positivity) (by linarith) (by positivity)
    hN₀ hN
  have hr' := hr _ (card_TIdx_le gl.get)
  set ε : ℝ := δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith
  rw [← adaptLaw_cmag]
  refine (hab (ccirc gl.get) (cmag gl.get) r n (wsched gl.get r) hq₀ Nz hq1 (by linarith) hn3
    h₀ hh₀).trans ?_
  set c := N₀ * (a * q₀) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  have hω0 : 0 ≤ b * (2 * q₀ + c) := by positivity
  have hω : 210 * (b * (2 * q₀ + c)) ≤ 1 / 2 := by nlinarith
  have hmal := malCost_le r hω0 (by linarith)
  have hmal0 := malCost_nonneg r hω0
  have hmal' : malCost r (b * (2 * q₀ + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    hmal.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω _)
      (by norm_num))
  have hQ : (1 + malCost r (b * (2 * q₀ + c))) ^ Fintype.card (TIdx gl.get) ≤ 1 + ε :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr'
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (2 * q₀ + c))) ^ Fintype.card (TIdx gl.get) :=
    one_le_pow₀ (by linarith)
  have hPQ : (1 + c) ^ N * (1 + malCost r (b * (2 * q₀ + c))) ^ Fintype.card (TIdx gl.get) - 1
      ≤ 3 * ε := by
    have := mul_le_mul hn1 hQ (by linarith) (by linarith)
    nlinarith
  have hPQ0 : 0 ≤ (1 + c) ^ N * (1 + malCost r (b * (2 * q₀ + c))) ^
      Fintype.card (TIdx gl.get) - 1 := by nlinarith
  nlinarith

end

section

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
