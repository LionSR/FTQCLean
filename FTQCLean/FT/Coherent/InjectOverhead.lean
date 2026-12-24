/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.InjectThreshold
import FTQCLean.FT.Hamiltonian.WordOverhead

/-!
# The threshold for independent coherent noise with injected magic states: an explicit size

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 with the
overhead clause of Theorem 15.5 in a first form: in the theorems of
`FTQCLean.FT.Coherent.InjectThreshold` the number of rounds of distillation and the level of the
scheduled tower are chosen in closed form (`QHam.exists_rounds_level_le`), and the simulation of
a word of `k` gates on `m` qubits within statistical distance `δ` has at most
`K T² log (2 + T / δ) ^ 29` locations, `T = k + 2 m`, with `K` an absolute constant.

The bound is quadratic in `T`: the level `0` of the scheduled tower has one location per time
step. This falls short of the book's claim of an overhead polylogarithmic in `T / δ`, that is, a
size linear in `T` up to the polylogarithmic factor.

## Main statements

* `QCohU.statDist_unoise_le_one`: the trivial bound on the statistical distance.
* `QCohU.threshold_word_inject_overhead`, `QCohU.threshold_word_rot_inject_overhead`,
  `QCohU.threshold_gateSet_inject_overhead`: Clifford + `T` words, the book's example of
  over-rotations, and circuits over a finite gate set (`K T² log (2 + T / δ) ^ 37`).

## Restrictions

Those of `FTQCLean.FT.Coherent.InjectThreshold` (pure locations in the amplitude form (15.33),
a noiseless classical controller), and the size quadratic in `T`.
-/

open Matrix Finset

namespace QCohU

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation QHam
  HilbertMB.MemTower

universe u

/-- **The outcome distribution of a level of the scheduled tower under independent coherent noise is
within statistical distance `1` of every probability distribution**: the noise is isometric, so it
is a probability distribution. -/
theorem statDist_unoise_le_one {Out R : Type} [Fintype Out] [DecidableEq Out] [Fintype R]
    [DecidableEq R] {A : FCircuit Out} {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) (n : ℕ) {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (N : UNoise (SMagic.lvn M n) q₀) {h₀ : H} (hh₀ : ‖h₀‖ = 1) {P : Out → ℝ} (hP : IsProbDist P) :
    statDist (outDistQ (fun p => A.C.readout
        ((SMagic.lvn M n).dec (regRec (SMagic.lvn M n).B.prog p.1)))
      ((N.toFFNoise H hq₀ ((SMagic.jgood_levelW M n).igood isDensity_sigmaT)).evolution
        (vec 0 (isoM (jlevelW M n).ι *ᵥ tT) h₀))) P ≤ 1 := by
  have hg : IGood _ (SMagic.lvn M n) := (SMagic.jgood_levelW M n).igood isDensity_sigmaT
  exact statDist_le_one (isProbDist_outDistQ _ (((N.toFFNoise H hq₀ hg).norm_evolution hg
    (fun κ => N.toQNoise_isIsometric H hq₀ κ) (QRead.vec_zero_clearOff _ _)).trans
      (norm_vec_isoM_tT M n hh₀))) hP

/-- **The threshold for independent coherent noise, Clifford + `T` words, with the magic states
injected inside the tower and an explicit size** (Section 15.8.2 with Theorem 15.5). There are a
threshold `qT > 0` and a constant `K` with the following property. Take any bath `H`, any word
`gl` of `k` Clifford gates and `T`, `T†` on the register `|0…0⟩` of `m` qubits, any amplitude
`q₀ < qT` and any `δ > 0`. Then there are a number `r` of rounds of distillation and a level
`n` of the scheduled tower of the word, with at most `K T² log (2 + T / δ) ^ 29` locations,
`T = k + 2 m`, such that under every independent coherent noise of amplitude `q₀` on the level,
from perfect raw `|T⟩` states on the leaves of the factories and every normalized state of the
bath, the outcome distribution is within statistical distance `δ` of the measurement
distribution of the word.

The size is quadratic in `T`, not linear up to the polylogarithmic factor as the book claims:
the level `0` is scheduled with one location per time step. -/
theorem threshold_word_inject_overhead : ∃ qT : ℝ, 0 < qT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ} (hq₀ : 0 ≤ q₀),
      q₀ < qT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) δ ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_inject_le.{u}
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_word_le ha hb
  refine ⟨1 / (6720 * a * b), by positivity, K, hK,
    fun H _ _ _ ι _ _ gl q₀ hq₀ hqT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl hδ
  refine ⟨r, n, hsz, fun Nz h₀ hh₀ => ?_⟩
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact (statDist_unoise_le_one (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) n hq₀ Nz
      hh₀ (FProg.isProbDist_wordLaw gl)).trans hδ1.le
  obtain ⟨hq1, haq, hN, he⟩ := hacc hδ1 hq₀ hqT
  rw [← adaptLaw_cmag]
  exact (hab (ccirc gl.get) (cmag gl.get) r n hq₀ Nz hq1 haq hN h₀ hh₀).trans he

/-- **The book's example with the magic states injected inside the tower and an explicit size**
(Section 15.8.2, systematic over-rotations): `QCohU.threshold_word_rot_inject` with at most
`K T² log (2 + T / δ) ^ 29` locations. The size is quadratic in `T`, which falls short of the
book's claim. -/
theorem threshold_word_rot_inject_overhead : ∃ θT : ℝ, 0 < θT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀),
      θ₀ < θT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) δ ∧
        ∀ θ : ((wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              ((UNoise.rot θ hθ).toFFNoise H hθ0 (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨qT, hqT, K, hK, h⟩ := threshold_word_inject_overhead.{u}
  refine ⟨qT, hqT, K, hK, fun H _ _ _ ι _ _ gl θ₀ hθ0 hθ₀ δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hθ0 hθ₀ hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot θ hθ) h₀ hn₀⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **The threshold for independent coherent noise in quantum circuits, with the magic states
injected inside the tower and an explicit size** (Section 15.8.2 with Theorem 15.5 and
Section 15.1.1). There is a threshold `qT > 0`, and for every finite gate set `U` a constant
`K`, such that every circuit `c` of `N` gates of the set on `m` qubits, every amplitude
`q₀ < qT` and every `δ > 0` have a Clifford + `T` word, a number `r` of rounds of distillation
and a level `n` of the scheduled tower of the word, with at most `K T² log (2 + T / δ) ^ 37`
locations, `T = N + 2 m`, whose outcome distribution under every independent coherent noise of
amplitude `q₀`, from perfect raw `|T⟩` states on the leaves of the factories, is within `δ` of
that of `c` on `|0…0⟩`. The size is quadratic in `T`, which falls short of the book's claim. -/
theorem threshold_gateSet_inject_overhead : ∃ qT : ℝ, 0 < qT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {q₀ : ℝ} (hq₀ : 0 ≤ q₀), q₀ < qT → ∀ {δ : ℝ}, 0 < δ →
        ∃ (gl : List (RGate ι)) (r n : ℕ),
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 37 (c.length + 2 * Fintype.card ι) δ ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨qT, hqT, K₁, hK₁, h⟩ := threshold_word_inject_overhead.{u}
  refine ⟨qT, hqT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  obtain ⟨K, hK, hcomp⟩ := quadBound_comp hK₁ hK₂
  refine ⟨K, hK, fun {ι} _ _ c q₀ hq₀ hlt δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, n, hsz, hN⟩ := h H gl hq₀ hlt (half_pos hδ)
  refine ⟨gl, r, n, hsz.trans (hcomp c.length gl.length (Fintype.card ι) hδ hlen),
    fun N h₀ hn₀ => ?_⟩
  have h1 := hN N h₀ hn₀
  linarith [statDist_triangle (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
    (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀) (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSet

end QCohU
