/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.InjectOverhead
import FTQCLean.FT.Hamiltonian.LinearWord

/-!
# Independent coherent noise with injected magic states: a size linear in the size of the circuit

Section 15.8.2 with Theorem 15.5 (p. 309): the threshold theorems for independent coherent noise
on the scheduled tower of a word, with the magic states injected inside the tower, and their
overhead clause in the form of the book. When the circuit of the word arranged in time steps has
`T` locations (`QHam.wordSize`), the simulation has at most `K T log (2 + T / δ) ^ 29`
locations.

## Main statements

* `QCohU.threshold_word_inject_linear`: independent coherent noise of amplitude `q₀`.
* `QCohU.threshold_word_rot_inject_linear`: systematic over-rotations.
* `QCohU.threshold_gateSet_inject_linear`: circuits over a finite gate set.

## Restrictions

Those of `FTQCLean.FT.Coherent.InjectOverhead`; `T` is the size of one arrangement of the word,
of the order of `(k + 2 m)²` for `k` gates on `m` qubits (see
`QHam.thm155WordDistance_linear`).
-/

open Matrix Finset

namespace QCohU

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation QHam
  HilbertMB.MemTower

universe u

/-- **The threshold for independent coherent noise, Clifford + `T` words, with the magic states
injected inside the tower and a size linear in the size of the circuit** (Section 15.8.2 with
Theorem 15.5). There are a threshold `qT > 0` and a constant `K` with the following property.
Take any bath `H`, any word `gl` of Clifford gates and `T`, `T†` on the register `|0…0⟩`, any
amplitude `q₀ < qT` and any `δ > 0`. Then there are a number `r` of rounds of distillation and
a level `n` of the scheduled tower of the word, with at most `K T log (2 + T / δ) ^ 29`
locations, `T = QHam.wordSize gl` the number of locations of the circuit of the word arranged
in time steps, such that under every independent coherent noise of amplitude `q₀` on the level,
from perfect raw `|T⟩` states on the leaves of the factories and every normalized state of the
bath, the outcome distribution is within statistical distance `δ` of the measurement
distribution of the word.

`T` is the size of one arrangement of the word, of the order of `(k + 2 m)²` for `k` gates on
`m` qubits; the overhead is not polylogarithmic with respect to an arrangement with fewer
locations. -/
theorem threshold_word_inject_linear : ∃ qT : ℝ, 0 < qT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ} (hq₀ : 0 ≤ q₀),
      q₀ < qT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) δ ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨qT, hqT, K, hK, h⟩ := threshold_word_inject_overhead.{u}
  refine ⟨qT, hqT, 12 * K, by positivity, fun H _ _ _ ι _ _ gl q₀ hq₀ hlt δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hq₀ hlt hδ
  exact ⟨r, n, hsz.trans (quadBound_le_polyBound hK 29 (le_wordSize gl) (sq_le_wordSize gl) hδ),
    hN⟩

/-- **The book's example with the magic states injected inside the tower and a size linear in
the size of the circuit** (Section 15.8.2, systematic over-rotations):
`QCohU.threshold_word_rot_inject` with at most `K T log (2 + T / δ) ^ 29` locations,
`T = QHam.wordSize gl`. -/
theorem threshold_word_rot_inject_linear : ∃ θT : ℝ, 0 < θT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀),
      θ₀ < θT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) δ ∧
        ∀ θ : ((wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              ((UNoise.rot θ hθ).toFFNoise H hθ0 (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨qT, hqT, K, hK, h⟩ := threshold_word_inject_linear.{u}
  refine ⟨qT, hqT, K, hK, fun H _ _ _ ι _ _ gl θ₀ hθ0 hθ₀ δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hθ0 hθ₀ hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot θ hθ) h₀ hn₀⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **The threshold for independent coherent noise in quantum circuits, with the magic states
injected inside the tower and a size linear in the size of the compiled circuit**
(Section 15.8.2 with Theorem 15.5 and Section 15.1.1). There is a threshold `qT > 0`, and for
every finite gate set `U` a constant `K`, such that every circuit `c` of `N` gates of the set,
every amplitude `q₀ < qT` and every `δ > 0` have a Clifford + `T` word `gl` of at most
`K N log (2 + N / (δ / 2)) ^ 4` gates, a number `r` of rounds of distillation and a level `n`
of the scheduled tower of the word, with at most `K T log (2 + T / (δ / 2)) ^ 29` locations,
`T = QHam.wordSize gl`, whose outcome distribution under every independent coherent noise of
amplitude `q₀`, from perfect raw `|T⟩` states on the leaves of the factories, is within `δ` of
that of `c` on `|0…0⟩`. The two overheads are stated separately, that of the simulation with
respect to the size of the arrangement of the compiled word. -/
theorem threshold_gateSet_inject_linear : ∃ qT : ℝ, 0 < qT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {q₀ : ℝ} (hq₀ : 0 ≤ q₀), q₀ < qT → ∀ {δ : ℝ}, 0 < δ →
        ∃ (gl : List (RGate ι)) (r n : ℕ),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) (δ / 2) ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨qT, hqT, K₁, hK₁, h⟩ := threshold_word_inject_linear.{u}
  refine ⟨qT, hqT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  refine ⟨K₁ + K₂, by positivity, fun {ι} _ _ c q₀ hq₀ hlt δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, n, hsz, hN⟩ := h H gl hq₀ hlt (half_pos hδ)
  have hmono : ∀ (a T : ℕ) {K K' : ℝ}, K ≤ K' →
      FProg.polyBound K a T (δ / 2) ≤ FProg.polyBound K' a T (δ / 2) := fun a T K K' hKK => by
    have hT : (1 : ℝ) ≤ 2 + T / (δ / 2) := by
      have : (0 : ℝ) ≤ T / (δ / 2) := by positivity
      linarith
    unfold FProg.polyBound
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK (Nat.cast_nonneg T))
      (pow_nonneg (Real.log_nonneg hT) a)
  refine ⟨gl, r, n, hlen.trans (hmono 4 _ (by linarith)), hsz.trans (hmono 29 _ (by linarith)),
    fun N h₀ hn₀ => ?_⟩
  have h1 := hN N h₀ hn₀
  linarith [statDist_triangle (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
    (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀) (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSet

end QCohU
