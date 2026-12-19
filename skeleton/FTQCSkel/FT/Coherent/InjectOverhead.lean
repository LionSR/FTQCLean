/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.InjectThreshold
import FTQCSkel.FT.Hamiltonian.WordOverhead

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

* `QCohU.statDist_injLaw_le_one`: the trivial bound on the statistical distance.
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

/-- **The outcome distribution of a level of the scheduled tower of a word under independent
coherent noise is within statistical distance `1` of that of the word**: the noise is isometric,
so both are probability distributions. -/
theorem statDist_injLaw_le_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (r n : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (N : UNoise ((wlev gl r n).toI sigmaT) q₀) {h₀ : H}
    (hh₀ : ‖h₀‖ = 1) :
    statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
        (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀) (FProg.wordLaw gl) ≤ 1 := by
  have hN : ∀ κ, ((N.toFFNoise H hq₀ (igood_wlev gl r n)).N κ).IsIsometric :=
    fun κ => N.toQNoise_isIsometric H hq₀ κ
  refine statDist_le_one (isProbDist_outDistQ _ ?_) (FProg.isProbDist_wordLaw gl)
  rw [FFNoise.norm_evolution _ (igood_wlev gl r n) hN (QRead.vec_zero_clearOff _ _)]
  exact norm_vec_isoM_tT _ n hh₀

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
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_le hb
  refine ⟨1 / (6720 * a * b), by positivity, K, hK,
    fun H _ _ _ ι _ _ gl q₀ hq₀ hqT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (Fintype.card ι) hδ
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  have hBL : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      locB r gl.length (Fintype.card ι) := by
    have := card_compW_ccirc_le gl.get r
    omega
  refine ⟨r, n, le_trans ?_ hsz, fun Nz h₀ hh₀ => ?_⟩
  · exact_mod_cast (card_jlevelW_le F n).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBL 2)))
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
  have hN₀ : (Fintype.card (jlevelW F 0).B.L : ℝ) ≤
      3 * (locB r gl.length (Fintype.card ι) : ℝ) ^ 2 := by
    have h := card_jlevelW_le F 0
    rw [pow_zero, one_mul] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hBL 2))
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hN : N ≤ locB r gl.length (Fintype.card ι) := by
    have := card_comp_ccirc_le gl r
    unfold locB
    exact_mod_cast this
  obtain ⟨hn1, hn2, hn3⟩ := hlev N₀ (a * q₀) N (by positivity) (by linarith) (by positivity)
    hN₀ hN
  have hr' := hr _ (card_TIdx_le gl.get)
  set ε : ℝ := δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith
  rw [← adaptLaw_cmag]
  refine (hab (ccirc gl.get) (cmag gl.get) r n hq₀ Nz hq1 (by linarith) hn3 h₀ hh₀).trans ?_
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
