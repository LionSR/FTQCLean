/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.ExactRates
import FTQCLean.FT.Hamiltonian.Coherent.LinearInject
import FTQCLean.FT.Hamiltonian.Coherent.RawPreparation
import FTQCLean.FT.Magic.Schedule.LateEntryWord
import FTQCLean.FT.Magic.Schedule.SlowMeasurementCPThreshold

/-!
# Explicit thresholds for universal coherent, adversarial-CP, and slow-measurement towers

`FTQCLean.FT.Hamiltonian.Coherent.InjectThreshold`, `InjectOverhead`, `LinearInject`,
`AdversarialCP`, `FTQCLean.FT.Magic.Schedule.LateEntryWord`, and
`FTQCLean.FT.Magic.Schedule.SlowMeasurementCPThreshold` establish universal fault-tolerant quantum
computation with physical raw magic states injected inside the scheduled tower (removing the
noiseless-encoding restriction `encRaw`), under independent coherent noise, adversarial local
stochastic quantum operations (with noisy raw-state preparation), late magic states, and arbitrary
measurement delays. All of them previously hid the threshold behind an existential (`∃ qT > 0` or
`∃ pT > 0`) obtained from the coarse `cohS = 10484640` constant and the spurious product
`1 / (6720 * a * b)`.

Wiring `FTQCLean.FT.Hamiltonian.MagicTower.ExactRates` (`QHam.rateAExact < 3.893 × 10¹²`,
`QHam.bExact = 388920`, `QHam.qUnivExact = 1 / (2 * rateAExact) > 1 / (8 * 10 ^ 12)`) removes the
"threshold not given in closed form" restriction across all five universal injected-magic-state
theorems simultaneously, with explicit certified numerical bounds:

1. **Independent coherent noise & systematic over-rotations with injected magic states** (`QCohU`,
   Gottesman §15.8.2): holds for every amplitude `0 ≤ q₀ ≤ QHam.qUnivExact` (in particular every
   `q₀ ≤ 1 / (8 * 10 ^ 12) = 1.25 × 10⁻¹³`), for Clifford + `T` words, over-rotations, and
   arbitrary finite gate sets, with explicit quadratic (`quadBound K 29` / `37`) and linear-in-`T`
   (`polyBound K 29 (wordSize gl)`) sizes.
2. **Late magic states entering only when needed** (`LateMagic`, Theorem 15.5 & Theorem 14.7):
   holds for every `0 ≤ q₀ ≤ QHam.qUnivExact`, with size `K V log (2 + V / δ) ^ 29`
   (`V = LateMagic.wordT`).
3. **Adversarial local stochastic noise with arbitrary quantum operations and noisy raw-state
   preparation** (`QHam.cpNoisy`, `QHam.cpNoisyPrep`, Gottesman Def. 14.1 & §13.4): holds for every
   fault rate `0 ≤ p ≤ QHam.pCPExact = qUnivExact ^ 2` (`> 1 / (64 * 10 ^ 24)`), and with noisy
   preparations of all raw magic states for every `0 ≤ p ≤ QHam.pCPPrepExact = qUnivExact ^ 2 / 2`
   (`> 1 / (128 * 10 ^ 24)`), including closed-form `quadBound K 29` / `37` size bounds.
4. **Slow measurements in parallel circuits along any schedule** (`SlowMeas`, Gottesman §15.3.2):
   holds for every delay `d` and every schedule `Ts` at explicit thresholds
   `0 ≤ p ≤ QHam.pCPPrepExact` (adversarial CP + noisy raw-state preparation) and
   `0 ≤ q ≤ QHam.qUnivExact` (independent coherent noise), for general magic-consuming circuits,
   Clifford + `T` words (including the parallel depth schedule), and arbitrary finite gate sets.

Compared with the implicit `1 / (6720 * a * b)` bound of `UnivRates` + `MalBound`, `qUnivExact` is
more than **`7.78 × 10¹²×`** larger in coherent amplitude (and **`2235×`** larger even against the
tighter `1 / (2 * (16 * rateA))`), while `pCPExact` is more than **`6 × 10²⁵×`** larger (and
**`5 × 10⁶×`** larger against `(1 / (2 * (16 * rateA))) ^ 2`).

## Restrictions

* Same model restrictions as the underlying modules: pure locations in amplitude form (15.33) for
  `QCohU.UNoise`, noiseless classical controller (slow in `SlowMeas`), and scheduled-tower size
  bounds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 14.1, Theorem 14.7, Sections 13.2, 13.4–13.5, 15.1.1, 15.3.2, 15.8.2–15.8.3
(Theorem 15.5, Lemma 15.7).
-/

open Matrix Finset

open scoped ComplexOrder

universe u

/-! ## Part 1: Independent coherent noise with injected magic states (`QCohU`) -/

namespace QCohU

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation QHam
  HilbertMB.MemTower

/-- Explicit exact-coefficient statistical distance bound for independent coherent noise on the
scheduled tower with distillation factories (`rateAExact`, `bExact`). -/
theorem statDist_unoise_le_exact {Out Rm : Type} [Fintype Out] [DecidableEq Out]
    [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ}
    {Λ : Listing (compW A M (Fac.depth r))} {𝓜 : Type}
    [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜}
    (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {q : ℝ} (hq : 0 ≤ q)
    (N : UNoise (SMagic.lvn S n) H q) (hq1 : q ≤ 1) (haq : rateAExact * q ≤ 1 / 2)
    (hN : (Fintype.card (jlevelW S 0).B.L : ℝ) * (rateAExact * q) ^ 2 ^ n ≤ 1)
    (h₀ : H) (hh₀ : ‖h₀‖ = 1) (e : ℝ)
    (he : e = malBound rateAExact bExact (Fintype.card (jlevelW S 0).B.L)
      (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n q) :
    statDist (outDistQ (fun p => (relist (compW A M (Fac.depth r)) Λ).C.readout
        ((SMagic.lvn S n).dec (regRec (SMagic.lvn S n).B.prog p.1)))
        (N.val.evolution (vec 0 (isoM (jlevelW S n).ι *ᵥ tT) h₀)))
      (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  have hj := SMagic.jgood_levelW S n
  have hg : IGood _ (SMagic.lvn S n) := hj.igood isDensity_sigmaT
  set Nf := N.val
  have h := statDist_of_isFFFaultFamily_exact hS n (Nf.isFFFaultFamily_fam hg N.bathIndep
    (sum_norm_isoM hj.inj isDensity_sigmaT)) hq hq1 haq hN h₀ hh₀.le (fun g hc =>
      ((congrArg norm (Nf.sum_ffFam_fam hg _ hc h₀)).trans ((Nf.withCtrl g hc).norm_evolution
        (igood_withCtrl hg hc) (fun κ => N.isIsometric (g κ))
        (QRead.vec_zero_clearOff _ _))).trans
          ((norm_vec_isoM hj.inj isDensity_sigmaT h₀).trans hh₀)) e he
  exact le_of_eq_of_le (congrArg (fun v => statDist (outDistQ _ v) _)
    (Nf.sum_ffFam_fam hg _ isCausalMap_id h₀).symm) h

/-- `QCohU.statDist_unoise_le_exact` for the composite circuit in its own order. -/
theorem statDist_inject_le_exact {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {Rm : Type} [Fintype Rm]
    [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (N : UNoise (lvn A M (Fac.depth r) n) H q) (hq1 : q ≤ 1) (haq : rateAExact * q ≤ 1 / 2)
    (hN : (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
      (rateAExact * q) ^ 2 ^ n ≤ 1) (h₀ : H) (hh₀ : ‖h₀‖ = 1) :
    statDist (injLaw A M (Fac.depth r) n N.val h₀)
      (A.adaptLaw (embed M.ι sigmaT)) ≤
      distBound rateAExact bExact A M r n q * (2 + 2 * distBound rateAExact bExact A M r n q) :=
  statDist_unoise_le_exact (Λ := .self _) (S := compMagic A M (Fac.depth r)) ⟨rfl, rfl⟩ n hq N
    hq1 haq hN h₀ hh₀ _ rfl

/-- **Independent coherent noise on Clifford + `T` words with injected magic states, explicit
closed-form threshold `q₀ ≤ QHam.qUnivExact`** (in particular every `q₀ ≤ 1 / (8 * 10 ^ 12)`). -/
theorem threshold_word_inject_exact (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hqT : q₀ ≤ qUnivExact) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r n : ℕ,
      Fintype.card (wlev gl r n).B.L ≤
        (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
      ∀ N : UNoise ((wlev gl r n).toI sigmaT) H q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
          (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨r, n, h⟩ := exists_rounds_level_word_exact hq₀ hqT hδ gl
  obtain ⟨hs, hq1, haq, hN, -, -, he⟩ := h n le_rfl
  refine ⟨r, n, hs, fun Nz h₀ hh₀ => ?_⟩
  rw [← adaptLaw_cmag]
  exact (statDist_inject_le_exact (ccirc gl.get) (cmag gl.get) r n hq₀ Nz hq1 haq hN h₀ hh₀).trans
    he

/-- Systematic over-rotations with injected magic states at explicit `θ₀ ≤ QHam.qUnivExact`. -/
theorem threshold_word_rot_inject_exact (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ}
    (hθ0 : 0 ≤ θ₀) (hθT : θ₀ ≤ qUnivExact) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r n : ℕ,
      Fintype.card (wlev gl r n).B.L ≤
        (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
      ∀ θ : ((wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
            (UNoise.rot H (igood_wlev gl r n) hθ0 θ hθ).val h₀)
          (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨r, n, hsz, hN⟩ := threshold_word_inject_exact H gl hθ0 hθT hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot H _ hθ0 θ hθ) h₀ hn₀⟩

/-- **Independent coherent noise with injected magic states and explicit size `quadBound K 29`**,
at explicit threshold `q₀ ≤ QHam.qUnivExact`. -/
theorem threshold_word_inject_overhead_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ},
      0 ≤ q₀ → q₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) δ ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) H q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_word_le_exact
  refine ⟨K, hK, fun H _ _ _ ι _ _ gl q₀ hq₀ hqT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl hδ
  refine ⟨r, n, hsz, fun Nz h₀ hh₀ => ?_⟩
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact (statDist_unoise_le_one (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) n Nz
      hh₀ (FProg.isProbDist_wordLaw gl)).trans hδ1.le
  obtain ⟨hq1, haq, hN, he⟩ := hacc hδ1 hq₀ hqT
  rw [← adaptLaw_cmag]
  exact (statDist_inject_le_exact (ccirc gl.get) (cmag gl.get) r n hq₀ Nz hq1 haq hN h₀ hh₀).trans
    he

/-- Systematic over-rotations with injected magic states and `quadBound K 29`, at explicit
`θ₀ ≤ QHam.qUnivExact`. -/
theorem threshold_word_rot_inject_overhead_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀),
      θ₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) δ ∧
        ∀ θ : ((wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (UNoise.rot H (igood_wlev gl r n) hθ0 θ hθ).val h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨K, hK, h⟩ := threshold_word_inject_overhead_exact.{u}
  refine ⟨K, hK, fun H _ _ _ ι _ _ gl θ₀ hθ0 hθT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hθ0 hθT hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot H _ hθ0 θ hθ) h₀ hn₀⟩

/-- **Independent coherent noise with injected magic states and size linear in `QHam.wordSize gl`**,
at explicit threshold `q₀ ≤ QHam.qUnivExact`. -/
theorem threshold_word_inject_linear_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ},
      0 ≤ q₀ → q₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) δ ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) H q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨K, hK, h⟩ := threshold_word_inject_overhead_exact.{u}
  refine ⟨12 * K, by positivity, fun H _ _ _ ι _ _ gl q₀ hq₀ hlt δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hq₀ hlt hδ
  exact ⟨r, n, hsz.trans (quadBound_le_polyBound hK 29 (le_wordSize gl) (sq_le_wordSize gl) hδ),
    hN⟩

/-- Systematic over-rotations with injected magic states and size linear in `QHam.wordSize gl`,
at explicit threshold `θ₀ ≤ QHam.qUnivExact`. -/
theorem threshold_word_rot_inject_linear_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀),
      θ₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) δ ∧
        ∀ θ : ((wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (UNoise.rot H (igood_wlev gl r n) hθ0 θ hθ).val h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨K, hK, h⟩ := threshold_word_inject_linear_exact.{u}
  refine ⟨K, hK, fun H _ _ _ ι _ _ gl θ₀ hθ0 hθT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hθ0 hθT hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot H _ hθ0 θ hθ) h₀ hn₀⟩

section GateSetExact

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Finite gate set threshold with injected magic states, explicit `q₀ ≤ QHam.qUnivExact`**. -/
theorem threshold_gateSet_inject_exact (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] [Finite G] [∀ g, Nonempty (ν g)]
    (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {q₀ : ℝ}, 0 ≤ q₀ → q₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ → ∃ gl : List (RGate ι),
      (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧ ∃ r n : ℕ,
      Fintype.card (wlev gl r n).B.L ≤
        (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
      ∀ N : UNoise ((wlev gl r n).toI sigmaT) H q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
          (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c q₀ hq₀ hlt δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, n, hsz, hN⟩ := threshold_word_inject_exact H gl hq₀ hlt (half_pos hδ)
  refine ⟨gl, hlen, r, n, hsz, fun N h₀ hn₀ => ?_⟩
  have h1 := hN N h₀ hn₀
  linarith [statDist_triangle (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
    (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

/-- **Finite gate set threshold with injected magic states and `quadBound K 37`**, explicit
`q₀ ≤ QHam.qUnivExact`. -/
theorem threshold_gateSet_inject_overhead_exact (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] [Finite G] [∀ g, Nonempty (ν g)]
    (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {q₀ : ℝ}, 0 ≤ q₀ → q₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ →
      ∃ (gl : List (RGate ι)) (r n : ℕ),
      (Fintype.card (wlev gl r n).B.L : ℝ) ≤
        quadBound K 37 (c.length + 2 * Fintype.card ι) δ ∧
      ∀ N : UNoise ((wlev gl r n).toI sigmaT) H q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
          (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨K₁, hK₁, h⟩ := threshold_word_inject_overhead_exact.{u}
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  obtain ⟨K, hK, hcomp⟩ := quadBound_comp hK₁ hK₂
  refine ⟨K, hK, fun {ι} _ _ c q₀ hq₀ hlt δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, n, hsz, hN⟩ := h H gl hq₀ hlt (half_pos hδ)
  refine ⟨gl, r, n, hsz.trans (hcomp c.length gl.length (Fintype.card ι) hδ hlen),
    fun N h₀ hn₀ => ?_⟩
  have h1 := hN N h₀ hn₀
  linarith [statDist_triangle (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
    (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

/-- **Finite gate set threshold with injected magic states and linear size in `wordSize gl`**,
explicit `q₀ ≤ QHam.qUnivExact`. -/
theorem threshold_gateSet_inject_linear_exact (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] [Finite G] [∀ g, Nonempty (ν g)]
    (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {q₀ : ℝ}, 0 ≤ q₀ → q₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ →
      ∃ (gl : List (RGate ι)) (r n : ℕ),
      (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧
      (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) (δ / 2) ∧
      ∀ N : UNoise ((wlev gl r n).toI sigmaT) H q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
          (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨K₁, hK₁, h⟩ := threshold_word_inject_linear_exact.{u}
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
  linarith [statDist_triangle (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n N.val h₀)
    (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSetExact

end QCohU

/-! ## Part 2: Late magic states (`LateMagic`, size `K V log (2 + V / δ) ^ 29`) -/

namespace LateMagic

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation CompilingMultiQubit
  CompilingBudget SolovayKitaev CompilingEmbedded QHam HilbertMB.MemTower QCohU

/-- Closed-form rounds and level for late magic states at every `0 ≤ x ≤ QHam.qUnivExact`. -/
theorem exists_rounds_level_word_late_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
      (Fintype.card (LateMagic.wlev gl r n).B.L : ℝ) ≤
        HilbertMB.MemTower.FProg.polyBound K 29 (wordT gl.get) δ ∧
      (δ ≤ 1 → ∀ {x : ℝ}, 0 ≤ x → x ≤ qUnivExact → x ≤ 1 ∧ rateAExact * x ≤ 1 / 2 ∧
        (Fintype.card (LateMagic.wlev gl r 0).B.L : ℝ) * (rateAExact * x) ^ 2 ^ n ≤ 1 ∧
          ∀ e : ℝ, e = malBound rateAExact bExact (Fintype.card (LateMagic.wlev gl r 0).B.L)
            (Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L)
            (Fintype.card (TIdx gl.get)) r n x → e * (2 + 2 * e) ≤ δ) := by
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_late one_le_bExact
  refine ⟨K, hK, fun {ι} _ _ gl δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (wordT gl.get)
    (by have := le_wordT gl.get; omega) hδ
  have hBL := card_wlev_zero_le gl.get r
  refine ⟨r, n, le_trans (by exact_mod_cast
    (card_jlevelW_le_level0 _ n).trans (Nat.mul_le_mul_left _ hBL)) hsz, fun hδ1 x hx hxT => ?_⟩
  obtain ⟨hr, hlev⟩ := hacc hδ1
  obtain ⟨h1, h2, h3⟩ := rates_of_le_qUnivExact hx hxT
  have hN : Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      lateB r (wordT gl.get) :=
    ((Fintype.card_le_of_injective
      (Sum.inr : (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L →
        (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L)
      Sum.inr_injective).trans (card_le_card_jlevelW_zero (compMagic (ccirc gl.get) (cmag gl.get)
        (Fac.depth r) (wsched gl.get r)))).trans hBL
  obtain ⟨hn1, hn2, hn3⟩ := hlev _ (rateAExact * x) _
    (mul_nonneg rateAExact_pos.le hx) h2 (Nat.cast_nonneg _) (by exact_mod_cast hBL) hN
  refine ⟨h1, h2, hn3, fun e he => ?_⟩
  rw [he]
  exact (malBound_le rateAExact_pos.le (by have := one_le_bExact; linarith) hx h3 hδ.le hδ1 hn1
    hn2 (hr _ (card_TIdx_le gl.get))).2.2

/-- **Independent coherent noise with late magic states, explicit `q₀ ≤ QHam.qUnivExact`** and
size `K V log (2 + V / δ) ^ 29` (`V = LateMagic.wordT`). -/
theorem threshold_word_inject_late_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ},
      0 ≤ q₀ → q₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (LateMagic.wlev gl r n).B.L : ℝ) ≤
          HilbertMB.MemTower.FProg.polyBound K 29 (wordT gl.get) δ ∧
        ∀ N : UNoise ((LateMagic.wlev gl r n).toI sigmaT) H q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (LateMagic.injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)
            n N.val h₀) (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_word_late_exact
  refine ⟨K, hK, fun H _ _ _ ι _ _ gl q₀ hq₀ hqT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl hδ
  refine ⟨r, n, hsz, fun Nz h₀ hh₀ => ?_⟩
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact (statDist_unoise_le_one
      (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) n Nz hh₀
      (FProg.isProbDist_wordLaw gl)).trans hδ1.le
  obtain ⟨hq1, haq, hN, he⟩ := hacc hδ1 hq₀ hqT
  rw [← adaptLaw_cmag]
  exact (statDist_unoise_le_exact (Λ := (wsched gl.get r).listing)
    (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)) ⟨rfl, rfl⟩ n hq₀
    Nz hq1 haq hN h₀ hh₀ _ rfl).trans (he _ rfl)

/-- Systematic over-rotations with late magic states at explicit `θ₀ ≤ QHam.qUnivExact`. -/
theorem threshold_word_rot_inject_late_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀),
      θ₀ ≤ qUnivExact → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (LateMagic.wlev gl r n).B.L : ℝ) ≤
          HilbertMB.MemTower.FProg.polyBound K 29 (wordT gl.get) δ ∧
        ∀ θ : ((LateMagic.wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (LateMagic.injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wsched gl.get r)
              n (UNoise.rot H (LateMagic.igood_wlev gl r n) hθ0 θ hθ).val h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨K, hK, h⟩ := threshold_word_inject_late_exact.{u}
  refine ⟨K, hK, fun H _ _ _ ι _ _ gl θ₀ hθ0 hθT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hθ0 hθT hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot H _ hθ0 θ hθ) h₀ hn₀⟩

end LateMagic

/-! ## Part 3: Adversarial local stochastic CP noise (`QHam.cpNoisy`, `QHam.cpNoisyPrep`) -/

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation CompilingMultiQubit
  CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower QCohU

/-- **Explicit adversarial local stochastic CP fault-rate threshold** (perfect raw `|T⟩`, noisy
first locations): `pCPExact = qUnivExact ^ 2 > 1 / (64 * 10 ^ 24)`. -/
noncomputable def pCPExact : ℝ := qUnivExact ^ 2

/-- **Explicit adversarial local stochastic CP fault-rate threshold with noisy preparations of all
raw magic states** (Gottesman Def. 14.1 + §13.4): `pCPPrepExact = qUnivExact ^ 2 / 2 >
1 / (128 * 10 ^ 24)`. -/
noncomputable def pCPPrepExact : ℝ := qUnivExact ^ 2 / 2

theorem pCPExact_pos : 0 < pCPExact := sq_pos_of_pos qUnivExact_pos

theorem pCPPrepExact_pos : 0 < pCPPrepExact := half_pos pCPExact_pos

theorem one_div_64e24_lt_pCPExact : (1 : ℝ) / (64 * 10 ^ 24) < pCPExact := by
  unfold pCPExact
  have h1 : (1 : ℝ) / (8 * 10 ^ 12) < qUnivExact := one_div_eight_trillion_lt_qUnivExact
  have h2 : ((1 : ℝ) / (8 * 10 ^ 12)) ^ 2 < qUnivExact ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have h3 : ((1 : ℝ) / (8 * 10 ^ 12)) ^ 2 = (1 : ℝ) / (64 * 10 ^ 24) := by norm_num
  linarith

theorem one_div_128e24_lt_pCPPrepExact : (1 : ℝ) / (128 * 10 ^ 24) < pCPPrepExact := by
  unfold pCPPrepExact
  have h := one_div_64e24_lt_pCPExact
  unfold pCPExact at h
  linarith

theorem sqrt_le_qUnivExact_of_le_pCPExact {p : ℝ} (hle : p ≤ pCPExact) :
    √p ≤ qUnivExact :=
  (Real.sqrt_le_sqrt hle).trans (by rw [pCPExact, Real.sqrt_sq qUnivExact_pos.le])

theorem sqrt_two_mul_le_qUnivExact_of_le_pCPPrepExact {p : ℝ} (hle : p ≤ pCPPrepExact) :
    √(2 * p) ≤ qUnivExact :=
  sqrt_le_qUnivExact_of_le_pCPExact (by unfold pCPPrepExact at hle; unfold pCPExact; linarith)

/-- Explicit exact-coefficient statistical distance bound for mixtures of CP realizations on the
scheduled tower (`rateAExact`, `bExact`). -/
theorem statDist_mixture_le_exact {Out Rm : Type} [Fintype Out] [DecidableEq Out]
    [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ}
    {Λ : Listing (compW A M (Fac.depth r))} {𝓜 : Type}
    [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜}
    (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {I : Type} [Fintype I] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {path : I → Finset (SMagic.lvn S n).B.L}
    (x : ∀ i, CPReal (SMagic.lvn S n) H (path i)) {p : ℝ} (hp : 0 ≤ p)
    (hT : ∀ T : Finset (SMagic.lvn S n).B.L, ∑ i with T ⊆ path i, w i ≤ p ^ #T)
    (h1 : √p ≤ 1) (h2 : rateAExact * √p ≤ 1 / 2)
    (hN : (Fintype.card (jlevelW S 0).B.L : ℝ) * (rateAExact * √p) ^ 2 ^ n ≤ 1) (e : ℝ)
    (he : e = malBound rateAExact bExact (Fintype.card (jlevelW S 0).B.L)
      (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n √p) :
    statDist (fun o => ∑ i, w i * (x i).out (isoM (jlevelW S n).ι *ᵥ tT) o)
      (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  have hj := SMagic.jgood_levelW S n
  have hg : IGood _ (SMagic.lvn S n) := hj.igood isDensity_sigmaT
  have hφ : ∑ y, ‖(isoM (jlevelW S n).ι *ᵥ tT) y‖ ^ 2 = 1 := sum_norm_isoM hj.inj isDensity_sigmaT
  obtain ⟨u, hu⟩ := exists_norm_eq H zero_le_one
  have h := statDist_of_isFFFaultFamily_exact hS n (isFFFaultFamily_mixFam hg hw x hφ hu hp hT)
    (Real.sqrt_nonneg p) h1 h2 hN u hu.le (fun g hc => norm_sum_ffFam_mixFam hg hw hw1 x hφ hu hc)
    e he
  exact le_of_eq_of_le (congrArg (fun d => statDist d _)
    (funext fun o => (outDistQ_sum_ffFam_mixFam hg hw x _ hu o).symm)) h

/-- **Explicit exact-coefficient bound for adversarial local stochastic quantum operations on
`QHam.cpNoisy`** (Definition 14.1, removing the existential constants from
`QHam.exists_statDist_cpNoisy_le`). -/
theorem statDist_cpNoisy_le_exact {Out Rm : Type} [Fintype Out] [DecidableEq Out]
    [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ}
    {Λ : Listing (compW A M (Fac.depth r))} {𝓜 : Type}
    [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜}
    (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {I : Type*} [Fintype I]
    (ν : AdvNoise (cpNoisy hS n H) I) {p : ℝ} (hp : 0 ≤ p) (hr : ∀ l, ν.rate l ≤ p)
    (h1 : √p ≤ 1) (h2 : rateAExact * √p ≤ 1 / 2)
    (hN : (Fintype.card (jlevelW S 0).B.L : ℝ) * (rateAExact * √p) ^ 2 ^ n ≤ 1) (e : ℝ)
    (he : e = malBound rateAExact bExact (Fintype.card (jlevelW S 0).B.L)
      (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n √p) :
    statDist ν.out (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  let c := (Fintype.equivFin I).symm
  have h := statDist_mixture_le_exact hS n (w := fun i => ν.w (c i)) (fun i => ν.w_nonneg _)
    ((c.sum_comp ν.w).trans ν.w_sum) (fun i => ν.real (c i)) hp (fun T => by
      rw [sum_filter]
      refine ((c.sum_comp fun i => if T ⊆ ν.path i then ν.w i else 0).trans
        (sum_filter _ _).symm).trans_le ((ν.sum_superset_le T).trans ?_)
      rw [← prod_const]
      exact prod_le_prod₀ (fun l _ => ν.rate_nonneg l) fun l _ => hr l) h1 h2 hN e he
  exact le_of_eq_of_le (congrArg (fun d => statDist d _)
    (funext fun o => (c.sum_comp fun i => ν.w i * (cpNoisy hS n H).out (ν.real i) o).symm)) h

/-- **Explicit closed-form threshold with size `quadBound K 29` for Clifford + `T` words under
adversarial local stochastic quantum operations** (`QHam.cpNoisy`, `0 ≤ p ≤ pCPExact`, including
every `p ≤ 1 / (64 * 10 ^ 24)`). -/
theorem threshold_word_cpNoisy_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {p : ℝ},
      0 ≤ p → p ≤ pCPExact → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) δ ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
          {I : Type} [Fintype I]
          (ν : AdvNoise (cpNoisy (Λ := .self _)
            (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ⟨rfl, rfl⟩ n H) I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_word_le_exact
  refine ⟨K, hK, fun {ι} _ _ gl p hp hpT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl hδ
  refine ⟨r, n, hsz, fun H _ _ _ I _ ν hν => ?_⟩
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact (statDist_le_one ν.isProbDist_out (FProg.isProbDist_wordLaw gl)).trans hδ1.le
  obtain ⟨h1, h2, hN, he⟩ := hacc hδ1 (Real.sqrt_nonneg p) (sqrt_le_qUnivExact_of_le_pCPExact hpT)
  rw [← adaptLaw_cmag]
  exact (statDist_cpNoisy_le_exact (Λ := .self _)
    (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ⟨rfl, rfl⟩ n ν hp hν h1 h2 hN
    _ rfl).trans he

/-- **Explicit closed-form threshold with size `quadBound K 29` for Clifford + `T` words under
adversarial local stochastic quantum operations WITH noisy raw magic-state preparation**
(`QHam.cpNoisyPrep`, `0 ≤ p ≤ pCPPrepExact`, including every `p ≤ 1 / (128 * 10 ^ 24)`). -/
theorem threshold_word_cpNoisyPrep_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {p : ℝ},
      0 ≤ p → p ≤ pCPPrepExact → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) δ ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
          {I : Type} [Fintype I]
          (ν : AdvNoise (cpNoisyPrep (Λ := .self _)
            (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ⟨rfl, rfl⟩ n H) I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨K, hK, h⟩ := threshold_word_cpNoisy_exact.{u}
  refine ⟨K, hK, fun {ι} _ _ gl p hp hpT δ hδ => ?_⟩
  have h2p : 2 * p ≤ pCPExact := by unfold pCPPrepExact at hpT; unfold pCPExact; linarith
  obtain ⟨r, n, hsz, hN⟩ := h gl (by linarith) h2p hδ
  refine ⟨r, n, hsz, fun H _ _ _ I _ ν hν => ?_⟩
  obtain ⟨ν', hout, hν'⟩ := exists_cpNoisy_of_prep (Λ := .self _)
    (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ⟨rfl, rfl⟩ n ν hp hν
  exact hout ▸ hN H ν' hν'

section GateSetCPExact

variable {G : Type} {νg : G → Type} [∀ g, Fintype (νg g)] [∀ g, DecidableEq (νg g)]

/-- **Explicit closed-form threshold with size `quadBound K 37` for circuits over any finite gate
set under adversarial local stochastic quantum operations with noisy raw-state preparation**
(`0 ≤ p ≤ pCPPrepExact`). -/
theorem threshold_gateSet_cpNoisyPrep_exact [Finite G] [∀ g, Nonempty (νg g)]
    (U : ∀ g, Matrix.unitaryGroup (νg g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, νg g ↪ ι))
      {p : ℝ}, 0 ≤ p → p ≤ pCPPrepExact → ∀ {δ : ℝ}, 0 < δ →
      ∃ (gl : List (RGate ι)) (r n : ℕ),
      (Fintype.card (wlev gl r n).B.L : ℝ) ≤
        quadBound K 37 (c.length + 2 * Fintype.card ι) δ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
        {I : Type} [Fintype I]
        (ν : AdvNoise (cpNoisyPrep (Λ := .self _)
          (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ⟨rfl, rfl⟩ n H) I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨K₁, hK₁, h⟩ := threshold_word_cpNoisyPrep_exact.{u}
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  obtain ⟨K, hK, hcomp⟩ := quadBound_comp hK₁ hK₂
  refine ⟨K, hK, fun {ι} _ _ c p hp hpT δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, n, hsz, hN⟩ := h gl hp hpT (half_pos hδ)
  refine ⟨gl, r, n, hsz.trans (hcomp c.length gl.length (Fintype.card ι) hδ hlen),
    fun H _ _ _ I _ ν hν => ?_⟩
  have h1 := hN H ν hν
  linarith [statDist_triangle ν.out (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSetCPExact

end QHam

/-! ## Part 4: Slow measurements in parallel circuits (`SlowMeas`, Gottesman §15.3.2) -/

namespace SlowMeas

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation CompilingMultiQubit
  CompilingBudget SolovayKitaev CompilingEmbedded QHam HilbertMB.MemTower QCohU LateMagic

/-- **Explicit closed-form threshold for circuits with slow measurements under adversarial quantum
operations, along any schedule** (`0 ≤ p ≤ QHam.pCPPrepExact`, independent of delay `d` and
schedule `Ts`, removing the existential threshold of `SlowMeas.threshold_magic_cp`). -/
theorem threshold_magic_cp_exact {Out Rm : Type} [Fintype Out] [DecidableEq Out]
    [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm) {p : ℝ}
    (hp : 0 ≤ p) (hpT : p ≤ pCPPrepExact) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, ∀ (Ts : FeedForwardSchedule (DistillTower.compW A M (Fac.depth r))) (d : ℕ),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSlowLevel (slowReg A M (Fac.depth r) Ts) n d ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
          {I : Type} [Fintype I]
          (ν : AdvNoise (cpNoisyPrep (isLeafReg_slowReg A M (Fac.depth r) Ts) n H) I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (A.adaptLaw (embed M.ι sigmaT)) ≤ δ := by
  have hlt : √(2 * p) ≤ qUnivExact := sqrt_two_mul_le_qUnivExact_of_le_pCPPrepExact hpT
  obtain ⟨h1, h2, h3⟩ := rates_of_le_qUnivExact (Real.sqrt_nonneg _) hlt
  obtain ⟨r, hr⟩ := exists_rounds_forall_level rateAExact_pos.le
    (by have := one_le_bExact; linarith) (Real.sqrt_nonneg _) h2 h3 hδ (Fintype.card Rm)
  refine ⟨r, fun Ts d => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hr (Fintype.card (jlevelW (slowReg A M (Fac.depth r) Ts) 0).B.L)
    (Fintype.card (DistillTower.comp A M (Fac.depth r)).C.L)
  refine ⟨max n₀ d, fun n hn => ⟨isSlowLevel_slowReg A M _ Ts ((le_max_right _ _).trans hn), ?_⟩⟩
  intro H _ _ _ I _ ν hν
  obtain ⟨hN, -, -, he⟩ := hn₀ n ((le_max_left _ _).trans hn)
  obtain ⟨ν', h, hν'⟩ := exists_cpNoisy_of_prep _ n ν hp hν
  exact h ▸ (statDist_cpNoisy_le_exact (isLeafReg_slowReg A M (Fac.depth r) Ts) n ν'
    (by positivity) hν' h1 h2 hN _ rfl).trans he

/-- **Explicit closed-form threshold for circuits with slow measurements under independent coherent
noise, along any schedule** (`0 ≤ q ≤ QHam.qUnivExact`, independent of delay `d` and schedule
`Ts`). -/
theorem threshold_magic_unoise_exact {Out Rm : Type} [Fintype Out] [DecidableEq Out]
    [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm) {q : ℝ}
    (hq : 0 ≤ q) (hqT : q ≤ qUnivExact) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, ∀ (Ts : FeedForwardSchedule (DistillTower.compW A M (Fac.depth r))) (d : ℕ),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSlowLevel (slowReg A M (Fac.depth r) Ts) n d ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
          (N : UNoise (SMagic.lvn (slowReg A M (Fac.depth r) Ts) n) H q) (h₀ : H), ‖h₀‖ = 1 →
          statDist (LateMagic.injLaw A M (Fac.depth r) (Ts.scale 2 two_pos) n N.val h₀)
            (A.adaptLaw (embed M.ι sigmaT)) ≤ δ := by
  obtain ⟨h1, h2, h3⟩ := rates_of_le_qUnivExact hq hqT
  obtain ⟨r, hr⟩ := exists_rounds_forall_level rateAExact_pos.le
    (by have := one_le_bExact; linarith) hq h2 h3 hδ (Fintype.card Rm)
  refine ⟨r, fun Ts d => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hr (Fintype.card (jlevelW (slowReg A M (Fac.depth r) Ts) 0).B.L)
    (Fintype.card (DistillTower.comp A M (Fac.depth r)).C.L)
  refine ⟨max n₀ d, fun n hn => ⟨isSlowLevel_slowReg A M _ Ts ((le_max_right _ _).trans hn), ?_⟩⟩
  intro H _ _ _ N h₀ hh₀
  obtain ⟨hN, -, -, he⟩ := hn₀ n ((le_max_left _ _).trans hn)
  exact (statDist_unoise_le_exact (isLeafReg_slowReg A M (Fac.depth r) Ts) n hq N h1 h2 hN h₀ hh₀
    _ rfl).trans he

/-- Slow measurements on Clifford + `T` words under adversarial CP noise + noisy raw preparations,
explicit `0 ≤ p ≤ QHam.pCPPrepExact`. -/
theorem slow_word_threshold_cp_exact {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι))
    {p : ℝ} (hp : 0 ≤ p) (hlt : p ≤ pCPPrepExact) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ,
      ∀ (Ts : FeedForwardSchedule (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)))
        (d : ℕ),
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        IsSlowLevel (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n d ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
          {I : Type} [Fintype I] (ν : AdvNoise (cpNoisyPrep
            (isLeafReg_slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n H) I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.wordLaw gl) ≤ δ := by
  have h' := threshold_magic_cp_exact.{u} (ccirc gl.get) (cmag gl.get) hp hlt hδ
  rwa [adaptLaw_cmag] at h'

/-- Slow measurements on Clifford + `T` words under independent coherent noise, explicit
`0 ≤ q ≤ QHam.qUnivExact`. -/
theorem slow_word_threshold_unoise_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (gl : List (RGate ι)) {q : ℝ} (hq : 0 ≤ q) (hlt : q ≤ qUnivExact) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ,
      ∀ (Ts : FeedForwardSchedule (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)))
        (d : ℕ),
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        IsSlowLevel (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n d ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
          (N : UNoise (SMagic.lvn
            (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n) H q) (h₀ : H),
          ‖h₀‖ = 1 → statDist (LateMagic.injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r)
            (Ts.scale 2 two_pos) n N.val h₀) (FProg.wordLaw gl) ≤ δ := by
  have h' := threshold_magic_unoise_exact.{u} (ccirc gl.get) (cmag gl.get) hq hlt hδ
  rwa [adaptLaw_cmag] at h'

/-- Parallel-schedule slow measurements on Clifford + `T` words under adversarial CP noise + noisy
raw preparations, explicit `0 ≤ p ≤ QHam.pCPPrepExact`. -/
theorem slow_word_threshold_parallel_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (gl : List (RGate ι)) {p : ℝ} (hp : 0 ≤ p) (hlt : p ≤ pCPPrepExact) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ) :
    ∃ r n : ℕ,
      IsSlowLevel (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r)
        (compSched _ _ _ (wordDepthSched gl.get))) n d ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
        {I : Type} [Fintype I] (ν : AdvNoise (cpNoisyPrep
          (isLeafReg_slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r)
            (compSched _ _ _ (wordDepthSched gl.get))) n H) I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨r, hr⟩ := slow_word_threshold_cp_exact.{u} gl hp hlt hδ
  obtain ⟨n₀, hn₀⟩ := hr (compSched _ _ _ (wordDepthSched gl.get)) d
  exact ⟨r, n₀, hn₀ n₀ le_rfl⟩

section GateSetSlowExact

variable {G : Type} {μ : G → Type} [∀ g, Fintype (μ g)] [∀ g, DecidableEq (μ g)]

/-- Slow measurements on circuits over any finite gate set under adversarial CP noise + noisy raw
preparations, explicit `0 ≤ p ≤ QHam.pCPPrepExact`. -/
theorem slow_gateSet_threshold_cp_exact [Finite G] [∀ g, Nonempty (μ g)]
    (U : ∀ g, Matrix.unitaryGroup (μ g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, μ g ↪ ι))
      {p : ℝ}, 0 ≤ p → p ≤ pCPPrepExact → ∀ {δ : ℝ}, 0 < δ → ∃ gl : List (RGate ι),
      (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧ ∃ r : ℕ,
      ∀ (Ts : FeedForwardSchedule (DistillTower.compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)))
        (d : ℕ),
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        IsSlowLevel (slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n d ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
          {I : Type} [Fintype I] (ν : AdvNoise (cpNoisyPrep
            (isLeafReg_slowReg (ccirc gl.get) (cmag gl.get) (Fac.depth r) Ts) n H) I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c p hp hlt δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, hr⟩ := slow_word_threshold_cp_exact.{u} gl hp hlt (half_pos hδ)
  refine ⟨gl, hlen, r, fun Ts d => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hr Ts d
  refine ⟨n₀, fun n hn => ⟨(hn₀ n hn).1, fun H _ _ _ I _ ν hν => ?_⟩⟩
  have h1 := (hn₀ n hn).2 H ν hν
  linarith [statDist_triangle ν.out (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSetSlowExact

end SlowMeas
