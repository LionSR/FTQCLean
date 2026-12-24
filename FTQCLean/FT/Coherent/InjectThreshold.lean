/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.UnitaryThreshold
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCLean.FT.Coherent.InjectGlue

/-!
# The threshold for independent coherent noise with magic states injected inside the tower

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 (2026 draft;
Section 15.4.1 of the earlier numbering), eqs. (15.31)-(15.38): the threshold theorem for
independent coherent errors, whose faults add in amplitude. Here the raw magic states are
physical qubits in `|T⟩` at the leaves of the distillation factories; each is present from its
first location, a wait followed by its encoders, and these locations are noisy like all others.
No state enters the tower encoded noiselessly: this removes the restriction `encRaw` of
`FTQCLean.FT.Coherent.UnitaryThreshold`.

The level is the scheduled tower of the Hamiltonian route (`QHam.wlev`), and the bound is
`QHam.exists_statDist_of_isFFFaultFamily` for the fault-path operators of the coherent noise
(`QFF.FFNoise.fam`) in place of those of the Hamiltonian model.

## Main definitions

* `QCohU.injLaw`: the outcome distribution of a level of the scheduled tower of a composite
  circuit, from perfect raw `|T⟩` states.

## Main statements

* `QCohU.exists_statDist_unoise_le`, `QCohU.exists_statDist_inject_le`: the statistical distance
  at every number of rounds and every level.
* `QCohU.threshold_word_inject`, `QCohU.threshold_word_rot_inject`,
  `QCohU.threshold_gateSet_inject`: Clifford + `T` words, the book's example of over-rotations,
  and circuits over a finite gate set.

## Restrictions

* Pure locations in the amplitude form (15.33) (`QCohU.UNoise`).
* The threshold is not given in closed form, and the size of the level is that of the scheduled
  tower (quadratic in the size of the circuit with its factories at the level `0`), not
  polylogarithmic.
* A noiseless classical controller.
-/

open Matrix Finset

namespace QCohU

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation QHam
  HilbertMB.MemTower

universe u

/-! ### The outcome distribution and the statistical distance -/

section Law

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The outcome distribution of the level `n` of the scheduled tower** of the consumer `A` fed
by the factories `F`, under the coherent noise `N`, from perfect raw `|T⟩` states on the leaves
of the factories (physical qubits, not encoded) and the bath state `h₀`: the Born law of the
final state of computer and bath, read out by the decoded logical record. -/
noncomputable def injLaw (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) (n : ℕ) {q : ℝ}
    (N : FFNoise (lvn A M F n) H q) (h₀ : H) : Out → ℝ :=
  outDistQ (fun p => (compW A M F).C.readout
      ((lvn A M F n).dec (regRec (lvn A M F n).B.prog p.1)))
    (N.evolution (vec 0 (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) h₀))

end Law

/-- **Independent coherent noise on the scheduled tower with distillation factories, at every
number of rounds and every level.** There are constants `a, b ≥ 1` with the following property.
Take a circuit `A` consuming magic states, each fed by a factory of `r` rounds, the composite
circuit with its locations in any order (`QHam.Listing`), a magic register consisting of its
leaves, and an independent coherent noise of amplitude `q` on the level `n` of the scheduled tower,
with `q ≤ 1`, `a q ≤ 1` and `N₀ (a q) ^ (2 ^ n) ≤ 1`. Start from perfect raw magic states on the
leaves and a normalized bath state. Then the distribution of the outcomes is within statistical
distance `e (2 + 2 e)` of the law of `A` on perfect magic states, where
`e = (1 + c) ^ N (1 + malCost r ω) ^ K - 1` (`QHam.malBound`), `c = N₀ (a q) ^ (2 ^ n)`,
`ω = b (2 q + c)`. -/
theorem exists_statDist_unoise_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
      {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜},
      IsLeafReg A M (Fac.depth r) S → ∀ (n : ℕ) {H : Type u} [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [Nontrivial H] {q : ℝ} (hq : 0 ≤ q) (N : UNoise (SMagic.lvn S n) q),
        q ≤ 1 → a * q ≤ 1 → (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * q) ^ 2 ^ n ≤ 1 →
        ∀ h₀ : H, ‖h₀‖ = 1 → ∀ e : ℝ, e = malBound a b (Fintype.card (jlevelW S 0).B.L)
            (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n q →
          statDist (outDistQ (fun p => (relist (compW A M (Fac.depth r)) Λ).C.readout
              ((SMagic.lvn S n).dec (regRec (SMagic.lvn S n).B.prog p.1)))
              ((N.toFFNoise H hq ((SMagic.jgood_levelW S n).igood isDensity_sigmaT)).evolution
                (vec 0 (isoM (jlevelW S n).ι *ᵥ tT) h₀)))
            (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_of_isFFFaultFamily.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out Rm _ _ _ _ A M r Λ 𝓜 _ S hS n H _ _ _ q hq N hq1 haq hN h₀ hh₀ e he
  have hj := SMagic.jgood_levelW S n
  have hg : IGood _ (SMagic.lvn S n) := hj.igood isDensity_sigmaT
  set Nf := N.toFFNoise H hq hg
  have h := hab hS n (Nf.isFFFaultFamily_fam hg (fun κ => N.toQNoise_bathIndep H hq κ)
    (sum_norm_isoM hj.inj isDensity_sigmaT)) hq hq1 haq hN h₀ hh₀.le (fun g hc =>
      ((congrArg norm (Nf.sum_ffFam_fam hg _ hc h₀)).trans ((Nf.withCtrl g hc).norm_evolution
        (igood_withCtrl hg hc) (fun κ => N.toQNoise_isIsometric H hq (g κ))
        (QRead.vec_zero_clearOff _ _))).trans
          ((norm_vec_isoM hj.inj isDensity_sigmaT h₀).trans hh₀)) e he
  exact le_of_eq_of_le (congrArg (fun v => statDist (outDistQ _ v) _)
    (Nf.sum_ffFam_fam hg _ isCausalMap_id h₀).symm) h

/-- **Independent coherent noise on the scheduled tower with distillation factories, at every
number of rounds and every level**: `QCohU.exists_statDist_unoise_le` for the composite circuit in
its own order. -/
theorem exists_statDist_inject_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [Nontrivial H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {q : ℝ} (hq : 0 ≤ q)
      (N : UNoise (lvn A M (Fac.depth r) n) q), q ≤ 1 → a * q ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) * (a * q) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (injLaw A M (Fac.depth r) n
            (N.toFFNoise H hq ((jgood_levelW _ n).igood isDensity_sigmaT)) h₀)
          (A.adaptLaw (embed M.ι sigmaT)) ≤
          distBound a b A M r n q * (2 + 2 * distBound a b A M r n q) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_unoise_le.{u}
  exact ⟨a, b, ha, hb, fun A M r n q hq N h1 h2 hN h₀ hh₀ =>
    hab (Λ := .self _) (S := compMagic A M (Fac.depth r)) ⟨rfl, rfl⟩ n hq N h1 h2 hN h₀ hh₀ _ rfl⟩

/-! ### Clifford + `T` words -/

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The invariants of the level `n` of the scheduled tower of a word on perfect raw `|T⟩`
states. -/
theorem igood_wlev (gl : List (RGate ι)) (r n : ℕ) :
    IGood (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ((wlev gl r n).toI sigmaT) :=
  (jgood_levelW _ n).igood isDensity_sigmaT

end Word

/-- **The threshold for independent coherent noise, Clifford + `T` words, with the magic states
injected inside the tower** (Section 15.8.2). There is a threshold `qT > 0` with the following
property. Take any bath `H`, any word `gl` of Clifford gates and `T`, `T†` on the register
`|0…0⟩`, any amplitude `q₀ < qT` and any `δ > 0`. Then there are a number `r` of rounds of
distillation and a level `n` of the scheduled tower of the word, of the size stated, such that
under every independent coherent noise of amplitude `q₀` on the level (`QCohU.UNoise`), from
perfect raw `|T⟩` states on the leaves of the factories and every normalized state of the bath,
the outcome distribution is within statistical distance `δ` of the measurement distribution of
the word. The raw magic states are physical qubits, each present from a wait location followed
by its encoders; these locations are noisy, so a faulty preparation of the raw states is the
noise of their first location. -/
theorem threshold_word_inject : ∃ qT : ℝ, 0 < qT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ} (hq₀ : 0 ≤ q₀),
      q₀ < qT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_inject_le.{u}
  refine ⟨1 / (6720 * a * b), by positivity, fun H _ _ _ ι _ _ gl q₀ hq₀ hqT δ hδ => ?_⟩
  obtain ⟨r, n, h⟩ := exists_rounds_level_word ha hb hq₀ hqT hδ gl
  obtain ⟨hs, hq1, haq, hN, -, -, he⟩ := h n le_rfl
  refine ⟨r, n, hs, fun Nz h₀ hh₀ => ?_⟩
  rw [← adaptLaw_cmag]
  exact (hab (ccirc gl.get) (cmag gl.get) r n hq₀ Nz hq1 haq hN h₀ hh₀).trans he

/-- **The book's example with the magic states injected inside the tower** (Section 15.8.2,
systematic over-rotations): there is `θT > 0` such that for every word, every `θ₀ < θT` and
every `δ > 0`, some level of the scheduled tower of the word, with every location `l` followed
by `exp (-i θ_l Z)` on its first qubit, `|θ_l| ≤ θ₀`, the first locations of the raw magic
states included, gives the measurement distribution of the word within `δ`. -/
theorem threshold_word_rot_inject : ∃ θT : ℝ, 0 < θT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀),
      θ₀ < θT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ θ : ((wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              ((UNoise.rot θ hθ).toFFNoise H hθ0 (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨qT, hqT, h⟩ := threshold_word_inject.{u}
  refine ⟨qT, hqT, fun H _ _ _ ι _ _ gl θ₀ hθ0 hθ₀ δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hθ0 hθ₀ hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot θ hθ) h₀ hn₀⟩

/-! ### Circuits over a finite gate set -/

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **The threshold for independent coherent noise in quantum circuits, with the magic states
injected inside the tower** (Section 15.8.2 with Section 15.1.1). There is a threshold
`qT > 0`, and for every finite gate set `U` a constant `K`, such that every circuit `c` of
gates of the set, every amplitude `q₀ < qT` and every `δ > 0` have a Clifford + `T` word of at
most `K n log (2 + 2 n / δ) ^ 4` gates (`n` the number of gates of `c`), a number `r` of rounds
of distillation and a level `n'` of the scheduled tower of the word, of the size stated, whose
outcome distribution under every independent coherent noise of amplitude `q₀`, from perfect raw
`|T⟩` states on the leaves of the factories, is within `δ` of that of `c` on `|0…0⟩`. -/
theorem threshold_gateSet_inject : ∃ qT : ℝ, 0 < qT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {q₀ : ℝ} (hq₀ : 0 ≤ q₀), q₀ < qT → ∀ {δ : ℝ}, 0 < δ → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨qT, hqT, h⟩ := threshold_word_inject.{u}
  refine ⟨qT, hqT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c q₀ hq₀ hlt δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, n, hsz, hN⟩ := h H gl hq₀ hlt (half_pos hδ)
  refine ⟨gl, hlen, r, n, hsz, fun N h₀ hn₀ => ?_⟩
  have h1 := hN N h₀ hn₀
  linarith [statDist_triangle (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
    (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀) (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSet

end QCohU
