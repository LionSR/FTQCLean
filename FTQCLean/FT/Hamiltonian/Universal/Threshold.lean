/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.RwFactor
import FTQCLean.FT.Hamiltonian.Universal.Family
import FTQCLean.FT.Hamiltonian.MagicTower.WordLevel
import FTQCLean.FT.Universal.GateSet

/-!
# The threshold theorem for families of fault-path operators of universal circuits

Theorem 15.5 (p. 309) in the form given by Lemma 15.7 (p. 312): the hypothesis is a locally
bounded family of fault-path operators (eqs. (15.59)-(15.61)), not a Hamiltonian. This file treats
universal circuits: words of Clifford gates and `T`, `T†` on the register `|0…0⟩`, and circuits
over an arbitrary finite set of unitary gates. The non-Clifford gates consume magic states, which
are injected at every level of the tower and distilled by factories inside the circuit, with
Clifford corrections that depend on the record. The simulation is `QHam.wlev`, the level `n` of
the tower of the word with `r` rounds of distillation; its schedule is constructed and its waiting
steps are locations. The families are those of `QHam.IsFFFaultFamily`.

`FTQCLean.FT.Hamiltonian.Coherent.Levels157Threshold` is the same for Clifford circuits.

## Main statements

* `QHam.exists_level_statDist_word_of_isFFFaultFamily`: **the threshold theorem for words of
  Clifford and `T` gates.**
* `QHam.exists_level_statDist_gateSet_of_isFFFaultFamily`: **the threshold theorem for circuits over
  a finite gate set.**

Restricted relative to the book: the gadgets of the Steane code; the raw magic states are perfect
`|T⟩` on the input qubits of the encoders at the physical level, whose first locations are
locations of the circuit; the controller is noiseless and instantaneous; the threshold is not given
in closed form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3: Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312), eqs. (15.91)-(15.104);
Sections 13.2, 13.4 and 13.5 for magic states; Section 15.1.1 for the compilation.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

universe u

/-- **The threshold theorem for families of fault-path operators, for words of Clifford and `T`
gates, with the schedule constructed** (Gottesman, Theorem 15.5, p. 309, in the form given by
Lemma 15.7, p. 312). There is a threshold `p_T > 0` with the following property. Take any word `gl`
of Clifford gates and `T`, `T†` on the register `|0…0⟩`, any rate `p < p_T` and any `ε > 0`. Then
there are a number `r` of rounds of distillation and a level `n₀` such that at every level
`n ≥ n₀` of the scheduled tower of the word with `r` rounds, for all spaces `H₀` and `H` of initial
and final states of the bath and every locally bounded family of fault-path operators with
feed-forward of the rate `p` from perfect raw `|T⟩` states, the outcome distribution is within
statistical distance `ε` of the output distribution of the word, from every initial state of the
bath at which the total operators are normalized. No Hamiltonian is assumed.

Restricted relative to the book: the gadgets of the Steane code; the raw magic states are perfect
at the physical level, their first locations (a wait and the encoders) being locations of the
circuit; the controller of the corrections is noiseless and instantaneous. -/
theorem exists_level_statDist_word_of_isFFFaultFamily : ∃ pT : ℝ, 0 < pT ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {p : ℝ}, 0 ≤ p → p < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n₀ : ℕ, ∀ n ≥ n₀,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] (H : Type u)
          [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (W : ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L → Bool) →
            Finset (wlev gl r n).B.L →
              H₀ →L[ℂ] StateSp (Cfg (wlev gl r n).B.L (wlev gl r n).B.Q) H),
          IsFFFaultFamily ((wlev gl r n).toI sigmaT) (isoM (wlev gl r n).ι *ᵥ tT) W
            (fun _ => p) →
          ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
            (∀ g, IsCausalMap (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) g →
              ‖(∑ Φ, ffFam ((wlev gl r n).toI sigmaT) g W Φ) h₀‖ = 1) →
            statDist (outDistQ (fun q =>
                (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.readout
                  (((wlev gl r n).toI sigmaT).dec (regRec (wlev gl r n).B.prog q.1)))
                ((∑ Φ, ffFam ((wlev gl r n).toI sigmaT) id W Φ) h₀))
              (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
                ε := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_of_isFFFaultFamily.{u}
  refine ⟨1 / (6720 * a * b), by positivity, fun {ι} _ _ gl p hp0 hpT δ hδ => ?_⟩
  obtain ⟨r, n₀, h⟩ := exists_rounds_level_word ha hb hp0 hpT hδ gl
  refine ⟨r, n₀, fun n hnn => ?_⟩
  obtain ⟨hs, hp1, hap, hN, -, -, he⟩ := h n hnn
  refine ⟨hs, ?_⟩
  intro H₀ _ _ H _ _ W hW h₀ hh₀ hn
  rw [← adaptLaw_ccirc_word]
  exact (hab (Λ := .self _) (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ⟨rfl, rfl⟩
    n hW hp0 hp1 hap hN h₀ hh₀ hn _ rfl).trans he

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **The threshold theorem for families of fault-path operators, for circuits over a finite gate
set** (Gottesman, Theorem 15.5, p. 309, in the form given by Lemma 15.7, p. 312, with
Section 15.1.1). There is a threshold `p_T > 0`, and for every finite set `U` of unitary gates, each
on at least one qubit, a constant `K`, with the following property. Take any circuit `c` of gates of
the set on the register `|0…0⟩`, any rate `p < p_T` and any `ε > 0`. Then there are a Clifford + `T`
word `gl` of at most `K T log (2 + 2 T / ε) ^ 4` gates, `T` the number of gates of `c`, a number `r`
of rounds of distillation and a level `n₀` such that at every level `n ≥ n₀` of the scheduled tower
of the word every locally bounded family of fault-path operators with feed-forward of the rate `p`
gives an outcome distribution within statistical distance `ε` of the measurement distribution of
`c`, from every initial state of the bath at which the total operators are normalized. The gate set
need not be universal, and the threshold does not depend on it.

Restricted relative to the book as `QHam.exists_level_statDist_word_of_isFFFaultFamily`. -/
theorem exists_level_statDist_gateSet_of_isFFFaultFamily : ∃ pT : ℝ, 0 < pT ∧
    ∀ [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {p : ℝ}, 0 ≤ p → p < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n₀ : ℕ, ∀ n ≥ n₀,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] (H : Type u)
          [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (W : ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L → Bool) →
            Finset (wlev gl r n).B.L →
              H₀ →L[ℂ] StateSp (Cfg (wlev gl r n).B.L (wlev gl r n).B.Q) H),
          IsFFFaultFamily ((wlev gl r n).toI sigmaT) (isoM (wlev gl r n).ι *ᵥ tT) W
            (fun _ => p) →
          ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
            (∀ g, IsCausalMap (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) g →
              ‖(∑ Φ, ffFam ((wlev gl r n).toI sigmaT) g W Φ) h₀‖ = 1) →
            statDist (outDistQ (fun q =>
                (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.readout
                  (((wlev gl r n).toI sigmaT).dec (regRec (wlev gl r n).B.prog q.1)))
                ((∑ Φ, ffFam ((wlev gl r n).toI sigmaT) id W Φ) h₀))
              (FProg.gateSetLaw U c) ≤ ε := by
  obtain ⟨pT, hpT, h⟩ := exists_level_statDist_word_of_isFFFaultFamily.{u}
  refine ⟨pT, hpT, fun U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c p hp0 hp ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n₀, hS⟩ := h gl hp0 hp (half_pos hε)
  refine ⟨gl, hlen, r, n₀, fun n hn => ⟨(hS n hn).1, ?_⟩⟩
  intro H₀ _ _ H _ _ W hW h₀ hh₀ hnorm
  have h1 := (hS n hn).2 H₀ H W hW h₀ hh₀ hnorm
  exact (statDist_triangle _ _ _).trans ((add_le_add h1 hgl).trans (add_halves ε).le)

end GateSet

end QHam
