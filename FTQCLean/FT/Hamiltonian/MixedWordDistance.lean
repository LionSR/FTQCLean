/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCLean.FT.Hamiltonian.MixedThreshold

/-!
# Theorem 15.5 for Clifford + `T` words with the statistical distance and a mixed bath

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308), for words of
Clifford and `T` gates, with the statistical distance as the measure of the error and any mixed
initial state of the bath: `QHam.thm155WordDistance_mixed`. It follows from the form with a unit
vector of the bath, `QHam.thm155WordDistance_rw`, by convexity of the statistical distance
(`QHam.FFSimulates.mixed`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309).
-/

open Matrix

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

universe u

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance and a mixed
initial state of the bath** (Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2,
p. 308). There is a threshold `pT > 0` such that for every bath `H`, every word `gl` on the
register `|0…0⟩`, every coupling strength `η < pT` and every `ε > 0`, some level `n` of the
scheduled tower of the word with `r` rounds of distillation, of the size stated, has the
following property: for every continuous self-adjoint Hamiltonian of the bath and every
continuous self-adjoint coupling of each qubit to the bath of norm at most `η`, there is a
Hamiltonian model with feed-forward of the level with its constructed schedule in which, from
every mixed state of the bath, the outcome distribution is within statistical distance `ε` of
the output distribution of the word.

Restrictions with respect to the book's statement: those of `QHam.thm155WordDistance_rw` except the
pure initial state of the bath (exact Clifford + `T` words with perfect raw magic states;
coupling of a qubit from its first to its last location; `r` and `n` not in closed form, with a
size bound quadratic in the size of the circuit; noiseless instantaneous controller; bounded
continuous Hamiltonians). -/
theorem thm155WordDistance_mixed : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155WordDistance_rw.{u}
  refine ⟨pT, hpT, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

end QHam
