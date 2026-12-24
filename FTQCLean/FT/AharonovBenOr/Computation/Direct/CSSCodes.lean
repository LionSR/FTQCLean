/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Golay
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.CSSCode
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.CSSExchange
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ShieldedCode

/-!
# The CSS codes are computation codes of spread one

Let `C` be a punctured self-dual binary code whose weights are divisible by four, as in Section 4.3
of Aharonov and Ben-Or. If its distance is at least `2q + 1`, then the CSS code of `C⊥ ⊆ C` is a
computation code in the sense of their Definition 20, for `q` errors and with spread one, over a
finite universal set of gates on five qubits.

The spread is bounded for all faults together, as in `Spread`. The procedures are not those of the
paper: each of them is protected by a concatenated Golay code that is used only inside the
procedure.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.CSSBase

open Target CSSMachine PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Copy the letter of one site coherently to all sites of a block. -/
def cssFan (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Script cssAlphabet one (positionsOf I) :=
  (PolynomialBase.spreadLetter 2 I).adjoin.net

theorem cssFan_timed : (cssFan I).Timed := (PolynomialBase.spreadLetter 2 I).adjoin.timed

/-- Without faults `cssFan` sends the bit `a` to `|a, a, …, a⟩` coherently. -/
theorem cssFan_performs : Performs (cssFan I) (1 : Act (fieldPorts 2) one one)
    (Code.repeat (fieldPorts 2) (positionsOf I)) := by
  have : Nonempty (positionsOf I) := inferInstanceAs (Nonempty I)
  refine exact_channel (cssFan I).ideal_tp (by simp) (PolynomialBase.repeat_gram _ _) fun i =>
    Submodule.mem_span_singleton.mpr ?_
  obtain ⟨z, hz⟩ := PolynomialBase.spreadLetter_line _
    (Program.adjoin_act ⟨_, ideal_branch (cssFan I) i, rfl⟩)
  exact ⟨z, ((Matrix.mul_one _).trans (congrArg (fun T : Matrix (I → ZMod 2) (ZMod 2) ℂ =>
    T.submatrix (Equiv.refl _) (oneBasis (fieldPorts 2))) hz)).symm⟩

/-- The circuits of a CSS code: recovery, encoding, decoding and copying of a bit. -/
def cssCircuits (C : DoublyEvenCode I) {q : ℕ}
    (hq : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2))) :
    BlockCircuits cssAlphabet (cssCode C) q where
  recovery := cssRecovery C
  recovery_timed := cssRecovery_timed C
  corrects := cssRecovery_corrects C hq
  range := cssRecovery_range C
  load := cssLoad C
  load_timed := cssLoad_timed C
  loads := cssLoad_performs C
  unload := cssUnload I
  unload_timed := cssUnload_timed
  unloads := cssUnload_performs C
  fan := cssFan I
  fan_timed := cssFan_timed
  fans := cssFan_performs

/-- **Definition 20 of Aharonov and Ben-Or for the CSS codes**, with `q` errors whenever the
distance is at least `2q + 1`, and spread one. -/
theorem css_computation_code (C : DoublyEvenCode I) {q : ℕ}
    (hq : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2))) :
    ∃ c : Definition20 (alphabet cssSetUp) cssSetUp (positionsOf I) q 1, c.code = cssCode C := by
  obtain ⟨D, hD⟩ := exists_golay_code
  obtain ⟨m, t, w, P, hP, hs⟩ := css_library D (le_trans (by norm_num) hD)
  have hk : ((2 * 1 + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (D.punctured : Set (ZMod 23 → ZMod 2)) := le_trans (by norm_num) hD
  exact ⟨shieldedCode (r := q) cssSetUp_valid cssSetUp_letters
    ((cssCircuits C hq).implement cssPhysical_exact cssPhysical_fits)
    ((cssCircuits D hk).implement cssPhysical_exact cssPhysical_fits)
    (hP.convert cssLogical_exact cssLogical_fits cssPhysical_exact cssPhysical_fits)
    (hs.convert cssLogical_fits cssPhysical_fits) fresh_timed
    (fun M => by
      rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      exact fresh_ideal M)
    (play := play) (fun g => play_timed g)
    (fun g M => by
      rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      exact play_ideal g M)
    ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self), rfl⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.CSSBase
