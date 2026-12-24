/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.PolynomialCode
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.BlockCircuits

/-!
# The circuits of a polynomial code

Recovery, encoding, decoding and copying of a letter for a polynomial code of degree `d`, as
circuits over the gates on one, two and three sites. The letter of a word is its interpolated value
at zero. No Fourier transform is needed to encode or decode. The recovery corrects `q` errors
whenever `2q ≤ d`, which is all that the distance allows.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame PolynomialMachine

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (f : PolynomialFrame I p)

/-- The circuits of a polynomial code: recovery, encoding, decoding and copying of a letter. -/
def polynomialCircuits (hd : 0 < f.degree) {q : ℕ} (hq : 2 * q ≤ f.degree) :
    BlockCircuits (polynomialAlphabet p) (polynomialCode f hd) q :=
  let load := loadLetter (verified (zeroLabelCode f.points f.nz f.degree)) f.evalWord
  let unload := unloadLetter f.evalWord
  { recovery := recovery f
    recovery_timed := recovery_timed f
    corrects := recovery_corrects f hd hq
    range := recovery_range f hd
    load := load.net
    load_timed := load.timed
    loads := performs_load (loadLetter_line (f.zero_encoded ▸ verified_clean _)
      f.evalWord_of_encoded f.encodeWord_translate)
    unload := unload.net
    unload_timed := unload.timed
    unloads := performs_unload fun _ =>
      unloadLetter_act f.evalWord_of_encoded f.encodeWord_translate
    fan := (spreadLetter p I).net
    fan_timed := (spreadLetter p I).timed
    fans := performs_fan spreadLetter_line }

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase
