/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Existence
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ShieldedCode
import FTQCLean.FT.AharonovBenOr.Computation.Direct.LoadLetter

/-!
# The polynomial codes are computation codes of spread one

The polynomial codes of Aharonov and Ben-Or, Section 5, with `3d + 1` sites are computation codes in
the sense of their Definition 20, for `q` errors with `2q ≤ d` and with spread one, over a finite
universal set of gates on five sites. The distance of the code is `d + 1`, so no larger `q` is
possible.

The spread is bounded for all faults together, as in `Spread`. For `q ≥ 2` we do not prove the
printed condition of Definition 17, which adds the faults one at a time. For `q = 1` it is proved in
`polynomialUnitCode_stepwise`. The procedures are not those of the paper: each of them is protected
by a concatenated code over thirteen sites that is used only inside the procedure. The thirteen
sites are the reason for the hypothesis that the field has more than thirteen elements. It
follows from `2q ≤ d` for `q > 0`, except in the fields of 11 and 13 elements.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase

open Target TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

/-- Without faults the recovery circuit corrects as many errors as the distance of the code allows.
It does not depend on the error budget of the frame. -/
theorem recoverBlock_corrects_all [Nonempty I] (hd : 0 < f.degree) {q : ℕ}
    (hq : 2 * q ≤ f.degree) : Corrects (polynomialCode f hd) q (recoverBlock f) := by
  refine Corrects.transfer (u := recovery f) (corrects_of_sector fun i T ht => ?_)
    ((physical_exact p).script_ideal _)
  obtain ⟨z, hz⟩ := f.sector_zero (f.repair_sector (n := 0) hq (Nat.zero_le 1)
    (recovery_act f (ideal_branch _ i)) ((sector_iff f hd _ T).mp ht))
  exact ⟨z, output_injective ((output_mul _ T).trans (hz.trans
    (congrArg (z • ·) (embed_block f hd).symm)))⟩

/-- The circuits of a polynomial code: recovery, encoding, decoding and copying of a letter. -/
def polynomialCircuits [Nonempty I] (hd : 0 < f.degree) {q : ℕ} (hq : 2 * q ≤ f.degree) :
    BlockCircuits (hardware p) (polynomialCode f hd) q where
  recovery := recoverBlock f
  recovery_timed := recoverBlock_timed f
  corrects := recoverBlock_corrects_all f hd hq
  range := recoverBlock_range f hd
  load := loadBlock f
  load_timed := loadBlock_timed f
  loads := loadBlock_performs f hd
  unload := unloadBlock f
  unload_timed := unloadBlock_timed f
  unloads := unloadBlock_performs f hd
  fan := fanBlock p I
  fan_timed := fanBlock_timed p I
  fans := fanBlock_performs p I

/-- The points `1, …, 3d + 1` in a field with more elements. -/
def segment (d k : ℕ) (hk : 4 * k ≤ d) (hp : 3 * d + 1 < p) :
    PolynomialFrame (Fin (3 * d + 1)) p where
  points i := ((i.val + 1 : ℕ) : ZMod p)
  inj i j h := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  nz i h := by
    have := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  degree := d
  length := Fintype.card_fin _
  budget := k
  room := hk

/-- **Definition 20 of Aharonov and Ben-Or for the polynomial codes**, with `q` errors for every
`q ≤ d / 2` and spread one. -/
def polynomialComputationCode (hp : 13 < p) (hd : 0 < f.degree) {q : ℕ} (hq : 2 * q ≤ f.degree) :
    Definition20 (alphabet (primeSetUp p)) (primeSetUp p) (positionsOf I) q 1 :=
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [f.length]; omega)
  let s : PolynomialFrame (Fin 13) p := segment 4 1 le_rfl hp
  shieldedCode (r := q) (primeSetUp_valid (by omega)) primeSetUp_letters
    (polynomialCircuits f hd hq) (polynomialCircuits s four_pos (by change 2 * 1 ≤ 4; decide))
    (hardwareBook_rule s four_pos one_pos rfl)
    (hardwareBook_schedule s four_pos one_pos rfl) (fresh_timed p)
    (fun M => by
      rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      exact fresh_ideal p M)
    (play := play) (fun g => play_timed g)
    (fun g M => by
      rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      exact play_ideal g M)
    ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)

/-- The code of `polynomialComputationCode` is the polynomial code. -/
theorem polynomialComputationCode_code (hp : 13 < p) (hd : 0 < f.degree) {q : ℕ}
    (hq : 2 * q ≤ f.degree) :
    (polynomialComputationCode f hp hd hq).code = polynomialCode f hd := rfl

/-- For every `q > 0` some polynomial code with `6q + 1` sites is a computation code for `q` errors
with spread one. -/
theorem exists_spread_one {q : ℕ} (hq : 0 < q) : ∃ (p : ℕ) (_ : Fact p.Prime),
    Nonempty (Definition20 (alphabet (primeSetUp p)) (primeSetUp p)
      (positionsOf (Fin (3 * (2 * q) + 1))) q 1) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (3 * (2 * q) + 14)
  have : Fact p.Prime := ⟨hprime⟩
  let f : PolynomialFrame (Fin (3 * (2 * q) + 1)) p :=
    segment (2 * q) 0 (Nat.zero_le _) (by omega)
  exact ⟨p, this, ⟨polynomialComputationCode f (by omega) (Nat.mul_pos two_pos hq) le_rfl⟩⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase
