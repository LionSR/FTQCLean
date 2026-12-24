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
the sense of their Definition 20, for `q` errors with `4q ≤ d` and with spread one, over a finite
universal set of gates on five sites.

The spread is bounded for all faults together, as in `Spread`. For `q ≥ 2` we do not prove the
printed condition of Definition 17, which adds the faults one at a time. For `q = 1` it is proved in
`polynomialUnitCode_stepwise`. The procedures are not those of the paper: each of them is protected
by a concatenated code over thirteen sites that is used only inside the procedure.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase

open Target TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

/-- The circuits of a polynomial code: recovery, encoding, decoding and copying of a letter. -/
def polynomialCircuits [Nonempty I] (hd : 0 < f.degree) (hk : 0 < f.budget) :
    BlockCircuits (hardware p) (polynomialCode f hd) f.budget where
  recovery := recoverBlock f
  recovery_timed := recoverBlock_timed f
  corrects := recoverBlock_corrects f hd hk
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

omit [DecidableEq I] in
/-- A polynomial code that corrects an error needs more than thirteen letters. -/
theorem thirteen_lt (hk : 0 < f.budget) : 13 < p := by
  have h : Fintype.card I ≤ (univ.erase (0 : ZMod p)).card :=
    card_le_card_of_injOn f.points (fun i _ => mem_coe.mpr (mem_erase.mpr ⟨f.nz i, mem_univ _⟩))
      f.inj.injOn
  rw [f.length, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at h
  have := f.room
  omega

/-- **Definition 20 of Aharonov and Ben-Or for the polynomial codes**, with the number of errors
of the frame and spread one. -/
def polynomialComputationCode (hd : 0 < f.degree) (hk : 0 < f.budget) :
    Definition20 (alphabet (primeSetUp p)) (primeSetUp p) (positionsOf I) f.budget 1 :=
  have hp := thirteen_lt f hk
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [f.length]; omega)
  let s : PolynomialFrame (Fin 13) p := segment 4 1 le_rfl hp
  shieldedCode (r := f.budget) (primeSetUp_valid (by omega)) primeSetUp_letters
    (polynomialCircuits f hd hk) (polynomialCircuits s four_pos one_pos)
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
theorem polynomialComputationCode_code (hd : 0 < f.degree) (hk : 0 < f.budget) :
    (polynomialComputationCode f hd hk).code = polynomialCode f hd := rfl

/-- For every `q > 0` some polynomial code is a computation code for `q` errors with spread one. -/
theorem exists_spread_one {q : ℕ} (hq : 0 < q) : ∃ (p : ℕ) (_ : Fact p.Prime) (S : Ports),
    Nonempty (Definition20 (alphabet (primeSetUp p)) (primeSetUp p) S q 1) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (3 * (4 * q) + 2)
  have : Fact p.Prime := ⟨hprime⟩
  let f := segment (4 * q) q le_rfl (Nat.lt_of_succ_le hp)
  exact ⟨p, this, _, ⟨polynomialComputationCode f (Nat.mul_pos four_pos hq) hq⟩⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase
