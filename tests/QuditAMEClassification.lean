/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BoseShrikhandeParker
import FTQCLean.Quantum.Code.QuditAMEExistence
import FTQCLean.Quantum.Code.QuditGraphAME
import FTQCLean.Quantum.Code.QuditMDSAME
import FTQCLean.Quantum.Code.QuditAMEShadow
import FTQCLean.Quantum.Code.QuditStabAME

/-!
# Regression Checks: Bose–Shrikhande–Parker and Qudit AME Classification

Smoke tests and type checks for the Cycle 25 formalizations:
* Bose–Shrikhande–Parker theorem (`LatinSquares.hasMOLS_two_of_ne_two_ne_six`)
* Complete all-dimensions classification of `AME(4, d)` (`QCode.exists_ame_four_iff`)
* Complete classification of `AME(n, d)` for all `1 ≤ n ≤ 6` (`QCode.exists_ame_le_six_iff`)
* `AME(7, d)` existence for `d % 4 ≠ 2` (`QCode.exists_ame_seven_of_mod_four_ne_two`)
* Extended Reed–Solomon & MacNeish composite `AME(n, d)` (`QCode.exists_ame_of_primePow_ge`,
  `QCode.exists_ame_of_primePow_factors_ge`)
* Odd-party higher-weight shadow `Sh_1` closed form and qutrit/ququart LP+shadow classifications
  (`QCode.quditShadowCoeff_one_of_ame_odd`, `QCode.qutrit_ame_card_bounds`,
  `QCode.ququart_ame_card_bounds`)
* Self-dual Hermitian MDS stabilizer states `AME(10, 3)`, `AME(9, 3)`, `AME(8, 5)`, `AME(10, 5)`,
  `AME(9, 5)`, `AME(10, 7)`, `AME(9, 7)`, complete `n ≤ 10` qutrit classification
  (`QCode.exists_ame_qutrit_le_ten_iff`), and all-odd `AME(9, d)` and `AME(10, d)`.
-/

open Module

-- Bose–Shrikhande–Parker (1960)
example : LatinSquares.HasMOLS 10 2 :=
  LatinSquares.hasMOLS_two_of_ne_two_ne_six 10 (by omega) (by omega)

example : LatinSquares.HasMOLS 14 2 :=
  LatinSquares.hasMOLS_two_of_ne_two_ne_six 14 (by omega) (by omega)

example : LatinSquares.HasMOLS 142 2 :=
  LatinSquares.hasMOLS_two_of_ne_two_ne_six 142 (by omega) (by omega)

-- Complete AME(4, d) classification for all d ≥ 2
example : ∃ Q : QCode (Fin 4 → ZMod 10), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 :=
  QCode.exists_ame_four (by omega)

example : (∃ Q : QCode (Fin 4 → ZMod 2), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3) ↔ False := by
  simpa using QCode.exists_ame_four_iff (d := 2) (by omega)

-- Complete AME(n, d) classification for all 1 ≤ n ≤ 6, d ≥ 2
example : ∃ Q : QCode (Fin 6 → ZMod 10), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 :=
  (QCode.exists_ame_le_six_iff (n := 6) (d := 10) (by omega) (by omega) (by omega)).2
    (Or.inr (by omega))

-- AME(7, d) for d % 4 ≠ 2
example : ∃ Q : QCode (Fin 7 → ZMod 12), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 :=
  QCode.exists_ame_seven_of_mod_four_ne_two (by omega) (by omega)

-- Extended Reed–Solomon & MacNeish composite AME(n, d)
example : ∃ Q : QCode (Fin 12 → ZMod 11), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  QCode.exists_ame_of_primePow_ge (n := 12) (p := 11) (e := 1) (by decide) (by omega) (by omega)

example : ∃ Q : QCode (Fin 8 → ZMod 35), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  refine QCode.exists_ame_eight_of_primePow_factors_ge_five (d := 35) fun p hp hpd => ?_
  have hle : p ≤ 35 := Nat.le_of_dvd (by omega) hpd
  have hge5 : 5 ≤ p := by
    by_contra hlt
    have hne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp (by decide)
    have h23 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      omega
    rcases h23 with rfl | rfl <;> exact absurd hpd (by decide)
  have hpos : 0 < (35 : ℕ).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
  exact le_trans hge5 (Nat.le_self_pow hpos.ne' p)

-- Complete n ≤ 10 qutrit AME classification + all-odd AME(9, d) and AME(10, d)
example : ¬ ∃ Q : QCode (Fin 8 → ZMod 3), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  have h := QCode.exists_ame_qutrit_le_ten_iff (n := 8) (by omega) (by omega)
  simpa using h

example : ∃ Q : QCode (Fin 9 → ZMod 3), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  QCode.exists_ame_nine_qutrit

example : ∃ Q : QCode (Fin 10 → ZMod 3), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_ten_qutrit

example : ∃ Q : QCode (Fin 9 → ZMod 15), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  QCode.exists_ame_nine_of_odd (by decide)

example : ∃ Q : QCode (Fin 10 → ZMod 15), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_ten_of_odd (by decide)

-- Odd-party Sh_1 universal dimension bounds and qutrit/ququart LP+shadow bounds
example (Q : QCode (Fin 13 → ZMod 3)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 7) : False := by
  have := QCode.four_le_dim_of_ame_thirteen Q (by omega) hK hp (by simp)
  omega

example (Q : QCode (Fin 24 → ZMod 4)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 13) : False := by
  have h := QCode.ququart_ame_card_bounds (ι := Fin 24) (Q := Q) hK (by simpa using hp)
  simp at h
