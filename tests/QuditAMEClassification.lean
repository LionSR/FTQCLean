/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Designs.Tarry
import FTQCLean.Quantum.Code.AME.QuditExistence
import FTQCLean.Quantum.Code.AME.QuditGraph
import FTQCLean.Quantum.Code.AME.QuditMDS
import FTQCLean.Quantum.Code.AME.QuditShadow
import FTQCLean.Quantum.Code.AME.QuditStab
import FTQCLean.Quantum.Code.AME.QuditStabEven
import FTQCLean.Quantum.Code.AME.QuditStabHigher
import FTQCLean.Quantum.Code.AME.QuditPairing
import FTQCLean.Quantum.Code.AME.QuditStabFourteen

/-!
# Regression Checks: Tarry, Bose–Shrikhande–Parker, and Qudit AME Classification

Smoke tests and type checks for the Cycle 25–26 formalizations:
* Tarry's theorem (`LatinSquares.not_hasMOLS_six_two`), Bose–Shrikhande–Parker theorem
  (`LatinSquares.hasMOLS_two_of_ne_two_ne_six`), complete MOLS-pair classification
  (`LatinSquares.hasMOLS_two_iff`), and classical-vs-quantum 36-officers separation
  (`QCode.not_hasMOLS_six_and_exists_ame_four_six`)
* Complete all-dimensions classification of `AME(4, d)` (`QCode.exists_ame_four_iff`)
* Complete classification of `AME(n, d)` for all `1 ≤ n ≤ 7` and `d ≥ 2`, including Steane-paired
  `AME(7, 2q)` (`AME(7, 6)`) (`QCode.exists_ame_seven_two_mul_of_odd`, `QCode.exists_ame_seven`,
  `QCode.exists_ame_seven_iff`, `QCode.exists_ame_le_seven_iff`)
* Extended Reed–Solomon & MacNeish composite `AME(n, d)` (`QCode.exists_ame_of_primePow_ge`,
  `QCode.exists_ame_of_primePow_factors_ge`)
* Odd-party higher-weight shadow `Sh_1` closed form and qutrit/ququart LP+shadow classifications
  (`QCode.quditShadowCoeff_one_of_ame_odd`, `QCode.qutrit_ame_card_bounds`,
  `QCode.ququart_ame_card_bounds`)
* Self-dual Hermitian MDS stabilizer states `AME(10, 3)`, `AME(9, 3)`, `AME(8, 5)`, `AME(10, 5)`,
  `AME(9, 5)`, `AME(10, 7)`, `AME(9, 7)`, `AME(10, 4)`, `AME(9, 4)`, `AME(10, 8)`, complete
  `n ≤ 10` qutrit classification (`QCode.exists_ame_qutrit_le_ten_iff`), and `AME(9, d)` and
  `AME(10, d)` for every `d ≥ 3` with `d % 4 ≠ 2`.
* Higher-party stabilizer AME states `AME(11, 4)` (circulant graph state over `GF(4)`),
  `AME(12, 5)`, `AME(11, 5)`, `AME(12, 7)`, `AME(11, 7)`, `AME(12, 8)`, `AME(11, 8)`, `AME(12, 9)`,
  and `AME(11, 9)`, giving complete prime-power classifications of `AME(9, q)`, `AME(10, q)`, and
  `AME(12, q)`, `AME(11, d)` for all prime-power factors `≥ 4`, and `AME(12, d)` for all
  prime-power factors `≥ 5`.
* Universal AME-to-MDS puncturing (`QCode.exists_pure_pred_of_ame_even`,
  `QCode.exists_ame_pred_of_ame_even`), general tensor-product closure of pure `((n, K, δ))_d`
  codes (`QCode.exists_isQuditPure_mul_general`), nested-RS pure quantum MDS codes
  (`QCode.exists_pure_quantumMDS_of_primePow_ge`, `exists_pure_quantumMDS_of_primePow_factors_ge`),
  pure-code pairing (`QCode.exists_ame_mul_of_weightCoeff_zero_and_pure`) giving `AME(11, 2q)` for
  `q` with prime-power factors `≥ 5` (`AME(11, 10)`, `AME(11, 14)`, `AME(11, 18)`), `AME(14, q)`
  and `AME(13, q)` for all `q ≥ 5` (`AME(14, 5/7/8/9/11)`), and higher-length `Sh₀` bounds
  (`QCode.five_le_dim_of_ame_sixteen`, `QCode.five_le_dim_of_ame_twenty`).
-/

open Module

-- Tarry (1900), Bose–Shrikhande–Parker (1960), and complete MOLS-pair classification
example : ¬ LatinSquares.HasMOLS 6 2 :=
  LatinSquares.not_hasMOLS_six_two

example (n : ℕ) : LatinSquares.HasMOLS n 2 ↔ n ≠ 2 ∧ n ≠ 6 :=
  LatinSquares.hasMOLS_two_iff n

example : ¬ LatinSquares.HasMOLS 6 2 ∧
    ∃ Q : QCode (Fin 4 → ZMod 6), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 :=
  QCode.not_hasMOLS_six_and_exists_ame_four_six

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

-- Complete AME(n, d) classification for all 1 ≤ n ≤ 7, d ≥ 2 (including AME(7, 6))
example : ∃ Q : QCode (Fin 6 → ZMod 10), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 :=
  (QCode.exists_ame_le_six_iff (n := 6) (d := 10) (by omega) (by omega) (by omega)).2
    (Or.inr (by omega))

example : ∃ Q : QCode (Fin 7 → ZMod 6), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 :=
  QCode.exists_ame_seven (by omega)

example : ∃ Q : QCode (Fin 7 → ZMod 10), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 :=
  (QCode.exists_ame_seven_iff (d := 10) (by omega)).2 (by omega)

example : (∃ Q : QCode (Fin 7 → ZMod 2), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4) ↔ False := by
  simpa using QCode.exists_ame_le_seven_iff (n := 7) (d := 2) (by omega) (by omega) (by omega)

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

-- Even-characteristic self-dual stabilizer AME(10, 4), AME(9, 4), AME(10, 8), and d % 4 ≠ 2
example : ∃ Q : QCode (Fin 10 → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_ten_ququart

example : ∃ Q : QCode (Fin 9 → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  QCode.exists_ame_nine_ququart

example : ∃ Q : QCode (Fin 10 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_ten_quooct

example : ∃ Q : QCode (Fin 9 → ZMod 12), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  QCode.exists_ame_nine_of_mod_four_ne_two (by omega) (by omega)

example : ∃ Q : QCode (Fin 10 → ZMod 12), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_ten_of_mod_four_ne_two (by omega) (by omega)

-- Odd-party Sh_1 universal dimension bounds and qutrit/ququart LP+shadow bounds
example (Q : QCode (Fin 13 → ZMod 3)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 7) : False := by
  have := QCode.four_le_dim_of_ame_thirteen Q (by omega) hK hp (by simp)
  omega

example (Q : QCode (Fin 24 → ZMod 4)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 13) : False := by
  have h := QCode.ququart_ame_card_bounds (ι := Fin 24) (Q := Q) hK (by simpa using hp)
  simp at h

-- Higher-party AME(11, 4), AME(12, 5/7/8/9), AME(11, 5/7/8/9), and complete prime-power iff
-- theorems
example : ∃ Q : QCode (Fin 11 → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_eleven_ququart

example : ∃ Q : QCode (Fin 12 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  QCode.exists_ame_twelve_ququint

example : ∃ Q : QCode (Fin 11 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_eleven_ququint

example : ∃ Q : QCode (Fin 12 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  QCode.exists_ame_twelve_qusept

example : ∃ Q : QCode (Fin 11 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_eleven_qusept

example : ∃ Q : QCode (Fin 12 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  QCode.exists_ame_twelve_quooct

example : ∃ Q : QCode (Fin 11 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_eleven_quooct

example : ∃ Q : QCode (Fin 12 → ZMod 9), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  QCode.exists_ame_twelve_qunine

example : ∃ Q : QCode (Fin 11 → ZMod 9), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_eleven_qunine

example : (∃ Q : QCode (Fin 12 → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7) ↔ False := by
  simpa using QCode.exists_ame_twelve_primePow_iff (p := 2) (e := 2) (by decide) (by omega)

example : ∃ Q : QCode (Fin 12 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  (QCode.exists_ame_twelve_primePow_iff (p := 2) (e := 3) (by decide) (by omega)).2 (by decide)

example : ∃ Q : QCode (Fin 11 → ZMod 16), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_eleven_of_primePow_ge_four (p := 2) (e := 4) (by decide) (by decide)

example : ∃ Q : QCode (Fin 9 → ZMod 9), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  (QCode.exists_ame_nine_primePow_iff (p := 3) (e := 2) (by decide) (by omega)).2 (by decide)

example : (∃ Q : QCode (Fin 10 → ZMod 2), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6) ↔ False := by
  simpa using QCode.exists_ame_ten_primePow_iff (p := 2) (e := 1) (by decide) (by omega)

-- Universal AME-to-MDS puncturing, pure-code pairing AME(11, 2q), and nested-RS quantum MDS codes
example : ∃ Q : QCode (Fin 11 → ZMod 10), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_eleven_of_odd_primePow_factors_ge_five (d := 10) (by omega) fun p hp hp2 hpd => by
    have hle : p ≤ 10 := Nat.le_of_dvd (by omega) hpd
    have hp5 : p = 5 := by
      have := hp.two_le
      interval_cases p <;> first
        | rfl
        | exact absurd hp (by decide)
        | exact absurd hpd (by decide)
        | exact absurd hp2 (by decide)
    subst hp5
    have hpos : 0 < (10 : ℕ).factorization 5 :=
      Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
    exact le_trans (by omega) (Nat.le_self_pow hpos.ne' 5)

example : ∃ Q : QCode (Fin 11 → ZMod 14), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  QCode.exists_ame_eleven_two_mul_of_primePow_factors_ge_five (q := 7) (by omega) fun p hp hpd => by
    have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 hpd
    subst hp7
    have hpos : 0 < (7 : ℕ).factorization 7 :=
      Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
    exact le_trans (by omega) (Nat.le_self_pow hpos.ne' 7)

example : ∃ Q : QCode (Fin 7 → ZMod 7), finrank ℂ Q = 7 ^ 3 ∧ Q.IsQuditPure 3 :=
  QCode.exists_pure_quantumMDS_of_primePow_ge (n := 7) (δ := 2) (p := 7) (e := 1)
    (by decide) (by omega) (by omega) (by decide)

-- AME(14, q) and AME(13, q) for q ∈ {5, 7, 8, 9, 11}, prime-power/composite families, & Sh₀ bounds
example : ∃ Q : QCode (Fin 14 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 :=
  QCode.exists_ame_fourteen_ququint

example : ∃ Q : QCode (Fin 13 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  QCode.exists_ame_thirteen_ququint

example : ∃ Q : QCode (Fin 14 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 :=
  QCode.exists_ame_fourteen_qusept

example : ∃ Q : QCode (Fin 14 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 :=
  QCode.exists_ame_fourteen_quooct

example : ∃ Q : QCode (Fin 14 → ZMod 9), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 :=
  QCode.exists_ame_fourteen_qunine

example : ∃ Q : QCode (Fin 14 → ZMod 11), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 :=
  QCode.exists_ame_fourteen_queleven

example : ∃ Q : QCode (Fin 13 → ZMod 11), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  QCode.exists_ame_thirteen_queleven

example : ∃ Q : QCode (Fin 14 → ZMod 25), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 :=
  QCode.exists_ame_fourteen_of_primePow_ge_five (p := 5) (e := 2) (by decide) (by decide)

example : ∃ Q : QCode (Fin 13 → ZMod 25), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  QCode.exists_ame_thirteen_of_primePow_ge_five (p := 5) (e := 2) (by decide) (by decide)

example (Q : QCode (Fin 16 → ZMod 4)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 9) : False := by
  have := QCode.five_le_dim_of_ame_sixteen Q (by omega) hK hp (by simp)
  omega

example (Q : QCode (Fin 20 → ZMod 4)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 11) : False := by
  have := QCode.five_le_dim_of_ame_twenty Q (by omega) hK hp (by simp)
  omega

-- Cyclic [[9, 2]]₂ pairing: AME(9, d) for all d ≠ 2, 6
example : ∃ Q : QCode (Fin 9 → ZMod 10), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  QCode.exists_ame_nine_of_ne_two_ne_six (d := 10) (by decide) (by decide)

example : ∃ Q : QCode (Fin 9 → ZMod 14), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  QCode.exists_ame_nine_of_ne_two_ne_six (d := 14) (by decide) (by decide)

example : ∃ Q : QCode (Fin 9 → ZMod 18), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  QCode.exists_ame_nine_of_ne_two_ne_six (d := 18) (by decide) (by decide)

example : ∃ Q : QCode (Fin 9 → ZMod 30), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  QCode.exists_ame_nine_of_ne_two_ne_six (d := 30) (by decide) (by decide)

-- Complete d = 5 LP+shadow classification and unified Scott length bounds
example (Q : QCode (Fin 28 → ZMod 5)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 15) : False := by
  have := QCode.six_le_dim_of_ame_twentyEight Q (by omega) hK hp (by simp)
  omega

example (Q : QCode (Fin 48 → ZMod 5)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 25) : False := by
  have := QCode.six_le_dim_of_ame_fortyEight Q (by omega) hK hp (by simp)
  omega

example (Q : QCode (Fin 60 → ZMod 5)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 31) : False := by
  have := (QCode.ququint_ame_card_bounds Q hK (by simpa using hp)).1
  simp at this

example (Q : QCode (Fin 10 → ZMod 2)) (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 6) : False := by
  have := QCode.ame_even_card_le_of_dim Q (by omega) hK (by simpa using hp) (by decide)
  simp at this
