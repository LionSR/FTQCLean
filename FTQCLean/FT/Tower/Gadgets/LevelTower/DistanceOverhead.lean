/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.LevelOverhead
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Threshold
import FTQCLean.FT.Tower.BitCircuit.Threshold

/-!
# The overhead exponents of towers of codes correcting `t` errors

Aliferis, Gottesman and Preskill (quant-ph/0504218v3, §9, Theorem 4): concatenating gadgets of a
code that corrects `t` errors, with rectangles of at most `B` locations, reaches the accuracy `ε`
below the threshold with a size overhead polylogarithmic in `T / ε` of exponent
`log B / log (t + 1)`. Here the statement is proved for two towers of the library, with the
threshold and every constant explicit:

* the repetition code of length `2 t + 1` on bit circuits, for every `t ≥ 1`: exponent
  `log (5 (2 t + 1)) / log (t + 1)`;
* the `[[25, 1, 5]]` Bacon–Shor code on CSS circuits (`t = 2`): exponent `log 2905 / log 3`.

## Main statements

* `BitTower.exists_level_statDist_le_and_card_le`
* `BS5Tower.exists_level_statDist_le_and_card_le`

Source: P. Aliferis, D. Gottesman, J. Preskill, quant-ph/0504218v3, §9, Theorem 4;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Theorem 10.4 and
Section 14.7.1.
-/

open Finset CSSTower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

namespace BitTower

/-- **AGP Theorem 4 for the repetition-code tower of bit circuits, unconditionally**
(quant-ph/0504218v3, §9). Let `t ≥ 1` and `0 < p < p_th = A.choose (t + 1) ^ (-1 / t)`,
`A = 9 (2 t + 1)`. For every `ε > 0` some level of the tower of `C` is within `ε` of the ideal
outcome distribution of `C` under every adversarial local stochastic noise of rate at most `p`, with
at most `B x ^ (log B / log (t + 1))` locations per location of `C`, `B = 5 (2 t + 1)`,
`x = max 1 (log (T p_th / ε) / log (p_th / p))`. -/
theorem exists_level_statDist_le_and_card_le {t : ℕ} (ht : 1 ≤ t) (C : BitCircuit Out) {p : ℝ}
    (hp0 : 0 < p) (hp : p < towerThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (noisy (tower t C l)) I, (∀ L, ν.rate L ≤ p) →
        statDist ν.out (noisy C).ideal ≤ ε) ∧
      (Fintype.card (tower t C l).L : ℝ) ≤ (5 * (2 * t + 1) : ℕ) *
        max 1 (Real.log (Fintype.card C.L * towerThreshold t / ε) /
          Real.log (towerThreshold t / p)) ^ Real.logb (t + 1) (5 * (2 * t + 1) : ℕ) *
            Fintype.card C.L :=
  exists_level_statDist_le_and_card_le_of_exRecs (Loc := fun k => (tower t C k).L)
    (A := exRecBound t) (fun k => noisy (tower t C k)) (fun k => levelReduction t (tower t C k)) ht
    (by simp only [exRecBound]; omega)
    (fun k j => (tower t C k).wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le t (tower t C k) j _) (by omega)
    (fun k => card_ft_le t (tower t C k)) hp0 hp hε

end BitTower

namespace BS5Tower

/-- **AGP Theorem 4 for the `[[25, 1, 5]]` Bacon–Shor tower of CSS circuits, unconditionally**
(quant-ph/0504218v3, §9, `t = 2`). Let `0 < p < p_th = C(5785, 3) ^ (-1/2)`. For every `ε > 0`
some level of the tower of `C` is within `ε` of the ideal outcome distribution of `C` under every
adversarial local stochastic noise of rate at most `p`, with at most `2905 x ^ (log 2905 / log 3)`
locations per location of `C`, `x = max 1 (log (T p_th / ε) / log (p_th / p))`. -/
theorem exists_level_statDist_le_and_card_le (C : Circuit Out) {p : ℝ} (hp0 : 0 < p)
    (hp : p < towerThreshold) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (noisy (tower C l)) I, (∀ L, ν.rate L ≤ p) →
        statDist ν.out (noisy C).ideal ≤ ε) ∧
      (Fintype.card (tower C l).L : ℝ) ≤ 2905 *
        max 1 (Real.log (Fintype.card C.L * towerThreshold / ε) /
          Real.log (towerThreshold / p)) ^ Real.logb 3 2905 * Fintype.card C.L := by
  have h := exists_level_statDist_le_and_card_le_of_exRecs (I := I)
    (Loc := fun k => (tower C k).L) (A := 5785) (t := 2) (B := 2905)
    (fun k => noisy (tower C k)) (fun k => levelReduction false (tower C k)) one_le_two
    (by norm_num)
    (fun k j => (wir (tower C k).nodup).exRec (Le := ELab) (Lg := fun _ => Pos) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) (by norm_num)
    (fun k => card_ft_le false (tower C k)) hp0 hp hε
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [h3, Nat.cast_ofNat] at h
  exact h

end BS5Tower
