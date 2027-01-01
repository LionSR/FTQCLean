/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.MalBound
import FTQCLean.FT.Hamiltonian.MagicTower.OverheadRounds

/-!
# The levels of the scheduled tower of a Clifford + `T` word

The simulation of a word of Clifford and `T` gates is the tower `QHam.jlevelW` of the word with its
magic states distilled in 15-to-1 factories and injected at every level. This file chooses the
number of rounds of distillation and the level such that the fault paths with a bad set that is not
good have small total weight, first by a limit argument, then in closed form with the size bound.

## Main definitions

* `QHam.wlev gl r n`: the level `n` of the scheduled tower of the word `gl` with `r` rounds of
  distillation.
* `QHam.wordBound a b gl r n x`: the bound on the bad fault paths at the rate `x`.

## Main statements

* `QHam.card_wlev_le`: the size of a level.
* `QHam.exists_rounds_level_word`: the number of rounds and the levels below the threshold.
* `QHam.exists_rounds_level_word_le`: the number of rounds and the level in closed form, with at
  most `K T² log (2 + T / δ) ^ 29` locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 15.5 (p. 309) and Lemma 15.7 (p. 312); Sections 13.4-13.5 (distillation).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

section Words

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The level `n` of the scheduled tower of the word `gl` with `r` rounds of distillation**:
the consumer `ccirc gl.get` fed by `r`-round 15-to-1 factories, the raw magic states injected at
every level, every level scheduled and filled with waits. -/
noncomputable abbrev wlev (gl : List (RGate ι)) (r n : ℕ) :
    JLevel (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r))
      (TIdx gl.get × (Fac.depth r).Lv) :=
  jlevelW (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) n

/-- **The bound on the bad fault paths of the level `n` of a word** at the rate `x`
(`QHam.distBound`). -/
noncomputable abbrev wordBound (a b : ℝ) (gl : List (RGate ι)) (r n : ℕ) (x : ℝ) : ℝ :=
  distBound a b (ccirc gl.get) (cmag gl.get) r n x

/-- **The size of the level `n` of the scheduled tower of a word.** -/
theorem card_wlev_le (gl : List (RGate ι)) (r n : ℕ) : Fintype.card (wlev gl r n).B.L ≤
    (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) := by
  refine (card_jlevelW_le _ n).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      locB r gl.length (Fintype.card ι) := by
    have := card_compW_ccirc_le gl.get r
    omega
  exact Nat.pow_le_pow_left h 2

/-- **The number of rounds and the levels for a word** below the threshold `1 / (6720 a b)`: for
every accuracy `δ > 0` there is a number `r` of rounds of distillation such that at every level
from some level on the level has the size stated, the rate satisfies the hypotheses of
`QHam.exists_sum_not_goodW_le`, and the bound `e` on the bad fault paths satisfies `e ^ 2 ≤ δ` and
`e (2 + 2 e) ≤ δ`. -/
theorem exists_rounds_level_word {a b x δ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 0 ≤ x)
    (h : x < 1 / (6720 * a * b)) (hδ : 0 < δ) (gl : List (RGate ι)) :
    ∃ r n₀ : ℕ, ∀ n ≥ n₀,
      Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        x ≤ 1 ∧ a * x ≤ 1 ∧ (Fintype.card (wlev gl r 0).B.L : ℝ) * (a * x) ^ 2 ^ n ≤ 1 ∧
          0 ≤ wordBound a b gl r n x ∧ wordBound a b gl r n x ^ 2 ≤ δ ∧
            wordBound a b gl r n x * (2 + 2 * wordBound a b gl r n x) ≤ δ := by
  obtain ⟨h1, h2, h3⟩ := rates_of_lt ha hb hx h
  obtain ⟨r, hr⟩ := exists_rounds_forall_level (by linarith) (by linarith) hx h2 h3 hδ
    (Fintype.card (TIdx gl.get))
  obtain ⟨n₀, hn₀⟩ := hr (Fintype.card (wlev gl r 0).B.L)
    (Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L)
  exact ⟨r, n₀, fun n hn => ⟨card_wlev_le gl r n, h1, by linarith, hn₀ n hn⟩⟩

end Words

/-- **The number of rounds and the level for a word in closed form**: for `a, b ≥ 1` there is a
constant `K` such that every word `gl` of `k` gates on `m` qubits and every `δ > 0` have a number
`r` of rounds of distillation and a level `n` of at most `K T² log (2 + T / δ) ^ 29` locations,
`T = k + 2 m`, at which, if `δ ≤ 1`, every rate `x` below the threshold `1 / (6720 a b)` satisfies
the hypotheses of `QHam.exists_sum_not_goodW_le`, and the bound `e` on the bad fault paths
satisfies `e (2 + 2 e) ≤ δ`. -/
theorem exists_rounds_level_word_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
      (Fintype.card (wlev gl r n).B.L : ℝ) ≤ quadBound K 29 (gl.length + 2 * Fintype.card ι) δ ∧
      (δ ≤ 1 → ∀ {x : ℝ}, 0 ≤ x → x < 1 / (6720 * a * b) → x ≤ 1 ∧ a * x ≤ 1 ∧
        (Fintype.card (wlev gl r 0).B.L : ℝ) * (a * x) ^ 2 ^ n ≤ 1 ∧
          wordBound a b gl r n x * (2 + 2 * wordBound a b gl r n x) ≤ δ) := by
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_le hb
  refine ⟨K, hK, fun {ι} _ _ gl δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (Fintype.card ι) hδ
  refine ⟨r, n, le_trans (by exact_mod_cast card_wlev_le gl r n) hsz, fun hδ1 x hx hxT => ?_⟩
  obtain ⟨hr, hlev⟩ := hacc hδ1
  obtain ⟨h1, h2, h3⟩ := rates_of_lt ha hb hx hxT
  have hN₀ : (Fintype.card (wlev gl r 0).B.L : ℝ) ≤
      3 * (locB r gl.length (Fintype.card ι) : ℝ) ^ 2 := by
    have h := card_wlev_le gl r 0
    rw [pow_zero, one_mul] at h
    exact_mod_cast h
  have hN : Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      locB r gl.length (Fintype.card ι) := by
    have := QCohU.card_comp_ccirc_le gl r
    unfold locB
    exact_mod_cast this
  obtain ⟨hn1, hn2, hn3⟩ := hlev _ (a * x) _ (by positivity) h2 (Nat.cast_nonneg _) hN₀ hN
  exact ⟨h1, by linarith, hn3, (malBound_le (by linarith) (by linarith) hx h3 hδ.le hδ1 hn1 hn2
    (hr _ (card_TIdx_le gl.get))).2.2⟩

end QHam
