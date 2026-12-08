/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LevelTower
import FTQCLean.FT.Tower.Steane.Threshold

/-!
# The level-dependent tower of the constant Steane family

A sanity check of `FTQCLean.FT.Tower.LevelTower`: for the constant family `G l = steane` the
level `L` tower is the iterated Steane encoding `steane.compile^[L]` (`levelCompile_const`), the
exRec constant is `C(607, 2) = 183921` at every level, and the bounded-constant form of the
level-dependent threshold theorem gives the accuracy `|C₀| (183921 p)^{2^L} / 183921` and the
threshold `1 / 183921`. This is the same accuracy `|C₀| p (183921 p)^{2^L - 1}` and the same
threshold as `Steane.totalVariationDistance_out_ideal_le` and `Steane.steane_toleratesRate`.

The exponential form `2^{α l}` would need `α ≥ log₂ 183921` and gives only the weaker threshold
`2^{-2α} ≤ 183921⁻²`, because the bound `2^{α l}` is not tight at `l = 1` for constant constants.

**Scope restriction:** as for `FTQCLean.FT.Tower.LevelTower`: `t = 1`, non-adaptive stabilizer
circuits, one logical qubit per block, Pauli faults.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4;
Yamasaki, Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` (`t = 1`).
-/

namespace FTQCLean.Tower.Steane

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The accuracy of the constant Steane family as a level-dependent tower** (Gottesman,
Theorem 10.4, `t = 1`): for `p ≥ 0`, the level `L` tower of the constant family `steane` is within
`|C₀| (183921 p)^{2^L} / 183921` of the ideal output distribution of `C₀`. -/
theorem levelCompile_totalVariationDistance_out_ideal_le (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    (ν : AdvNoise (pauliModel (levelCompile (fun _ => steane) L C₀)) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.Loc * (((183921 : ℝ) * p) ^ 2 ^ L / 183921) :=
  totalVariationDistance_out_ideal_le_of_certificate_of_le_const (G := fun _ => steane)
    (fun _ => steaneCertificate) (by norm_num) (fun _ => cast_choose_exRecBound.le) C₀ hC₀ hp L
    ν hν

/-- **The threshold `1 / 183921` of the constant Steane family as a level-dependent tower**
(Gottesman, Theorem 10.4, `t = 1`): the tower `L ↦ pauliModel (steane.compile^[L] C₀)` tolerates
every rate `0 ≤ p` with `183921 p < 1`, recovered from the level-dependent theorem. -/
theorem levelCompile_toleratesRate (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ}
    (hp : 0 ≤ p) (hθ : (183921 : ℝ) * p < 1) :
    ToleratesRate I (fun L => pauliModel (steane.compile^[L] C₀)) p := by
  have h := toleratesRate_levelCompile_of_le_const (I := I) (G := fun _ => steane)
    (fun _ => steaneCertificate) (by norm_num) (fun _ => cast_choose_exRecBound.le) C₀ hC₀ hp hθ
  have e : (fun L => levelCompile (fun _ => steane) L C₀) = fun L => steane.compile^[L] C₀ :=
    funext fun L => levelCompile_const steane L C₀
  change ToleratesRate I (fun L => pauliModel ((fun L => steane.compile^[L] C₀) L)) p
  rw [← e]
  exact h

end FTQCLean.Tower.Steane
