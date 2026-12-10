/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCSSSched
import FTQCLean.FT.CodeDistances
import FTQCLean.Stabilizer.ColorCodeTri61
import FTQCLean.Stabilizer.ColorCodeTri91

/-!
# Flag error correction of 2D color codes up to half the distance

Every face of a 2D color complex with at most six vertices is measured, once as an `X`-check and
once as a `Z`-check, by a flag circuit with the schedule for its weight
(`PauliFrame.CSSFlag.flagShorEC_isFTEC` for the check matrix of the faces). The block-restart
protocol then corrects `t` faults whenever the `X`- and `Z`-distances are at least `2 t + 1`
(`PauliFrame.ColorFlag.flagShorEC_isFTEC`). The gate order inside a face is arbitrary.

This applies to the triangular `6.6.6` color codes, whose faces have four or six vertices:
`[[19, 1, 5]]` for two faults, `[[37, 1, 7]]` for three, `[[61, 1, 9]]` for four and
`[[91, 1, 11]]` for five faults.

## Main statements

* `PauliFrame.ColorFlag.flagShorEC_isFTEC`: flag fault-tolerant error correction of 2D color
  codes with faces of at most six vertices, up to half the distance.
* `PauliFrame.ColorFlag.tri19_flagShorEC_isFTEC`, `PauliFrame.ColorFlag.tri37_flagShorEC_isFTEC`,
  `PauliFrame.ColorFlag.tri61_flagShorEC_isFTEC`, `PauliFrame.ColorFlag.tri91_flagShorEC_isFTEC`:
  the triangular `6.6.6` codes of distance `5`, `7`, `9` and `11`.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace ColorFlag

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
  (K : ColorComplex2D V F)

theorem rowWeightLe (hw : ∀ f, (K.face f).card ≤ 6) : K.checkMatrix.RowWeightLe 6 := fun f => by
  have hf : hammingNorm (K.checkMatrix.row f) = (K.face f).card := by
    unfold hammingNorm
    congr 1
    ext v
    simp [Matrix.row]
  exact hf ▸ hw f

/-- **Flag fault-tolerant error correction of 2D color codes up to half the distance.** If every
face has at most six vertices and the `X`- and `Z`-distances are at least `2 t + 1`, measuring
every face as an `X`- and as a `Z`-check with the schedule for its weight, in blocks of
`(t + 1)²` rounds and at most `t + 1` blocks, satisfies ECRP and ECCP for `t` faults. -/
theorem flagShorEC_isFTEC [Nonempty F] (hw : ∀ f, (K.face f).card ≤ 6) {t : ℕ}
    (hx : ((2 * t + 1 : ℕ) : ℕ∞) ≤ K.toCSSCode.xDistance)
    (hz : ((2 * t + 1 : ℕ) : ℕ∞) ≤ K.toCSSCode.zDistance) :
    (flagShorEC (CSSFlag.gadget K.checkMatrix K.checkMatrix) (Fintype.card F + Fintype.card F)
      (fun j => (CSSFlag.circ K.checkMatrix K.checkMatrix j).pauli)
      (CSSFlag.errors K.checkMatrix K.checkMatrix) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC
      K.toStabCode.hat t :=
  CSSFlag.flagShorEC_isFTEC _ _ _ ((rowWeightLe K hw).mono (by norm_num))
    ((rowWeightLe K hw).mono (by norm_num)) hx hz

open ColorCode2D

/-- **The `[[19, 1, 5]]` color code corrects two faults with flag circuits.** -/
theorem tri19_flagShorEC_isFTEC :
    (flagShorEC (CSSFlag.gadget tri19.checkMatrix tri19.checkMatrix) 18
      (fun j => (CSSFlag.circ tri19.checkMatrix tri19.checkMatrix j).pauli)
      (CSSFlag.errors tri19.checkMatrix tri19.checkMatrix) 2 9 3).IsFTEC
      tri19.toStabCode.hat 2 := by
  rw [show 18 = Fintype.card (Fin 9) + Fintype.card (Fin 9) by simp]
  exact flagShorEC_isFTEC tri19 (by decide) (by rw [tri19_xDistance]; norm_num)
    (by rw [tri19_zDistance]; norm_num)

/-- **The `[[37, 1, 7]]` color code corrects three faults with flag circuits.** -/
theorem tri37_flagShorEC_isFTEC :
    (flagShorEC (CSSFlag.gadget tri37.checkMatrix tri37.checkMatrix) 36
      (fun j => (CSSFlag.circ tri37.checkMatrix tri37.checkMatrix j).pauli)
      (CSSFlag.errors tri37.checkMatrix tri37.checkMatrix) 3 16 4).IsFTEC
      tri37.toStabCode.hat 3 := by
  rw [show 36 = Fintype.card (Fin 18) + Fintype.card (Fin 18) by simp]
  exact flagShorEC_isFTEC tri37 (by decide) (by rw [Tri37Flag.xDistance_eq]; norm_num)
    (by rw [← tri37.isSelfDual.xDistance_eq_zDistance, Tri37Flag.xDistance_eq]; norm_num)

/-- **The `[[61, 1, 9]]` color code corrects four faults with flag circuits.** -/
theorem tri61_flagShorEC_isFTEC :
    (flagShorEC (CSSFlag.gadget tri61.checkMatrix tri61.checkMatrix) 60
      (fun j => (CSSFlag.circ tri61.checkMatrix tri61.checkMatrix j).pauli)
      (CSSFlag.errors tri61.checkMatrix tri61.checkMatrix) 4 25 5).IsFTEC
      tri61.toStabCode.hat 4 := by
  rw [show 60 = Fintype.card (Fin 30) + Fintype.card (Fin 30) by simp]
  exact flagShorEC_isFTEC tri61 (by decide) (by rw [tri61_xDistance]; norm_num)
    (by rw [tri61_zDistance]; norm_num)

/-- **The `[[91, 1, 11]]` color code corrects five faults with flag circuits.** -/
theorem tri91_flagShorEC_isFTEC :
    (flagShorEC (CSSFlag.gadget tri91.checkMatrix tri91.checkMatrix) 90
      (fun j => (CSSFlag.circ tri91.checkMatrix tri91.checkMatrix j).pauli)
      (CSSFlag.errors tri91.checkMatrix tri91.checkMatrix) 5 36 6).IsFTEC
      tri91.toStabCode.hat 5 := by
  rw [show 90 = Fintype.card (Fin 45) + Fintype.card (Fin 45) by simp]
  exact flagShorEC_isFTEC tri91 (by decide) (by rw [tri91_xDistance]; norm_num)
    (by rw [tri91_zDistance]; norm_num)

end ColorFlag

end PauliFrame
