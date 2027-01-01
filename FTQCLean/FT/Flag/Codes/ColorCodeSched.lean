/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Codes.CSSSched
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode.Tri31
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode.Tri37
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode.Tri49
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode.Tri61
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode.Tri91

/-!
# Flag error correction of 2D color codes up to half the distance

Every face of a 2D color complex is measured, once as an `X`-check and once as a `Z`-check, by a
flag circuit with a schedule for its weight. The block-restart protocol then corrects `t` faults
whenever the `X`- and `Z`-distances are at least `2 t + 1`, for every order of the gates inside the
faces:

* with the schedules `CSSFlag.sched`, for faces of at most seven vertices and every `t`
  (`PauliFrame.ColorFlag.flagShorEC_isFTEC`);
* with any schedule for one face size `v ≤ 2 t + 3` that satisfies the core for `t` faults
  (`PauliFrame.ColorFlag.flagShorEC_isFTEC_update`).

The second statement needs fewer flags on the hexagons for two faults, and it covers the octagons of
the `4.8.8` codes.

## Main statements

* `PauliFrame.ColorFlag.tri19_flagShorEC_isFTEC`, `PauliFrame.ColorFlag.tri37_flagShorEC_isFTEC`,
  `PauliFrame.ColorFlag.tri61_flagShorEC_isFTEC`, `PauliFrame.ColorFlag.tri91_flagShorEC_isFTEC`:
  the triangular `6.6.6` codes of distance `5`, `7`, `9` and `11`, with three flags on the hexagons.
* `PauliFrame.ColorFlag.tri19_twoFlags_flagShorEC_isFTEC`: the `[[19, 1, 5]]` code with two flags on
  the hexagons.
* `PauliFrame.ColorFlag.tri31_flagShorEC_isFTEC`, `PauliFrame.ColorFlag.tri49_flagShorEC_isFTEC`:
  the triangular `4.8.8` codes of distance `7` and `9`, with four and five flags on the octagons.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace ColorFlag

open CSSFlag

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
  (K : ColorComplex2D V F)

/-- **Flag fault-tolerant error correction of 2D color codes up to half the distance.** If every
face has at most seven vertices and the `X`- and `Z`-distances are at least `2 t + 1`, measuring
every face as an `X`- and as a `Z`-check with the schedule for its weight, in blocks of
`(t + 1)²` rounds and at most `t + 1` blocks, satisfies ECRP and ECCP for `t` faults. -/
theorem flagShorEC_isFTEC [Nonempty F] (e : Order K.checkMatrix K.checkMatrix)
    (hw : ∀ f, #(K.face f) ≤ 7) {t : ℕ}
    (hx : ((2 * t + 1 : ℕ) : ℕ∞) ≤ K.toCSSCode.xDistance)
    (hz : ((2 * t + 1 : ℕ) : ℕ∞) ≤ K.toCSSCode.zDistance) :
    (flagShorEC (gadget sched e) (Fintype.card F + Fintype.card F) (fun j => (circ e j).pauli)
      (errors sched e) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC K.toStabCode.hat t :=
  CSSFlag.flagShorEC_isFTEC e _ (fun f => (K.hammingNorm_checkMatrix_row f).trans_le (hw f))
    (fun f => (K.hammingNorm_checkMatrix_row f).trans_le (hw f)) hx hz

/-- The same with a schedule `σ` on the faces with `v ≤ 2 t + 3` vertices that satisfies the core
for `t` faults. -/
theorem flagShorEC_isFTEC_update [Nonempty F] (e : Order K.checkMatrix K.checkMatrix)
    {t v nf nc : ℕ} {σ : FlagSchedule v nf nc} (hσ : σ.Core t) (hv : v ≤ 2 * t + 3)
    (hw : ∀ f, #(K.face f) ≤ 7 ∨ #(K.face f) = v)
    (hx : ((2 * t + 1 : ℕ) : ℕ∞) ≤ K.toCSSCode.xDistance)
    (hz : ((2 * t + 1 : ℕ) : ℕ∞) ≤ K.toCSSCode.zDistance) :
    (flagShorEC (gadget (Function.update sched v ⟨nf, nc, σ⟩) e)
      (Fintype.card F + Fintype.card F) (fun j => (circ e j).pauli)
      (errors (Function.update sched v ⟨nf, nc, σ⟩) e) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC
      K.toStabCode.hat t :=
  have h f : hammingNorm (K.checkMatrix.row f) ≤ 7 ∨ hammingNorm (K.checkMatrix.row f) = v :=
    K.hammingNorm_checkMatrix_row f ▸ hw f
  CSSFlag.flagShorEC_isFTEC_update e _ hσ hv h h hx hz

open ColorCode2D

/-- **The `[[19, 1, 5]]` color code corrects two faults with flag circuits.** -/
theorem tri19_flagShorEC_isFTEC (e : Order tri19.checkMatrix tri19.checkMatrix) :
    (flagShorEC (gadget sched e) 18 (fun j => (circ e j).pauli) (errors sched e) 2 9
      3).IsFTEC tri19.toStabCode.hat 2 := by
  rw [show 18 = Fintype.card (Fin 9) + Fintype.card (Fin 9) by simp]
  exact flagShorEC_isFTEC tri19 e (by decide) (by rw [tri19_xDistance]; norm_num)
    (by rw [tri19_zDistance]; norm_num)

/-- **The `[[37, 1, 7]]` color code corrects three faults with flag circuits.** -/
theorem tri37_flagShorEC_isFTEC (e : Order tri37.checkMatrix tri37.checkMatrix) :
    (flagShorEC (gadget sched e) 36 (fun j => (circ e j).pauli) (errors sched e) 3 16
      4).IsFTEC tri37.toStabCode.hat 3 := by
  rw [show 36 = Fintype.card (Fin 18) + Fintype.card (Fin 18) by simp]
  exact flagShorEC_isFTEC tri37 e (by decide) (by rw [tri37_xDistance]; norm_num)
    (by rw [tri37_zDistance]; norm_num)

/-- **The `[[61, 1, 9]]` color code corrects four faults with flag circuits.** -/
theorem tri61_flagShorEC_isFTEC (e : Order tri61.checkMatrix tri61.checkMatrix) :
    (flagShorEC (gadget sched e) 60 (fun j => (circ e j).pauli) (errors sched e) 4 25
      5).IsFTEC tri61.toStabCode.hat 4 := by
  rw [show 60 = Fintype.card (Fin 30) + Fintype.card (Fin 30) by simp]
  exact flagShorEC_isFTEC tri61 e (by decide) (by rw [tri61_xDistance]; norm_num)
    (by rw [tri61_zDistance]; norm_num)

/-- **The `[[91, 1, 11]]` color code corrects five faults with flag circuits.** -/
theorem tri91_flagShorEC_isFTEC (e : Order tri91.checkMatrix tri91.checkMatrix) :
    (flagShorEC (gadget sched e) 90 (fun j => (circ e j).pauli) (errors sched e) 5 36
      6).IsFTEC tri91.toStabCode.hat 5 := by
  rw [show 90 = Fintype.card (Fin 45) + Fintype.card (Fin 45) by simp]
  exact flagShorEC_isFTEC tri91 e (by decide) (by rw [tri91_xDistance]; norm_num)
    (by rw [tri91_zDistance]; norm_num)

/-- **The `[[19, 1, 5]]` color code corrects two faults with two flags on the hexagons**, and one
flag on the faces of weight four. -/
theorem tri19_twoFlags_flagShorEC_isFTEC (e : Order tri19.checkMatrix tri19.checkMatrix) :
    (flagShorEC (gadget (Function.update sched 6 ⟨2, 4, twoFlagSix⟩) e) 18
      (fun j => (circ e j).pauli)
      (errors (Function.update sched 6 ⟨2, 4, twoFlagSix⟩) e) 2 9 3).IsFTEC
      tri19.toStabCode.hat 2 := by
  rw [show 18 = Fintype.card (Fin 9) + Fintype.card (Fin 9) by simp]
  exact flagShorEC_isFTEC_update tri19 e twoFlagSix_core (by norm_num) (by decide)
    (by rw [tri19_xDistance]; norm_num) (by rw [tri19_zDistance]; norm_num)

/-- **The `[[31, 1, 7]]` color code corrects three faults with four flags on the octagons**, and
one flag on
the faces of weight four. -/
theorem tri31_flagShorEC_isFTEC (e : Order tri31.checkMatrix tri31.checkMatrix) :
    (flagShorEC (gadget (Function.update sched 8 ⟨4, 8, fourFlagEight⟩) e) 30
      (fun j => (circ e j).pauli)
      (errors (Function.update sched 8 ⟨4, 8, fourFlagEight⟩) e) 3 16 4).IsFTEC
      tri31.toStabCode.hat 3 := by
  rw [show 30 = Fintype.card (Fin 15) + Fintype.card (Fin 15) by simp]
  exact flagShorEC_isFTEC_update tri31 e fourFlagEight_core (by norm_num) (by decide)
    (by rw [tri31_xDistance]; norm_num) (by rw [tri31_zDistance]; norm_num)

/-- **The `[[49, 1, 9]]` color code corrects four faults with five flags on the octagons**, and one
flag on the faces of weight four. -/
theorem tri49_flagShorEC_isFTEC (e : Order tri49.checkMatrix tri49.checkMatrix) :
    (flagShorEC (gadget (Function.update sched 8 ⟨5, 10, fiveFlagEight⟩) e) 48
      (fun j => (circ e j).pauli)
      (errors (Function.update sched 8 ⟨5, 10, fiveFlagEight⟩) e) 4 25 5).IsFTEC
      tri49.toStabCode.hat 4 := by
  rw [show 48 = Fintype.card (Fin 24) + Fintype.card (Fin 24) by simp]
  exact flagShorEC_isFTEC_update tri49 e fiveFlagEight_core (by norm_num) (by decide)
    (by rw [tri49_xDistance]; norm_num) (by rw [tri49_zDistance]; norm_num)

end ColorFlag

end PauliFrame
