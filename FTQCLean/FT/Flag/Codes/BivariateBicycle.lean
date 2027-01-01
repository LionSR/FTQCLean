/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Codes.TwoBlock
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code72
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code90
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code108
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code144

/-!
# Flag error correction of the bivariate bicycle codes `[[72, 12, 6]]`, `[[90, 8, 10]]`,
`[[108, 8, 10]]` and `[[144, 12, 12]]`

The four bivariate bicycle codes of Bravyi et al. whose distances are certified in
`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code72`,
`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code90`,
`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code108` and
`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code144` have distance at least six and checks of
weight six. Measuring every check with two interleaved flags (`PauliFrame.TwoBlockFlag.circ`), the
block-restart protocol with blocks of nine rounds and at most three blocks corrects two faults (ECRP
and ECCP, Gottesman's Definitions 10.17–10.18), by
`PauliFrame.TwoBlockFlag.bivariateBicycle_flagShorEC_isFTEC`. With three flags on every check
(`threeFlagSix`) the protocol corrects up to half the distance
(`PauliFrame.TwoBlockFlag.bivariateBicycle_sched_flagShorEC_isFTEC`): two faults on the
`[[72, 12, 6]]` code, four faults on the two codes of distance ten and five faults on the gross code
`[[144, 12, 12]]`, in each case the most its distance allows.

## Main statements

* `PauliFrame.BB72Flag.flagShorEC_isFTEC`: the `[[72, 12, 6]]` code, two faults, two flags.
* `PauliFrame.BB90Flag.flagShorEC_isFTEC`: the `[[90, 8, 10]]` code, two faults, two flags.
* `PauliFrame.BB108Flag.flagShorEC_isFTEC`: the `[[108, 8, 10]]` code, two faults, two flags.
* `PauliFrame.BB72Flag.threeFlag_flagShorEC_isFTEC`: the `[[72, 12, 6]]` code, two faults,
  three flags.
* `PauliFrame.BB90Flag.threeFlag_flagShorEC_isFTEC`: the `[[90, 8, 10]]` code, four faults.
* `PauliFrame.BB108Flag.threeFlag_flagShorEC_isFTEC`: the `[[108, 8, 10]]` code, four faults.
* `PauliFrame.BB144Flag.threeFlag_flagShorEC_isFTEC`: the `[[144, 12, 12]]` gross code, five
  faults.

Sources: S. Bravyi et al., *High-threshold and low-overhead fault-tolerant quantum memory*,
Nature 627, 778 (2024), Table 1; C. Chamberland, M. E. Beverland, *Flag fault-tolerant error
correction with arbitrary distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace BB72Flag

/-- The terms of `A = x³ + y + y²`. -/
def a : Fin 3 → ZMod 6 × ZMod 6 := ![(3, 0), (0, 1), (0, 2)]

/-- The terms of `B = y³ + x + x²`. -/
def b : Fin 3 → ZMod 6 × ZMod 6 := ![(0, 3), (1, 0), (2, 0)]

theorem a_injective : Function.Injective a := by decide

theorem b_injective : Function.Injective b := by decide

/-- **Flag fault-tolerant error correction of the `[[72, 12, 6]]` bivariate bicycle code for two
faults**: its `72` checks are measured with two interleaved flags each. -/
theorem flagShorEC_isFTEC :
    (flagShorEC (fun j => (TwoBlockFlag.circ a_injective b_injective j).twoFlagGadget) 72
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).pauli)
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).twoFlagErrors) 2 9 3).IsFTEC
      BB72.css.toStabCode.hat 2 :=
  TwoBlockFlag.bivariateBicycle_flagShorEC_isFTEC a_injective b_injective (by decide) (by decide)
    (by rw [← BB72.css, BB72.xDistance]) (by rw [← BB72.css, BB72.zDistance])

/-- **Flag fault-tolerant error correction of the `[[72, 12, 6]]` bivariate bicycle code for two
faults** with three flags on every check (`threeFlagSix`), in blocks of 9 rounds and at
most 3 blocks. -/
theorem threeFlag_flagShorEC_isFTEC :
    (flagShorEC (fun j => (TwoBlockFlag.circ a_injective b_injective j).schedGadget threeFlagSix)
      72 (fun j => (TwoBlockFlag.circ a_injective b_injective j).pauli)
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).schedErrors threeFlagSix) 2
      9 3).IsFTEC BB72.css.toStabCode.hat 2 :=
  TwoBlockFlag.bivariateBicycle_sched_flagShorEC_isFTEC (t := 2) a_injective b_injective
    (by decide) (by decide) (by rw [← BB72.css, BB72.xDistance]; norm_num)
    (by rw [← BB72.css, BB72.zDistance]; norm_num)

end BB72Flag

namespace BB90Flag

/-- The terms of `A = x⁹ + y + y²`. -/
def a : Fin 3 → ZMod 15 × ZMod 3 := ![(9, 0), (0, 1), (0, 2)]

/-- The terms of `B = 1 + x² + x⁷`. -/
def b : Fin 3 → ZMod 15 × ZMod 3 := ![(0, 0), (2, 0), (7, 0)]

theorem a_injective : Function.Injective a := by decide

theorem b_injective : Function.Injective b := by decide

/-- **Flag fault-tolerant error correction of the `[[90, 8, 10]]` bivariate bicycle code for two
faults**: its `90` checks are measured with two interleaved flags each. -/
theorem flagShorEC_isFTEC :
    (flagShorEC (fun j => (TwoBlockFlag.circ a_injective b_injective j).twoFlagGadget) 90
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).pauli)
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).twoFlagErrors) 2 9 3).IsFTEC
      BB90.css.toStabCode.hat 2 :=
  TwoBlockFlag.bivariateBicycle_flagShorEC_isFTEC a_injective b_injective (by decide) (by decide)
    (by rw [← BB90.css, BB90.xDistance]; norm_num) (by rw [← BB90.css, BB90.zDistance]; norm_num)

/-- **Flag fault-tolerant error correction of the `[[90, 8, 10]]` bivariate bicycle code for four
faults** with three flags on every check (`threeFlagSix`), in blocks of 25 rounds and at
most 5 blocks. -/
theorem threeFlag_flagShorEC_isFTEC :
    (flagShorEC (fun j => (TwoBlockFlag.circ a_injective b_injective j).schedGadget threeFlagSix)
      90 (fun j => (TwoBlockFlag.circ a_injective b_injective j).pauli)
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).schedErrors threeFlagSix) 4
      25 5).IsFTEC BB90.css.toStabCode.hat 4 :=
  TwoBlockFlag.bivariateBicycle_sched_flagShorEC_isFTEC (t := 4) a_injective b_injective
    (by decide) (by decide) (by rw [← BB90.css, BB90.xDistance]; norm_num)
    (by rw [← BB90.css, BB90.zDistance]; norm_num)

end BB90Flag

namespace BB108Flag

/-- The terms of `A = x³ + y + y²`. -/
def a : Fin 3 → ZMod 9 × ZMod 6 := ![(3, 0), (0, 1), (0, 2)]

/-- The terms of `B = y³ + x + x²`. -/
def b : Fin 3 → ZMod 9 × ZMod 6 := ![(0, 3), (1, 0), (2, 0)]

theorem a_injective : Function.Injective a := by decide

theorem b_injective : Function.Injective b := by decide

/-- **Flag fault-tolerant error correction of the `[[108, 8, 10]]` bivariate bicycle code for two
faults**: its `108` checks are measured with two interleaved flags each. -/
theorem flagShorEC_isFTEC :
    (flagShorEC (fun j => (TwoBlockFlag.circ a_injective b_injective j).twoFlagGadget) 108
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).pauli)
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).twoFlagErrors) 2 9 3).IsFTEC
      BB108.css.toStabCode.hat 2 :=
  TwoBlockFlag.bivariateBicycle_flagShorEC_isFTEC a_injective b_injective (by decide) (by decide)
    (by rw [← BB108.css, BB108.xDistance]; norm_num)
    (by rw [← BB108.css, BB108.zDistance]; norm_num)

/-- **Flag fault-tolerant error correction of the `[[108, 8, 10]]` bivariate bicycle code for four
faults** with three flags on every check (`threeFlagSix`), in blocks of 25 rounds and at
most 5 blocks. -/
theorem threeFlag_flagShorEC_isFTEC :
    (flagShorEC (fun j => (TwoBlockFlag.circ a_injective b_injective j).schedGadget threeFlagSix)
      108 (fun j => (TwoBlockFlag.circ a_injective b_injective j).pauli)
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).schedErrors threeFlagSix) 4
      25 5).IsFTEC BB108.css.toStabCode.hat 4 :=
  TwoBlockFlag.bivariateBicycle_sched_flagShorEC_isFTEC (t := 4) a_injective b_injective
    (by decide) (by decide) (by rw [← BB108.css, BB108.xDistance]; norm_num)
    (by rw [← BB108.css, BB108.zDistance]; norm_num)

end BB108Flag

namespace BB144Flag

/-- The terms of `A = x³ + y + y²`. -/
def a : Fin 3 → ZMod 12 × ZMod 6 := ![(3, 0), (0, 1), (0, 2)]

/-- The terms of `B = y³ + x + x²`. -/
def b : Fin 3 → ZMod 12 × ZMod 6 := ![(0, 3), (1, 0), (2, 0)]

theorem a_injective : Function.Injective a := by decide

theorem b_injective : Function.Injective b := by decide

/-- **Flag fault-tolerant error correction of the `[[144, 12, 12]]` gross code for five faults**
with three flags on every check (`threeFlagSix`), in blocks of 36 rounds and at most 6 blocks. -/
theorem threeFlag_flagShorEC_isFTEC :
    (flagShorEC (fun j => (TwoBlockFlag.circ a_injective b_injective j).schedGadget threeFlagSix)
      144 (fun j => (TwoBlockFlag.circ a_injective b_injective j).pauli)
      (fun j => (TwoBlockFlag.circ a_injective b_injective j).schedErrors threeFlagSix) 5
      36 6).IsFTEC GrossCode.css.toStabCode.hat 5 :=
  TwoBlockFlag.bivariateBicycle_sched_flagShorEC_isFTEC (t := 5) a_injective b_injective
    (by decide) (by decide) (by rw [← GrossCode.css, BB144.xDistance]; norm_num)
    (by rw [← GrossCode.css, BB144.zDistance]; norm_num)

end BB144Flag

end PauliFrame
