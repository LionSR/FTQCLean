/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.Doubling
import FTQCLean.Codes.Quantum.Transversal.DoublyEven41
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode
import FTQCLean.FT.Flag.Codes.Golay

/-!
# A `[[177, 1, 9]]` code with transversal `T`

Jain and Albert (arXiv:2408.12752, Table II) obtain triply-even codes with transversal `T` by
repeated doubling (`Doubling.isTE_double`): `[[15, 1, 3]]`, `[[49, 1, 5]]`, `[[95, 1, 7]]` and, at
distance `9`, `[[189, 1, 9]]`. Doubling the `[[41, 1, 9]]` self-dual doubly-even code
`DoublyEven41.css` with their `[[95, 1, 7]]` code gives a `[[177, 1, 9]]` code on which
`T^{⊗177}` preserves the code space and acts as logical `T` (`code177`).

The chain, with `[[1, 1, 1]]` the code with no checks on one qubit:

* `[[15, 1, 3]]`  = doubling of `[[7, 1, 3]]` (Steane, `tri7`) and `[[1, 1, 1]]`;
* `[[49, 1, 5]]`  = doubling of `[[17, 1, 5]]` (`tri17`) and `[[15, 1, 3]]`;
* `[[95, 1, 7]]`  = doubling of `[[23, 1, 7]]` (Golay, `PauliFrame.GolayFlag.css`) and
  `[[49, 1, 5]]`;
* `[[177, 1, 9]]` = doubling of `[[41, 1, 9]]` (`DoublyEven41.css`) and `[[95, 1, 7]]`.

Not proved: that `177` is the least length of a code with transversal `T` and distance `9`.
-/

open Doubling Matrix

namespace TransversalT177

/-! ### The inputs -/

theorem sd7 : IsSD ColorCode2D.tri7.toCSSCode.C_X 3 :=
  isSD_of_css _ ColorCode2D.tri7.isSelfDual ColorCode2D.tri7_isDoublyEven
    ColorCode2D.tri7_numLogical
    (by rw [← CSSCode.le_xDistance_iff, ColorCode2D.tri7_xDistance]; rfl)

theorem sd17 : IsSD ColorCode2D.tri17.toCSSCode.C_X 5 :=
  isSD_of_css _ ColorCode2D.tri17.isSelfDual ColorCode2D.tri17_isDoublyEven
    ColorCode2D.tri17_numLogical
    (by rw [← CSSCode.le_xDistance_iff, ColorCode2D.tri17_xDistance]; rfl)

theorem golay_four_dvd_row (i : Fin 11) :
    4 ∣ hammingNorm (PauliFrame.GolayFlag.checkMatrix.row i) := by
  revert i
  decide +kernel

theorem golay_isDoublyEven : PauliFrame.GolayFlag.css.IsDoublyEven := by
  intro x hx
  exact four_dvd_hammingNorm_of_span (S := Set.range PauliFrame.GolayFlag.checkMatrix.row)
    (show PauliFrame.GolayFlag.css.IsSelfDual from rfl).isWeaklySelfDual_C_X
    (by rintro _ ⟨i, rfl⟩; exact golay_four_dvd_row i) x hx

theorem sd23 : IsSD PauliFrame.GolayFlag.css.C_X 7 :=
  isSD_of_css _ (show PauliFrame.GolayFlag.css.IsSelfDual from rfl) golay_isDoublyEven
    PauliFrame.GolayFlag.numLogical
    PauliFrame.GolayFlag.xDistGE

theorem sd41 : IsSD DoublyEven41.css.C_X 9 :=
  isSD_of_css _ DoublyEven41.isSelfDual DoublyEven41.isDoublyEven DoublyEven41.numLogical
    DoublyEven41.xDistGE

/-! ### The chain -/

/-- The qubits of the `[[15, 1, 3]]` code. -/
abbrev Q15 := Fin 7 ⊕ (Fin 7 ⊕ Unit)
/-- The qubits of the `[[49, 1, 5]]` code. -/
abbrev Q49 := Fin 17 ⊕ (Fin 17 ⊕ Q15)
/-- The qubits of the `[[95, 1, 7]]` code. -/
abbrev Q95 := Fin 23 ⊕ (Fin 23 ⊕ Q49)
/-- The qubits of the `[[177, 1, 9]]` code. -/
abbrev Q177 := Fin (20 + 21) ⊕ (Fin (20 + 21) ⊕ Q95)

instance : DecidableEq Q15 := inferInstanceAs (DecidableEq (Fin 7 ⊕ (Fin 7 ⊕ Unit)))
instance : DecidableEq Q49 := inferInstanceAs (DecidableEq (Fin 17 ⊕ (Fin 17 ⊕ Q15)))
instance : DecidableEq Q95 := inferInstanceAs (DecidableEq (Fin 23 ⊕ (Fin 23 ⊕ Q49)))
instance : DecidableEq Q177 :=
  inferInstanceAs (DecidableEq (Fin (20 + 21) ⊕ (Fin (20 + 21) ⊕ Q95)))

/-- The `X`-checks of the `[[15, 1, 3]]` code. -/
def S15 : LinearCode F2 Q15 := double ColorCode2D.tri7.toCSSCode.C_X ⊥
/-- The `X`-checks of the `[[49, 1, 5]]` code. -/
def S49 : LinearCode F2 Q49 := double ColorCode2D.tri17.toCSSCode.C_X S15
/-- The `X`-checks of the `[[95, 1, 7]]` code. -/
def S95 : LinearCode F2 Q95 := double PauliFrame.GolayFlag.css.C_X S49
/-- The `X`-checks of the `[[177, 1, 9]]` code. -/
def S177 : LinearCode F2 Q177 := double DoublyEven41.css.C_X S95

theorem card15 : Fintype.card Q15 = 15 := by simp
theorem card49 : Fintype.card Q49 = 49 := by simp
theorem card95 : Fintype.card Q95 = 95 := by simp
theorem card177 : Fintype.card Q177 = 177 := by simp

theorem te15 : IsTE S15 3 :=
  isTE_double sd7 isTE_bot (by simp) le_rfl le_rfl

theorem te49 : IsTE S49 5 :=
  isTE_double sd17 te15 (by rw [card15]; simp) le_rfl le_rfl

theorem te95 : IsTE S95 7 :=
  isTE_double sd23 te49 (by rw [card49]; simp) le_rfl le_rfl

theorem te177 : IsTE S177 9 :=
  isTE_double sd41 te95 (by rw [card95]; simp) le_rfl le_rfl

/-- The `[[177, 1, 9]]` code. -/
def css : CSSCode Q177 := toCSS S177

/-- **The distance is `9`.** -/
theorem distance : css.toStabCode.distance = 9 := by
  rw [CSSCode.distance_toStabCode]
  have hx : (9 : ℕ∞) ≤ css.xDistance := CSSCode.le_xDistance_iff.2 (xDistGE_toCSS te177)
  have hz : (9 : ℕ∞) ≤ css.zDistance := CSSCode.le_zDistance_iff.2 (zDistGE_toCSS te177)
  have hw : DoublyEven41.logicalX ∈ DoublyEven41.css.C_X.dual := by
    rw [show DoublyEven41.css.C_X = LinearCode.ofGenerator DoublyEven41.G from rfl,
      LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    decide +kernel
  have hwt : hammingNorm (Sum.elim DoublyEven41.logicalX 0 : Q177 → F2) = 9 := by
    rw [F2.hammingNorm_sumElim, hammingNorm_zero, add_zero]
    decide +kernel
  have hle := zDistance_toCSS_le (S := S177) (sumElim_mem_dual_double hw) (by rw [hwt])
  rw [hwt] at hle
  exact le_antisymm (min_le_of_right_le hle) (le_min hx hz)

/-- **A `[[177, 1, 9]]` code with transversal `T`.** The CSS code `css` on `177` qubits encodes one
qubit with distance `9`; `T^{⊗177}` preserves its code space and acts as logical `T`: up to the
global phase `e^{-177 i π / 8}` it fixes `|0_L⟩` and multiplies `|1_L⟩` by `e^{i π / 4}`. -/
theorem code177 :
    Fintype.card Q177 = 177 ∧ css.toStabCode.numLogical = 1 ∧ css.toStabCode.distance = 9 ∧
      (∀ ψ ∈ css.toStabCode.codeSpace,
        Clifford.transversalT Q177 *ᵥ ψ ∈ css.toStabCode.codeSpace) ∧
      Clifford.transversalT Q177 *ᵥ css.cosetState 0 =
        Complex.exp (-(Fintype.card Q177 : ℂ) * (Real.pi / 8) * Complex.I) • css.cosetState 0 ∧
      Clifford.transversalT Q177 *ᵥ css.cosetState 1 =
        (Complex.exp (-(Fintype.card Q177 : ℂ) * (Real.pi / 8) * Complex.I) *
          Complex.exp ((Real.pi / 4 : ℂ) * Complex.I)) • css.cosetState 1 :=
  ⟨card177, numLogical_toCSS te177.one_notMem, distance,
    fun _ hψ => map_codeSpace_transversalT te177.eight_dvd hψ,
    transversalT_logical te177.eight_dvd (by rw [card177])⟩

end TransversalT177
