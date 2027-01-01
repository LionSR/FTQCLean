/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.DoublyEvenDual
import FTQCLean.FT.Transversal.CSSGates

/-!
# Transversal `H` and `S` on quantum codes from dual-containing cyclic codes of odd length

Steane, *Efficient fault-tolerant quantum computing*, arXiv:quant-ph/9809054, §4, uses his
conjecture on BCH codes ("I conjecture that the dual of a BCH code of length 2^m −1 is doubly
even whenever the code contains its dual") to give quantum BCH codes, such as `[[255, 143, 15]]`,
the transversal gates of his Lemma 4. The conjecture is proved in
`FTQCLean.Classical.Cyclic.DoublyEvenDual` for every binary cyclic code of odd length.

Here it is combined with the library's transversal-gate theorems for self-dual, doubly-even CSS
codes (`CSSCode.IsSelfDual.map_codeSpace_transversalH`,
`CSSCode.IsSelfDual.map_codeSpace_transversalS`, Gottesman §12.1).

## Main statements

* `CyclicCode.dualCSS`: the CSS code with `C_X = C_Z = C^⊥`, for a binary code `C ⊇ C^⊥`.
* `CyclicCode.dualCSS_isDoublyEven`: for `C` cyclic of odd length, it is doubly even.
* `CyclicCode.dualCSS_transversalH`, `CyclicCode.dualCSS_transversalS`: `H^{⊗ n}` and
  `S^{⊗ n}` map its stabilizer group, and its code space, onto themselves.
* `CyclicCode.steane_bch_transversalS`: the same for Steane's quantum BCH codes,
  `n = 2^m − 1`.

## What is not proved

* Only that `H^{⊗ n}` and `S^{⊗ n}` are gadgets (they preserve the code), not which logical gate
  they perform; and the two-block transversal `CNOT`, which every CSS code has, is not restated
  here.
* The parameters of any particular quantum BCH code, such as `[[255, 143, 15]]`, are not
  computed.
-/

namespace CyclicCode

open CSSCode

variable {n : ℕ} [NeZero n]

/-- The dual of a dual-containing code is weakly self-dual. -/
theorem dual_isWeaklySelfDual {C : LinearCode F2 (ZMod n)} (hdc : C.dual ≤ C) :
    C.dual.IsWeaklySelfDual := by
  rw [LinearCode.IsWeaklySelfDual, LinearCode.dual_dual]
  exact hdc

/-- The CSS code with `C_X = C_Z = C^⊥`, for a binary code `C` containing its dual (Steane's
construction). -/
noncomputable def dualCSS (C : LinearCode F2 (ZMod n)) (hdc : C.dual ≤ C) : CSSCode (ZMod n) :=
  ofWeaklySelfDual C.dual (dual_isWeaklySelfDual hdc)

theorem dualCSS_isSelfDual (C : LinearCode F2 (ZMod n)) (hdc : C.dual ≤ C) :
    (dualCSS C hdc).IsSelfDual :=
  isSelfDual_ofWeaklySelfDual _ _

/-- For a dual-containing binary cyclic code of odd length, the CSS code is doubly even. -/
theorem dualCSS_isDoublyEven (hn : Odd n) {C : LinearCode F2 (ZMod n)} (hC : IsCyclic C)
    (hdc : C.dual ≤ C) : (dualCSS C hdc).IsDoublyEven :=
  fun _ hy => four_dvd_hammingNorm_dual hn hC hdc hy

/-- **Transversal Hadamard.** `H^{⊗ n}` preserves the stabilizer group and the code space of the
CSS code of any binary code containing its dual. -/
theorem dualCSS_transversalH (C : LinearCode F2 (ZMod n)) (hdc : C.dual ≤ C) :
    (dualCSS C hdc).toStabCode.mapAut (PauliAut.transversalH (ZMod n)) =
        (dualCSS C hdc).toStabCode ∧
      (dualCSS C hdc).toStabCode.codeSpace.map (Clifford.transversalH (ZMod n)).mulVecLin =
        (dualCSS C hdc).toStabCode.codeSpace :=
  ⟨(dualCSS_isSelfDual C hdc).mapAut_transversalH,
    (dualCSS_isSelfDual C hdc).map_codeSpace_transversalH⟩

/-- **Transversal phase gate.** For a dual-containing binary cyclic code of odd length, `S^{⊗ n}`
preserves the stabilizer group and the code space of its CSS code. -/
theorem dualCSS_transversalS (hn : Odd n) {C : LinearCode F2 (ZMod n)} (hC : IsCyclic C)
    (hdc : C.dual ≤ C) :
    (dualCSS C hdc).toStabCode.mapAut (PauliAut.transversalS (ZMod n)) =
        (dualCSS C hdc).toStabCode ∧
      (dualCSS C hdc).toStabCode.codeSpace.map (Clifford.transversalS (ZMod n)).mulVecLin =
        (dualCSS C hdc).toStabCode.codeSpace :=
  ⟨(dualCSS_isSelfDual C hdc).mapAut_transversalS (dualCSS_isDoublyEven hn hC hdc),
    (dualCSS_isSelfDual C hdc).map_codeSpace_transversalS (dualCSS_isDoublyEven hn hC hdc)⟩

variable {L : Type*} [Field L] [Algebra F2 L]

/-- **Steane's quantum BCH codes have transversal `S`** (the use of his conjecture in
arXiv:quant-ph/9809054, §4): for a BCH code of length `2^m − 1` containing its dual, `S^{⊗ n}`
preserves the code space of its CSS code. Transversal `H` holds by `dualCSS_transversalH`. -/
theorem steane_bch_transversalS {m : ℕ} (hm : 1 ≤ m) [NeZero (2 ^ m - 1)] (α : L) (b δ : ℕ)
    (hdc : (gen (2 ^ m - 1) (bchGen F2 α b δ)).dual ≤ gen (2 ^ m - 1) (bchGen F2 α b δ)) :
    (dualCSS _ hdc).toStabCode.codeSpace.map
        (Clifford.transversalS (ZMod (2 ^ m - 1))).mulVecLin =
      (dualCSS _ hdc).toStabCode.codeSpace := by
  have hn : Odd (2 ^ m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨2 ^ k - 1, ?_⟩
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ]
    omega
  exact (dualCSS_transversalS hn (isCyclic_gen _) hdc).2

end CyclicCode
