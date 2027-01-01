/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.T177
import FTQCLean.Codes.Quantum.Transversal.QuadraticResidue47

/-!
# A `[[271, 1, 11]]` code with transversal `T`

Doubling (`Doubling.isTE_double`) the quadratic-residue `[[47, 1, 11]]` code `QR47.css` with the
`[[177, 1, 9]]` code `TransversalT177.css` (`47 + 177 = 224 ≡ 0 (mod 8)`) gives a triply-even
`[[271, 1, 11]]` code (`code271`). Since `271 ≡ 7 (mod 8)`, `T^{⊗271}` preserves the code space
and acts as logical `T^7 = T†` up to a global phase; so `(T†)^{⊗271}` acts as logical `T`.

Jain and Albert (arXiv:2408.12752, Table II) list `[[283, 1, 11]]` at distance `11`.

Not proved: that `271` is the least length of a code with transversal `T` and distance `11`.
-/

open Doubling Matrix

namespace TransversalT271

open TransversalT177 (Q177 S177 te177 card177)

theorem sd47 : IsSD QR47.css.C_X 11 :=
  isSD_of_css _ QR47.isSelfDual QR47.isDoublyEven QR47.numLogical QR47.xDistGE

/-- The qubits of the `[[271, 1, 11]]` code. -/
abbrev Q271 := Fin (23 + 24) ⊕ (Fin (23 + 24) ⊕ Q177)

instance : DecidableEq Q271 :=
  inferInstanceAs (DecidableEq (Fin (23 + 24) ⊕ (Fin (23 + 24) ⊕ Q177)))

/-- The `X`-checks of the `[[271, 1, 11]]` code. -/
def S271 : LinearCode F2 Q271 := double QR47.css.C_X S177

theorem card271 : Fintype.card Q271 = 271 := by simp

theorem te271 : IsTE S271 11 :=
  isTE_double sd47 te177 (by rw [card177]; simp) le_rfl le_rfl

/-- The `[[271, 1, 11]]` code. -/
def css : CSSCode Q271 := toCSS S271

/-- **The distance is `11`.** -/
theorem distance : css.toStabCode.distance = 11 := by
  rw [CSSCode.distance_toStabCode]
  have hx : (11 : ℕ∞) ≤ css.xDistance := CSSCode.le_xDistance_iff.2 (xDistGE_toCSS te271)
  have hz : (11 : ℕ∞) ≤ css.zDistance := CSSCode.le_zDistance_iff.2 (zDistGE_toCSS te271)
  have hwt : hammingNorm (Sum.elim QR47.logicalX 0 : Q271 → F2) = 11 := by
    rw [F2.hammingNorm_sumElim, hammingNorm_zero, add_zero, QR47.hammingNorm_logicalX]
  have hle := zDistance_toCSS_le (S := S271) (sumElim_mem_dual_double QR47.logicalX_mem_dual)
    (by rw [hwt])
  rw [hwt] at hle
  exact le_antisymm (min_le_of_right_le hle) (le_min hx hz)

/-- **A `[[271, 1, 11]]` code with transversal `T`.** The CSS code `css` on `271` qubits encodes one
qubit with distance `11`; `T^{⊗271}` preserves its code space and, up to the global phase
`e^{-271 i π / 8}`, fixes `|0_L⟩` and multiplies `|1_L⟩` by `e^{7 i π / 4}`: it acts as
logical `T† = T^7`. -/
theorem code271 :
    Fintype.card Q271 = 271 ∧ css.toStabCode.numLogical = 1 ∧ css.toStabCode.distance = 11 ∧
      (∀ ψ ∈ css.toStabCode.codeSpace,
        Clifford.transversalT Q271 *ᵥ ψ ∈ css.toStabCode.codeSpace) ∧
      Clifford.transversalT Q271 *ᵥ css.cosetState 0 =
        Complex.exp (-(Fintype.card Q271 : ℂ) * (Real.pi / 8) * Complex.I) • css.cosetState 0 ∧
      Clifford.transversalT Q271 *ᵥ css.cosetState 1 =
        (Complex.exp (-(Fintype.card Q271 : ℂ) * (Real.pi / 8) * Complex.I) *
          Complex.exp ((7 : ℂ) * (Real.pi / 4) * Complex.I)) • css.cosetState 1 := by
  refine ⟨card271, numLogical_toCSS te271.one_notMem, distance,
    fun _ hψ => map_codeSpace_transversalT te271.eight_dvd hψ, ?_, ?_⟩
  · rw [show css = toCSS S271 from rfl,
      transversalT_mulVec_cosetState te271.eight_dvd (Submodule.zero_mem _), hammingNorm_zero,
      Nat.cast_zero, zero_mul, zero_mul, Complex.exp_zero, mul_one]
  · rw [show css = toCSS S271 from rfl,
      transversalT_mulVec_cosetState te271.eight_dvd one_mem_dual_C_Z]
    have hw : hammingNorm (1 : Q271 → F2) % 8 = 7 % 8 := by
      have h0 := hammingNorm_one_add_add_hammingNorm (0 : Q271 → F2)
      rw [add_zero, hammingNorm_zero, add_zero, card271] at h0
      omega
    rw [Complex.exp_pi_div_four_eq hw]
    push_cast
    rfl

end TransversalT271
