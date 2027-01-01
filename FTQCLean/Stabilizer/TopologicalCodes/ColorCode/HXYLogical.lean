/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode.HXY
import FTQCLean.Stabilizer.Hilbert.CodeSpace

/-!
# Transversal `H_XY` on color codes: the face condition, the converse, the logical action

Gidney–Shutty–Jones, *Magic state cultivation*, arXiv:2409.17595, §2.3 and errata: on a color
code with `+1` checks `X(f)`, `Z(f)`, the transversal `H_XY^{⊗n}` preserves the code space iff
every face has `|f| ≡ 0 (mod 4)`; in general `Z(c) H_XY^{⊗n}` preserves it when
`c · f ≡ |f|/2 (mod 2)` for every face, and acts as the logical `H_XY` up to a logical Pauli.
`FTQCLean.Stabilizer.TopologicalCodes.ColorCode.HXY` proves the sufficient direction with the
condition on all of `C_X`. This file adds:

* `HXY.four_dvd_of_span`: the condition `|u| + 2 (c · u) ≡ 0 (mod 4)` on the generators of a
  weakly self-dual code extends to the whole code (it is additive on such a code).
* `HXY.hxy_mem_codeSpace_colorCode_of_faces`: **the face form**: if
  `|f| + 2 (c · f) ≡ 0 (mod 4)` for every face, `Z(c) H_XY^{⊗n}` preserves the code space.
* `HXY.hxy_xMat_mulVec_eq_neg`, `HXY.hxy_not_mem_codeSpace`: **the converse**: if some
  `u ∈ C_X` has `|u| + 2 (c · u) ≡ 2 (mod 4)`, then `X(u)` acts as `-1` on `Z(c) H_XY^{⊗n} ψ` for
  every code vector `ψ`, so no nonzero code vector is mapped into the code space.
* `HXY.hxy_preserves_codeSpace_colorCode_iff`: **the equivalence** for every 2D color code:
  `H_XY^{⊗n}` maps the code space into itself iff every face has size divisible by `4`.
* `HXY.hxy_mulVec_xMat_one`, `HXY.hxy_mulVec_zMat_one`: **the logical action**: with
  `U = Z(c) H_XY^{⊗n}`, `U X(1) = ω^{2n + 4|c|} X(1) Z(1) U` and `U Z(1) = (-1)^n Z(1) U`. For a
  code of odd length with logical operators `X̄ = X(1)`, `Z̄ = Z(1)` (an odd color code) and
  `Ȳ = i X̄ Z̄`, this reads `U X̄ U† = ± Ȳ`, `U Z̄ U† = -Z̄`: the logical `H_XY` up to the logical
  Pauli `Z̄` (the sign is `i^{n-1} (-1)^{|c|}`).
* Instances: `HXY.hxy_mem_codeSpace_tri7` (the Steane code, faces of size `4`),
  `HXY.hxy_not_preserves_tri19` (the `[[19, 1, 5]]` `6.6.6` code, hexagons of size `6`: the
  uncorrected `H_XY^{⊗19}` fails) and `HXY.hxy_mem_codeSpace_tri19` (with `c` the central vertex,
  `Z(c) H_XY^{⊗19}` preserves it).

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §2.3 (transversal `H_XY` on the color code) and its errata.
-/

namespace HXY

open Matrix MagicTwirl RotatedCSS

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **The condition is additive on a weakly self-dual code** (Gidney–Shutty–Jones,
arXiv:2409.17595, §2.3 errata, reduction to the faces): if `|g| + 2 (c · g) ≡ 0 (mod 4)` for the
generators `g` of a weakly self-dual code, the same holds on the whole code. -/
theorem four_dvd_of_span {S : Set (ι → F2)}
    (hWSD : LinearCode.IsWeaklySelfDual (Submodule.span F2 S : LinearCode F2 ι)) (c : ι → F2)
    (hgen : ∀ g ∈ S, 4 ∣ hammingNorm g + 2 * (c ⬝ᵥ g).val) :
    ∀ x ∈ Submodule.span F2 S, 4 ∣ hammingNorm x + 2 * (c ⬝ᵥ x).val := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem g hg => exact hgen g hg
  | zero => simp
  | add a b ha hb iha ihb =>
    have hdot : a ⬝ᵥ b = 0 := LinearCode.isWeaklySelfDual_iff.1 hWSD a ha b hb
    rw [dotProduct_eq_hammingNorm_mul, ZMod.natCast_eq_zero_iff] at hdot
    have hsum := hammingNorm_add_add_two_mul a b
    have hcv : (c ⬝ᵥ (a + b)).val = ((c ⬝ᵥ a).val + (c ⬝ᵥ b).val) % 2 := by
      rw [dotProduct_add, ZMod.val_add]
    have h1 := ZMod.val_lt (c ⬝ᵥ a)
    have h2 := ZMod.val_lt (c ⬝ᵥ b)
    omega
  | smul κ a _ iha =>
    rcases F2.eq_zero_or_eq_one κ with rfl | rfl
    · simp
    · simpa using iha

/-- **Transversal `H_XY` with a `Z(c)` correction, face form** (Gidney–Shutty–Jones,
arXiv:2409.17595, §2.3 errata): on a 2D color code, if `|f| + 2 (c · f) ≡ 0 (mod 4)` for every
face `f`, that is `c · f ≡ |f|/2 (mod 2)`, then `Z(c) H_XY^{⊗n}` maps the code space into
itself. -/
theorem hxy_mem_codeSpace_colorCode_of_faces {V F : Type} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] (K : ColorComplex2D V F) (c : V → F2)
    (hc : ∀ f, 4 ∣ (K.face f).card + 2 * (c ⬝ᵥ K.checkMatrix.row f).val)
    {ψ : (V → F2) → ℂ} (hψ : ψ ∈ K.toStabCode.codeSpace) :
    rotOp sigmaZ c *ᵥ (rotOp (aMat omega8) 1 *ᵥ ψ) ∈ K.toStabCode.codeSpace := by
  have hWSD : K.toCSSCode.C_X.IsWeaklySelfDual := K.isSelfDual.isWeaklySelfDual_C_X
  refine mem_codeSpace_hxy (C := K.toCSSCode) K.one_mem_dual_C_X le_rfl omega8_pow_four
    (fun u hu => four_dvd_of_span hWSD c ?_ u hu) hψ
  rintro _ ⟨f, rfl⟩
  rw [ColorComplex2D.hammingNorm_checkMatrix_row]
  exact hc f

/-- **The converse computation** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3): for a CSS code
with `C_X ⊆ C_Z`, if `u ∈ C_X` has `|u| + 2 (c · u) ≡ 2 (mod 4)`, then the
stabilizer `X(u)` acts as `-1` on `Z(c) H_XY^{⊗n} ψ` for every code vector `ψ`. -/
theorem hxy_xMat_mulVec_eq_neg {C : CSSCode ι} (h2 : C.C_X ≤ C.C_Z) {ω : ℂ}
    (hω4 : ω ^ 4 = -1) {c u : ι → F2} (hu : u ∈ C.C_X)
    (hcu : (hammingNorm u + 2 * (c ⬝ᵥ u).val) % 4 = 2) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) :
    rotOp sigmaX u *ᵥ (rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ)) =
      -(rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ)) := by
  have hω8 : ω ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, hω4]; norm_num
  rw [← inSyndrome_zero_iff_mem_codeSpace] at hψ
  obtain ⟨hZ, hX⟩ := hψ
  simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_smul] at hZ hX
  funext y
  have hψu : ψ (y + u + 1) = ψ (y + 1) := by
    have := congrFun (hX u hu) (y + 1)
    rw [rotOp_sigmaX_mulVec_apply] at this
    rwa [add_right_comm]
  rw [rotOp_sigmaX_mulVec_apply, hxy_mulVec_apply hω4, Pi.neg_apply, hxy_mulVec_apply hω4, hψu]
  by_cases hy : ψ (y + 1) = 0
  · rw [hy]; simp
  have hdual : y + 1 ∈ C.C_Z.dual := mem_dual_of_rotOp_sigmaZ hZ hy
  rw [← neg_mul]
  have hneg : ∀ B : ℕ, -ω ^ B = ω ^ (B + 4) := fun B => by rw [pow_add, hω4]; ring
  rw [hneg]
  congr 1
  refine pow_eq_pow_of_mod_eq hω8 ?_
  have hadd := hammingNorm_add_add_two_mul (y + 1) u
  rw [add_right_comm] at hadd
  have heven : 2 ∣ hammingNorm (fun i => (y + 1) i * u i) := by
    have h0 : (y + 1) ⬝ᵥ u = 0 := by
      rw [dotProduct_comm]; exact LinearCode.mem_dual.1 hdual u (h2 hu)
    rw [dotProduct_eq_hammingNorm_mul] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).1 h0
  have hcv : (c ⬝ᵥ (y + u)).val = ((c ⬝ᵥ y).val + (c ⬝ᵥ u).val) % 2 := by
    rw [dotProduct_add, ZMod.val_add]
  have hb := ZMod.val_lt (c ⬝ᵥ u)
  have ha := ZMod.val_lt (c ⬝ᵥ y)
  omega

/-- A vector `ψ` with `Z(c) H_XY^{⊗n} ψ = 0` is zero (`H_XY` and `Z(c)` are invertible). -/
theorem eq_zero_of_hxy_mulVec_eq_zero {ω : ℂ} (hω4 : ω ^ 4 = -1) {c : ι → F2}
    {ψ : (ι → F2) → ℂ} (h : rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ) = 0) : ψ = 0 := by
  have hω : ω ≠ 0 := by
    rintro rfl
    norm_num at hω4
  funext y
  have := congrFun h (y + 1)
  rw [hxy_mulVec_apply hω4, add_assoc, F2.vec_add_self, add_zero, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hω)

/-- **The converse** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3): if some `u ∈ C_X` has
`|u| + 2 (c · u) ≡ 2 (mod 4)`, then `Z(c) H_XY^{⊗n}` maps no nonzero code vector into the code
space. -/
theorem hxy_not_mem_codeSpace {C : CSSCode ι} (h2 : C.C_X ≤ C.C_Z) {ω : ℂ}
    (hω4 : ω ^ 4 = -1) {c u : ι → F2} (hu : u ∈ C.C_X)
    (hcu : (hammingNorm u + 2 * (c ⬝ᵥ u).val) % 4 = 2) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) (hψ0 : ψ ≠ 0) :
    rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ) ∉ C.toStabCode.codeSpace := by
  intro hmem
  rw [← inSyndrome_zero_iff_mem_codeSpace] at hmem
  have hX := hmem.2 u hu
  simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_smul] at hX
  rw [hxy_xMat_mulVec_eq_neg h2 hω4 hu hcu hψ] at hX
  have h0 : rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ) = 0 := by
    have := congrArg (fun v => v + rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ)) hX
    simp only [neg_add_cancel] at this
    rw [← two_smul ℂ] at this
    exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
  exact hψ0 (eq_zero_of_hxy_mulVec_eq_zero hω4 h0)

/-- **Transversal `H_XY` on a 2D color code** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3):
`H_XY^{⊗n}` maps the code space into itself iff every face has size divisible by `4`. -/
theorem hxy_preserves_codeSpace_colorCode_iff {V F : Type} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] (K : ColorComplex2D V F) :
    (∀ ψ ∈ K.toStabCode.codeSpace, rotOp (aMat omega8) 1 *ᵥ ψ ∈ K.toStabCode.codeSpace) ↔
      K.IsDoublyEvenFaces := by
  refine ⟨fun h => ?_, fun h4 ψ hψ => hxy_mem_codeSpace_colorCode K h4 hψ⟩
  by_contra hnot
  obtain ⟨f, hf⟩ : ∃ f, ¬ 4 ∣ (K.face f).card := by
    simpa [ColorComplex2D.IsDoublyEvenFaces] using hnot
  have hne : K.toStabCode.codeSpace ≠ ⊥ := by
    intro hbot
    have := K.toStabCode.finrank_codeSpace
    rw [hbot, finrank_bot] at this
    exact (pow_pos two_pos _).ne' this.symm
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have heven := K.even_face f
  refine hxy_not_mem_codeSpace (C := K.toCSSCode) (c := 0) (u := K.checkMatrix.row f)
    le_rfl omega8_pow_four (LinearCode.row_mem_ofGenerator _ f) ?_ hψ hψ0 ?_
  · rw [ColorComplex2D.hammingNorm_checkMatrix_row, zero_dotProduct, ZMod.val_zero]
    omega
  · rw [rotOp_zero, one_mulVec]
    exact h ψ hψ

omit [DecidableEq ι] in
/-- `|y + 1| + |y| = n`. -/
theorem hammingNorm_add_one_add (y : ι → F2) :
    hammingNorm (y + 1) + hammingNorm y = Fintype.card ι := by
  have h := hammingNorm_add_add_two_mul y (1 : ι → F2)
  have hy1 : hammingNorm (fun i => y i * (1 : ι → F2) i) = hammingNorm y := by
    simp
  have h1 : hammingNorm (1 : ι → F2) = Fintype.card ι := by
    simp [hammingNorm]
  omega

omit [DecidableEq ι] in
/-- `(1 · v).val = |v| mod 2`. -/
theorem val_one_dotProduct (v : ι → F2) : ((1 : ι → F2) ⬝ᵥ v).val = hammingNorm v % 2 := by
  rw [one_dotProduct, sum_zmod_two_eq_hammingNorm, ZMod.val_natCast]

omit [DecidableEq ι] in
/-- `(c · 1).val = |c| mod 2`. -/
theorem val_dotProduct_one (c : ι → F2) : (c ⬝ᵥ (1 : ι → F2)).val = hammingNorm c % 2 := by
  rw [dotProduct_comm, val_one_dotProduct]

/-- `(-1)^k = ω^{4k}` when `ω^4 = -1`. -/
theorem neg_one_pow_eq {ω : ℂ} (hω4 : ω ^ 4 = -1) (k : ℕ) : (-1 : ℂ) ^ k = ω ^ (4 * k) := by
  rw [pow_mul, hω4]

/-- **The logical action of `Z(c) H_XY^{⊗n}` on `X̄ = X(1)`** (Gidney–Shutty–Jones,
arXiv:2409.17595, §2.3: `H_XY X H_XY = Y`): `U X(1) = ω^{2n + 4|c|} X(1) Z(1) U` with
`U = Z(c) H_XY^{⊗n}`. With `ω² = i` and `Ȳ = i X̄ Z̄`, `U X̄ U† = i^{n-1} (-1)^{|c|} Ȳ`. -/
theorem hxy_mulVec_xMat_one {ω : ℂ} (hω4 : ω ^ 4 = -1) (c : ι → F2) (ψ : (ι → F2) → ℂ) :
    rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ (rotOp sigmaX 1 *ᵥ ψ)) =
      ω ^ (2 * Fintype.card ι + 4 * hammingNorm c) •
        (rotOp sigmaX 1 *ᵥ (rotOp sigmaZ 1 *ᵥ (rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ)))) := by
  have hω8 : ω ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, hω4]; norm_num
  funext y
  rw [hxy_mulVec_apply hω4, rotOp_sigmaX_mulVec_apply, Pi.smul_apply, rotOp_sigmaX_mulVec_apply,
    rotOp_sigmaZ_mulVec_apply, hxy_mulVec_apply hω4, smul_eq_mul, add_assoc, F2.vec_add_self,
    add_zero, neg_one_pow_eq hω4, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 1
  refine pow_eq_pow_of_mod_eq hω8 ?_
  have hn := hammingNorm_add_one_add y
  have hcv : (c ⬝ᵥ (y + 1)).val = ((c ⬝ᵥ y).val + hammingNorm c % 2) % 2 := by
    rw [dotProduct_add, ZMod.val_add, val_dotProduct_one]
  rw [val_one_dotProduct, hcv]
  have ha := ZMod.val_lt (c ⬝ᵥ y)
  have hx := ZMod.val_lt (c ⬝ᵥ (1 : ι → F2))
  omega

/-- **The logical action of `Z(c) H_XY^{⊗n}` on `Z̄ = Z(1)`** (Gidney–Shutty–Jones,
arXiv:2409.17595, §2.3: `H_XY Z H_XY = -Z`): `U Z(1) = (-1)^n Z(1) U`, that is
`ω^{4n} Z(1) U`; for odd `n`, `U Z̄ U† = -Z̄`. -/
theorem hxy_mulVec_zMat_one {ω : ℂ} (hω4 : ω ^ 4 = -1) (c : ι → F2) (ψ : (ι → F2) → ℂ) :
    rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ (rotOp sigmaZ 1 *ᵥ ψ)) =
      ω ^ (4 * Fintype.card ι) •
        (rotOp sigmaZ 1 *ᵥ (rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ))) := by
  have hω8 : ω ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, hω4]; norm_num
  funext y
  rw [hxy_mulVec_apply hω4, rotOp_sigmaZ_mulVec_apply, Pi.smul_apply, rotOp_sigmaZ_mulVec_apply,
    hxy_mulVec_apply hω4, smul_eq_mul, neg_one_pow_eq hω4, neg_one_pow_eq hω4, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  refine pow_eq_pow_of_mod_eq hω8 ?_
  have hn := hammingNorm_add_one_add y
  rw [val_one_dotProduct, val_one_dotProduct]
  omega

/-! ### Instances: the Steane code and the `[[19, 1, 5]]` `6.6.6` code -/

open ColorCode2D

/-- **Transversal `H_XY` on the Steane code** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3): the
faces of `tri7` have size `4`, so `H_XY^{⊗7}` preserves its code space. -/
theorem hxy_mem_codeSpace_tri7 {ψ : (Fin 7 → F2) → ℂ} (hψ : ψ ∈ tri7.toStabCode.codeSpace) :
    rotOp (aMat omega8) 1 *ᵥ ψ ∈ tri7.toStabCode.codeSpace :=
  hxy_mem_codeSpace_colorCode tri7 tri7_isDoublyEvenFaces hψ

/-- **The converse is attained** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3 errata): the
`6.6.6` code `tri19` has hexagonal faces of size `6 ≡ 2 (mod 4)`, so `H_XY^{⊗19}` does not map
its code space into itself. -/
theorem hxy_not_preserves_tri19 :
    ¬ ∀ ψ ∈ tri19.toStabCode.codeSpace,
      rotOp (aMat omega8) 1 *ᵥ ψ ∈ tri19.toStabCode.codeSpace := by
  rw [hxy_preserves_codeSpace_colorCode_iff]
  intro h
  have := h 0
  revert this
  decide

/-- **The `Z(c)` correction for the `6.6.6` code** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3
errata): with `c` the indicator of the central vertex `0`, which lies in the three hexagons and
in no square, `c · f ≡ |f|/2 (mod 2)` for every face, so `Z(c) H_XY^{⊗19}` preserves the code
space of `tri19`. -/
theorem hxy_mem_codeSpace_tri19 {ψ : (Fin 19 → F2) → ℂ}
    (hψ : ψ ∈ tri19.toStabCode.codeSpace) :
    rotOp sigmaZ (Pi.single 0 1) *ᵥ (rotOp (aMat omega8) 1 *ᵥ ψ) ∈
      tri19.toStabCode.codeSpace :=
  hxy_mem_codeSpace_colorCode_of_faces tri19 _ (by decide) hψ

end HXY
